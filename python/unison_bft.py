"""Zero-dependency exact-integer Unison BFT LLM inference verifier (`arXiv:2612.08359`).

Implements exact-integer canonical linear layers, heterogeneous reduction-tree verification,
`f + 1` verified-generation quorum & anti-steering checks, `2f + 1` checkpoint quorum
intersection & Byzantine equivocation slashing with SHA-256 digest binding, canonical
lowest-ID integer argmax (`argmax_lr` & `argmax_rl`), decoupled `K`-token speculative-batch
verification, and the Channel-1 SphereLUT zero-float-drift audit gate.

Strictly stdlib-only (`dataclasses`, `fractions.Fraction`, `hashlib`, `struct`), `0 B` GPU.
"""

from __future__ import annotations

import hashlib
import struct
from dataclasses import dataclass
from fractions import Fraction
from typing import Any


def _require_int(x: Any, name: str) -> int:
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError(f"{name} must be an exact int, got {type(x).__name__}")
    return x


def _require_nonneg_int(x: Any, name: str) -> int:
    val = _require_int(x, name)
    if val < 0:
        raise ValueError(f"{name} must be >= 0, got {val}")
    return val


def _require_pos_int(x: Any, name: str) -> int:
    val = _require_int(x, name)
    if val <= 0:
        raise ValueError(f"{name} must be >= 1, got {val}")
    return val


def dot_int_forward(ws: list[int], xs: list[int]) -> int:
    """Exact left-to-right integer dot product matching `ConstellationCore.LinAlg.dotIntList`."""
    total = 0
    for w, x in zip(ws, xs, strict=False):
        total += _require_int(w, "w") * _require_int(x, "x")
    return total


def dot_int_reversed(ws: list[int], xs: list[int]) -> int:
    """Exact right-to-left integer dot product (`dotIntList ws.reverse xs.reverse`)."""
    return dot_int_forward(list(reversed(ws)), list(reversed(xs)))


def dot_int_balanced_tree(ws: list[int], xs: list[int]) -> int:
    """Exact pairwise balanced binary-tree reduction matching GPU warp/wavefront tree sums."""
    terms = [_require_int(w, "w") * _require_int(x, "x") for w, x in zip(ws, xs, strict=False)]
    if not terms:
        return 0
    layer = terms
    while len(layer) > 1:
        nxt: list[int] = []
        for i in range(0, len(layer), 2):
            if i + 1 < len(layer):
                nxt.append(layer[i] + layer[i + 1])
            else:
                nxt.append(layer[i])
        layer = nxt
    return layer[0]


def quant_floor(acc: int, scale_q: int) -> int:
    """Exact integer floor fixed-point quantization `floor(acc / Q)` matching Lean `Int.fdiv`."""
    a = _require_int(acc, "acc")
    q = _require_pos_int(scale_q, "scale_q")
    return a // q


def quant_ediv(acc: int, scale_q: int) -> int:
    """Exact integer Euclidean division matching Lean `Int.ediv` for `scale_q >= 1`."""
    a = _require_int(acc, "acc")
    q = _require_pos_int(scale_q, "scale_q")
    return a // q


def exact_rat_pair(num: int, den: int) -> list[int]:
    """Canonical reduced rational pair `[num, den]` matching `ConstellationCore.RatQ.reduce`."""
    f = Fraction(_require_int(num, "num"), _require_pos_int(den, "den"))
    return [f.numerator, f.denominator]


def eval_canonical_dot_and_quant(ws: list[int], xs: list[int], scale_q: int) -> dict[str, Any]:
    """Evaluate Pillar P1 exact-integer dot product and fixed-point quantization (`UB01`, `UB02`)."""
    d_fwd = dot_int_forward(ws, xs)
    d_rev = dot_int_reversed(ws, xs)
    q = _require_pos_int(scale_q, "scale_q")
    return {
        "dot_forward": d_fwd,
        "dot_reversed": d_rev,
        "dot_match": d_fwd == d_rev,
        "quant_floor": quant_floor(d_fwd, q),
        "quant_ediv": quant_ediv(d_fwd, q),
        "exact_rat": exact_rat_pair(d_fwd, q),
    }


def eval_verified_gen_quorum(
    n: int, f: int, byz_mask: list[bool], cert_mask: list[bool]
) -> dict[str, Any]:
    """Evaluate Pillar P2 `f + 1` verified-generation quorum honesty (`UB03`)."""
    n_val = _require_nonneg_int(n, "n")
    f_val = _require_nonneg_int(f, "f")
    if len(byz_mask) != n_val or len(cert_mask) != n_val:
        raise ValueError("byz_mask and cert_mask lengths must equal n")
    cluster_ok = (3 * f_val + 1) <= n_val
    byz_cnt = sum(1 for b in byz_mask if b)
    cert_cnt = sum(1 for c in cert_mask if c)
    hon_in_cert = sum(1 for c, b in zip(cert_mask, byz_mask, strict=False) if c and not b)
    cert_acc = cluster_ok and ((f_val + 1) <= cert_cnt) and (cert_cnt <= n_val)
    fault_ok = byz_cnt <= f_val
    hon_guar = cluster_ok and fault_ok and cert_acc and (hon_in_cert >= 1)
    return {
        "cluster_valid": cluster_ok,
        "fault_bound_ok": fault_ok,
        "byz_count": byz_cnt,
        "cert_count": cert_cnt,
        "honest_in_cert": hon_in_cert,
        "cert_accepted": cert_acc,
        "honesty_guaranteed": hon_guar,
    }


def eval_anti_steering_and_liveness(
    n: int, f: int, byz_count: int, cert_count: int, proposed_tok: int, canonical_tok: int
) -> dict[str, Any]:
    """Evaluate Pillar P2 anti-steering safety and crash/omission liveness (`UB04`, `UB05`)."""
    n_val = _require_nonneg_int(n, "n")
    f_val = _require_nonneg_int(f, "f")
    b_val = _require_nonneg_int(byz_count, "byz_count")
    c_val = _require_nonneg_int(cert_count, "cert_count")
    p_tok = _require_nonneg_int(proposed_tok, "proposed_tok")
    c_tok = _require_nonneg_int(canonical_tok, "canonical_tok")

    cluster_ok = (3 * f_val + 1) <= n_val
    fault_ok = (b_val <= f_val) and (b_val <= n_val)
    hon_total = max(0, n_val - b_val)
    live_2f1 = cluster_ok and fault_ok and ((2 * f_val + 1) <= hon_total)
    live_f1 = cluster_ok and fault_ok and ((f_val + 1) <= hon_total)
    cert_acc = cluster_ok and ((f_val + 1) <= c_val) and (c_val <= n_val)
    valid_output = cert_acc and fault_ok and (p_tok == c_tok)
    return {
        "cluster_valid": cluster_ok,
        "fault_bound_ok": fault_ok,
        "honest_total": hon_total,
        "liveness_2f1_ok": live_2f1,
        "liveness_f1_ok": live_f1,
        "cert_accept": cert_acc,
        "valid_canonical_cert": valid_output,
    }


def eval_checkpoint_quorum_intersection(
    n: int, f: int, byz_mask: list[bool], q1_mask: list[bool], q2_mask: list[bool]
) -> dict[str, Any]:
    """Evaluate Pillar P3 `2f + 1` checkpoint quorum intersection (`UB06`, `W3`)."""
    n_val = _require_nonneg_int(n, "n")
    f_val = _require_nonneg_int(f, "f")
    if len(byz_mask) != n_val or len(q1_mask) != n_val or len(q2_mask) != n_val:
        raise ValueError("byz_mask, q1_mask, and q2_mask lengths must equal n")
    q1_cnt = sum(1 for x in q1_mask if x)
    q2_cnt = sum(1 for x in q2_mask if x)
    q1_ok = (n_val == 3 * f_val + 1) and ((2 * f_val + 1) <= q1_cnt)
    q2_ok = (n_val == 3 * f_val + 1) and ((2 * f_val + 1) <= q2_cnt)
    inter_mask = [a and b for a, b in zip(q1_mask, q2_mask, strict=False)]
    inter_cnt = sum(1 for x in inter_mask if x)
    hon_inter = sum(1 for m, b in zip(inter_mask, byz_mask, strict=False) if m and not b)
    return {
        "q1_valid": q1_ok,
        "q2_valid": q2_ok,
        "inter_count": inter_cnt,
        "honest_in_inter": hon_inter,
        "inter_ge_f_plus_1": inter_cnt >= (f_val + 1),
        "honest_inter_ge_1": hon_inter >= 1,
    }


def checkpoint_digest_hex(epoch: int, step_idx: int, tok_id: int) -> str:
    """Compute canonical SHA-256 hex digest matching Lean `ConstellationCore.CryptoPrim.sha256Bytes`."""
    ep = _require_nonneg_int(epoch, "epoch")
    st = _require_nonneg_int(step_idx, "step_idx")
    tk = _require_nonneg_int(tok_id, "tok_id")
    if ep >= (1 << 32) or st >= (1 << 32) or tk >= (1 << 32):
        raise ValueError("checkpoint fields must fit in unsigned 32-bit big-endian wire format")
    wire = struct.pack(">III", ep, st, tk)
    return hashlib.sha256(wire).hexdigest()


def eval_equivocation_slashing_digest(
    epoch: int,
    step_idx: int,
    tok1: int,
    tok2: int,
    q1_mask: list[bool],
    q2_mask: list[bool],
) -> dict[str, Any]:
    """Evaluate Pillar P3 Byzantine equivocation slashing & SHA-256 checkpoint binding (`UB07`)."""
    if len(q1_mask) != len(q2_mask):
        raise ValueError("q1_mask and q2_mask lengths must match")
    conflict = _require_nonneg_int(tok1, "tok1") != _require_nonneg_int(tok2, "tok2")
    slashable = (
        [i for i, (a, b) in enumerate(zip(q1_mask, q2_mask, strict=False)) if a and b]
        if conflict
        else []
    )
    d1 = checkpoint_digest_hex(epoch, step_idx, tok1)
    d2 = checkpoint_digest_hex(epoch, step_idx, tok2)
    return {
        "conflict": conflict,
        "slashable_indices": slashable,
        "slashable_count": len(slashable),
        "digest_tok1_hex": d1,
        "digest_tok2_hex": d2,
        "digests_equal": d1 == d2,
    }


def argmax_lr(logits: list[int]) -> tuple[int, int]:
    """Canonical left-to-right lowest-ID integer argmax matching Lean `argmaxLR` (`UB08`)."""
    if not logits:
        raise ValueError("logits must be non-empty")
    best_idx = 0
    best_val = _require_int(logits[0], "logits[0]")
    for idx in range(1, len(logits)):
        v = _require_int(logits[idx], f"logits[{idx}]")
        if v > best_val:
            best_idx = idx
            best_val = v
    return best_idx, best_val


def argmax_rl(logits: list[int]) -> tuple[int, int]:
    """Canonical right-to-left lowest-ID integer argmax matching Lean `argmaxRL` (`UB08`)."""
    if not logits:
        raise ValueError("logits must be non-empty")
    best_idx = len(logits) - 1
    best_val = _require_int(logits[-1], "logits[-1]")
    for idx in range(len(logits) - 2, -1, -1):
        v = _require_int(logits[idx], f"logits[{idx}]")
        if v >= best_val:
            best_idx = idx
            best_val = v
    return best_idx, best_val


def eval_canonical_argmax(logits: list[int]) -> dict[str, Any]:
    """Evaluate Pillar P4 canonical lowest-ID integer argmax reduction invariance (`UB08`)."""
    lr_idx, lr_val = argmax_lr(logits)
    rl_idx, rl_val = argmax_rl(logits)
    others = [v for i, v in enumerate(logits) if i != lr_idx]
    margin = (lr_val - max(others)) if others else 0
    return {
        "lr_idx": lr_idx,
        "lr_val": lr_val,
        "rl_idx": rl_idx,
        "rl_val": rl_val,
        "lr_eq_rl": (lr_idx, lr_val) == (rl_idx, rl_val),
        "runner_up_margin": margin,
    }


def first_mismatch_idx(proposed: list[int], canonical: list[int]) -> int:
    """Return first differing index between `proposed` and `canonical`, or `-1` if identical."""
    for i, (a, b) in enumerate(zip(proposed, canonical, strict=False)):
        if _require_int(a, "proposed") != _require_int(b, "canonical"):
            return i
    if len(proposed) != len(canonical):
        return min(len(proposed), len(canonical))
    return -1


def verify_spec_batch(proposed: list[int], canonical: list[int]) -> bool:
    """Exact parallel `K`-token speculative-batch verifier matching Lean `verifySpecBatch` (`UB09`)."""
    return first_mismatch_idx(proposed, canonical) == -1


def eval_speculative_batch(proposed: list[int], canonical: list[int]) -> dict[str, Any]:
    """Evaluate Pillar P4 decoupled `K`-token speculative-batch verification (`UB09`, `RT4`)."""
    k = len(proposed)
    mism = first_mismatch_idx(proposed, canonical)
    return {
        "batch_size": k,
        "cert_rounds": 1,
        "seq_rounds": k,
        "round_reduction_ok": k >= 2,
        "batch_accepted": mism == -1,
        "first_mismatch_idx": mism,
    }


def eval_channel1_spherelut_bridge(
    n: int,
    f: int,
    cert_count: int,
    w_dense: list[int],
    w_packed: list[int],
    act: list[int],
    s_best: int,
    s_runner: int,
    scale_q: int,
) -> dict[str, Any]:
    """Evaluate Pillar P5 Channel-1 SphereLUT zero-float-drift audit gate (`UB10`)."""
    n_val = _require_nonneg_int(n, "n")
    f_val = _require_nonneg_int(f, "f")
    c_val = _require_nonneg_int(cert_count, "cert_count")
    s_b = _require_int(s_best, "s_best")
    s_r = _require_int(s_runner, "s_runner")
    q = _require_pos_int(scale_q, "scale_q")

    w_match = verify_spec_batch(w_dense, w_packed)
    d_dense = dot_int_forward(w_dense, act)
    d_packed = dot_int_forward(w_packed, act)
    margin = s_b - s_r
    flip = s_b <= s_r
    gate = ((3 * f_val + 1) <= n_val) and ((f_val + 1) <= c_val) and w_match and (margin >= 1)
    return {
        "weights_exact_match": w_match,
        "dot_dense": d_dense,
        "dot_packed": d_packed,
        "dot_zero_drift": d_dense == d_packed,
        "margin_int": margin,
        "margin_rat": exact_rat_pair(margin, q),
        "integer_flip": flip,
        "gate_passed": gate,
    }


@dataclass(frozen=True)
class CheckpointSlashCertificate:
    """Accountable cryptographic slashing certificate extracted from conflicting `2f + 1` quorums."""

    epoch: int
    step_idx: int
    tok1: int
    tok2: int
    digest1_hex: str
    digest2_hex: str
    double_signers: tuple[int, ...]


def extract_slashing_certificate(
    n: int,
    f: int,
    epoch: int,
    step_idx: int,
    tok1: int,
    tok2: int,
    q1_mask: list[bool],
    q2_mask: list[bool],
) -> CheckpointSlashCertificate | None:
    """Extract an accountable slashing proof whenever two valid `2f + 1` quorums conflict."""
    if len(q1_mask) != n or len(q2_mask) != n:
        raise ValueError("quorum mask length must equal n")
    if n != 3 * f + 1:
        return None
    if sum(1 for x in q1_mask if x) < 2 * f + 1 or sum(1 for x in q2_mask if x) < 2 * f + 1:
        return None
    if tok1 == tok2:
        return None
    dbl = tuple(i for i, (a, b) in enumerate(zip(q1_mask, q2_mask, strict=False)) if a and b)
    if len(dbl) < f + 1:
        return None
    return CheckpointSlashCertificate(
        epoch=epoch,
        step_idx=step_idx,
        tok1=tok1,
        tok2=tok2,
        digest1_hex=checkpoint_digest_hex(epoch, step_idx, tok1),
        digest2_hex=checkpoint_digest_hex(epoch, step_idx, tok2),
        double_signers=dbl,
    )


def evaluate_vector_row(family: str, inp: dict[str, Any]) -> dict[str, Any]:
    """Dispatch any golden-vector row to its exact-integer Python implementation."""
    if family == "p1_canonical_dot_and_quant":
        return eval_canonical_dot_and_quant(inp["ws"], inp["xs"], inp["scale_q"])
    if family == "p2_verified_gen_quorum":
        return eval_verified_gen_quorum(inp["n"], inp["f"], inp["byz_mask"], inp["cert_mask"])
    if family == "p2_anti_steering_and_liveness":
        return eval_anti_steering_and_liveness(
            inp["n"],
            inp["f"],
            inp["byz_count"],
            inp["cert_count"],
            inp["proposed_tok"],
            inp["canonical_tok"],
        )
    if family == "p3_checkpoint_quorum_intersection":
        return eval_checkpoint_quorum_intersection(
            inp["n"], inp["f"], inp["byz_mask"], inp["q1_mask"], inp["q2_mask"]
        )
    if family == "p3_equivocation_slashing_digest":
        return eval_equivocation_slashing_digest(
            inp["epoch"],
            inp["step_idx"],
            inp["tok1"],
            inp["tok2"],
            inp["q1_mask"],
            inp["q2_mask"],
        )
    if family == "p4_canonical_lowest_id_argmax":
        return eval_canonical_argmax(inp["logits"])
    if family == "p4_speculative_batch_verify":
        return eval_speculative_batch(inp["proposed"], inp["canonical"])
    if family == "p5_channel1_spherelut_bridge":
        return eval_channel1_spherelut_bridge(
            inp["n"],
            inp["f"],
            inp["cert_count"],
            inp["w_dense"],
            inp["w_packed"],
            inp["act"],
            inp["s_best"],
            inp["s_runner"],
            inp["scale_q"],
        )
    raise ValueError(f"Unknown golden-vector family: {family!r}")
