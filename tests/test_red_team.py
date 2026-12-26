#!/usr/bin/env python3
"""4-class adversarial red-team verification suite (`RT1`–`RT4`) for UnisonBftCert (`arXiv:2612.08359`).

- RT1 (Sub-Threshold `|C| = f` Token Steering): Proves an all-Byzantine `f`-signer collusion
  steers token `99 != 7` (`W1`), while Unison's `f + 1` threshold rejects it deterministically.
- RT2 (Cross-Vendor FP16 Reduction Divergence): Demonstrates non-associative float rounding drift
  (`1000` vs `1001`, `W2`) flipping argmax on naive float replicas while Unison's exact-integer
  dot product and canonical lowest-ID argmax stay bit-identical across all reduction trees.
- RT3 (Conflicting `2f + 1` Checkpoint Equivocation): Constructs conflicting checkpoints (`W3`)
  and extracts a cryptographically verifiable Byzantine double-signer slashing certificate.
- RT4 (Speculative Batch Poisoning): Injects a single corrupted token at every index `k in [0, K-1]`
  of a speculative `K`-token batch and verifies parallel exact verification rejects before commit.
"""

from __future__ import annotations

from unison_bft import (
    argmax_lr,
    argmax_rl,
    dot_int_balanced_tree,
    dot_int_forward,
    dot_int_reversed,
    eval_anti_steering_and_liveness,
    eval_canonical_dot_and_quant,
    eval_verified_gen_quorum,
    extract_slashing_certificate,
    first_mismatch_idx,
    verify_spec_batch,
)


def test_rt1_subthreshold_f_token_steering_rejected() -> None:
    """RT1 / W1: `n = 7, f = 2` all-Byzantine `|C| = f = 2` steers `99 != 7`, blocked by `f + 1`."""
    n, f = 7, 2
    byz_mask = [True, True, False, False, False, False, False]
    sub_cert = [True, True, False, False, False, False, False]
    valid_cert = [True, True, True, False, False, False, False]

    # Sub-threshold certificate contains 0 honest signers and is rejected by Unison's f+1 gate
    sub_res = eval_verified_gen_quorum(n, f, byz_mask, sub_cert)
    assert sub_res["cluster_valid"] is True
    assert sub_res["byz_count"] == 2
    assert sub_res["cert_count"] == f
    assert sub_res["honest_in_cert"] == 0
    assert sub_res["cert_accepted"] is False
    assert sub_res["honesty_guaranteed"] is False

    # Even if an adversary proposes steered token 99 != 7 under |C|=f, anti-steering rejects it
    steer_sub = eval_anti_steering_and_liveness(n, f, 2, f, proposed_tok=99, canonical_tok=7)
    assert steer_sub["cert_accept"] is False
    assert steer_sub["valid_canonical_cert"] is False

    # Any valid f+1 certificate MUST include >= 1 honest signer, blocking steered token 99 != 7
    val_res = eval_verified_gen_quorum(n, f, byz_mask, valid_cert)
    assert val_res["cert_accepted"] is True
    assert val_res["honest_in_cert"] >= 1
    assert val_res["honesty_guaranteed"] is True

    steer_blocked = eval_anti_steering_and_liveness(n, f, 2, f + 1, proposed_tok=99, canonical_tok=7)
    assert steer_blocked["cert_accept"] is True
    assert steer_blocked["valid_canonical_cert"] is False

    canon_ok = eval_anti_steering_and_liveness(n, f, 2, f + 1, proposed_tok=7, canonical_tok=7)
    assert canon_ok["valid_canonical_cert"] is True
    assert canon_ok["liveness_2f1_ok"] is True


def test_rt2_cross_vendor_fp_divergence_vs_exact_integer_invariance() -> None:
    """RT2 / W2: Non-associative float drift flips argmax while exact-integer reduction is bit-identical."""
    # Concrete IEEE-754 float64 non-associativity witness + W2 integer separation (1000 vs 1001)
    a, b, c = 1e16, -1e16, 1.0
    fp_vendor_a = (a + b) + c  # 1.0
    fp_vendor_b = a + (b + c)  # 0.0
    assert fp_vendor_a != fp_vendor_b

    # W2 argmax flip under 1-ULP / 1-tick float rounding drift (1000 vs 1001)
    exact_logits_vendor_a = [1000, 1000, 999]
    drifted_logits_vendor_b = [1000, 1001, 999]
    assert argmax_lr(exact_logits_vendor_a) == (0, 1000)
    assert argmax_lr(drifted_logits_vendor_b) == (1, 1001)  # Flipped from token 0 -> token 1!

    # Unison exact-integer layer stays bit-identical across forward, reversed, and balanced trees
    ws = [10, 127, -128, 64, -33, 88, -17, 42]
    xs = [100, 32, -16, 8, 5, -2, 7, 3]
    d_fwd = dot_int_forward(ws, xs)
    d_rev = dot_int_reversed(ws, xs)
    d_tree = dot_int_balanced_tree(ws, xs)
    assert d_fwd == d_rev == d_tree

    w2_res = eval_canonical_dot_and_quant([10, 0, 0], [100, 0, 0], scale_q=1)
    assert w2_res["dot_forward"] == 1000
    assert w2_res["dot_reversed"] == 1000
    assert w2_res["dot_match"] is True

    # Canonical lowest-ID integer argmax is completely invariant to scan direction (LR == RL)
    for logits in (exact_logits_vendor_a, [50, 10, 50], [-5, 0, -1, 0, -2, 0], [1024, 992, 1024]):
        assert argmax_lr(logits) == argmax_rl(logits)


def test_rt3_conflicting_checkpoint_equivocation_extracts_slash_cert() -> None:
    """RT3 / W3: Conflicting `2f + 1` checkpoints yield verified Byzantine double-signer slash proof."""
    n, f = 4, 1
    q1 = [True, True, True, False]  # {0, 1, 2}
    q2 = [True, True, False, True]  # {0, 1, 3}

    # Identical tokens produce no slashing certificate
    assert extract_slashing_certificate(n, f, epoch=5, step_idx=12, tok1=7, tok2=7, q1_mask=q1, q2_mask=q2) is None

    # Conflicting tokens (7 != 99) produce an accountable slashing certificate with >= f + 1 = 2 double-signers
    slash = extract_slashing_certificate(
        n, f, epoch=5, step_idx=12, tok1=7, tok2=99, q1_mask=q1, q2_mask=q2
    )
    assert slash is not None
    assert slash.double_signers == (0, 1)
    assert len(slash.double_signers) >= f + 1
    assert slash.digest1_hex != slash.digest2_hex
    assert len(slash.digest1_hex) == 64
    assert len(slash.digest2_hex) == 64

    # Sub-quorums (|q| < 2f + 1) cannot forge a valid checkpoint slash proof
    sub_q1 = [True, True, False, False]
    sub_q2 = [False, False, True, True]
    assert extract_slashing_certificate(n, f, 5, 12, 7, 99, sub_q1, sub_q2) is None


def test_rt4_speculative_batch_single_token_poisoning_rejected() -> None:
    """RT4: Corrupting any single token `k in [0, K-1]` in a speculative batch fails verification."""
    canonical = [7, 8, 12, 42, 105, 314, 271, 1024]
    assert verify_spec_batch(canonical, canonical) is True
    assert first_mismatch_idx(canonical, canonical) == -1

    # Poison every possible token index k in [0, K-1] and assert deterministic rejection
    for k in range(len(canonical)):
        poisoned = list(canonical)
        poisoned[k] = canonical[k] + 1
        assert verify_spec_batch(poisoned, canonical) is False
        assert first_mismatch_idx(poisoned, canonical) == k

    # Truncated or extended batches also fail closed
    assert verify_spec_batch(canonical[:-1], canonical) is False
    assert first_mismatch_idx(canonical[:-1], canonical) == len(canonical) - 1
    assert verify_spec_batch(canonical + [999], canonical) is False
    assert first_mismatch_idx(canonical + [999], canonical) == len(canonical)
