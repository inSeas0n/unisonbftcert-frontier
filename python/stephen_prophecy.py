"""Zero-dependency exact Python reference, C11 compiler driver & BugInjection harness for
Stephen Cross-View Prophecy (`arXiv:2611.23811`: Corfu / NOPaxos / LazyLog / SwitchBFT).

Implements:
- Exact Python state-machine parity matching `lean/UnisonBftCert/Spec/StephenProphecySpec.lean`.
- Portable C11 compilation supporting MSVC `cl.exe /nologo /std:c11 /O1 /Z7 /W4 /WX`
  (direct MSVC/WinSDK path resolution, zero `vcvars64` pipe hangs) and POSIX `clang`/`gcc`
  (`-std=c11 -O1 -g -Wall -Wextra -Werror`), recording `compiler_used` honestly with zero host paths.
- 64/64 3-way parity (`Lean 4.37 <-> C11 <-> Python`, `r = 1.0`, `0.0` drift) + fail-closed
  tampered-JSON `FAIL_PARITY_MISMATCH`.
- 4/4 isolated `TemporaryDirectory()` C11 BugInjection mutant execution (`PASS_BUG_CAUGHT`)
  verifying bit-exact unchanged live repo tree SHA-256.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

MODE_BYZANTINE = 0
MODE_CRASH = 1

SLOT_EMPTY = 0
SLOT_TENTATIVE = 1
SLOT_COMMITTED = 2
SLOT_NULLIFIED = 3

PROPHECY_UNDECIDED = 0
PROPHECY_WILL_COMMIT = 1
PROPHECY_WILL_NULLIFY = 2

ACT_SEQ_TENTATIVE = 0
ACT_QUORUM_COMMIT = 1
ACT_VIEW_CHANGE_NULLIFY = 2
ACT_VIEW_CHANGE_RECOVER_COMMIT = 3

REASON_OK = 0
REASON_UNDER_QUORUM = 1
REASON_STALE_VIEW = 2
REASON_NULLIFIED_IRREVERSIBLE = 3
REASON_COMMIT_CONFLICT = 4
REASON_PROPHECY_VIOLATION = 5
REASON_INVALID_SLOT = 6
REASON_NON_MONOTONE_VIEW = 7
REASON_SLOT_NOT_EMPTY = 8


def byz_quorum_ok(n: int, f: int, q: int) -> bool:
    return (n == 3 * f + 1) and ((2 * f + 1) <= q <= n)


def crash_quorum_ok(n: int, f: int, q: int) -> bool:
    return (n == 2 * f + 1) and ((f + 1) <= q <= n)


def stephen_quorum_ok(mode: int, n: int, f: int, q: int) -> bool:
    if mode == MODE_BYZANTINE:
        return byz_quorum_ok(n, f, q)
    if mode == MODE_CRASH:
        return crash_quorum_ok(n, f, q)
    return False


def prophecy_allows_commit(prophecy: list[dict[str, int]], slot: int, payload: int) -> bool:
    if slot >= len(prophecy):
        return True
    entry = prophecy[slot]
    if entry["kind"] == PROPHECY_WILL_COMMIT:
        return entry["payload"] == payload
    if entry["kind"] == PROPHECY_WILL_NULLIFY:
        return False
    return True


def prophecy_allows_nullify(prophecy: list[dict[str, int]], slot: int) -> bool:
    if slot >= len(prophecy):
        return True
    return prophecy[slot]["kind"] != PROPHECY_WILL_COMMIT


def committed_prefix_len(log: list[dict[str, int]]) -> int:
    count = 0
    for item in log:
        if item["state"] == SLOT_COMMITTED:
            count += 1
        else:
            break
    return count


def prophecy_consistent(log: list[dict[str, int]], prophecy: list[dict[str, int]]) -> bool:
    for idx, slot in enumerate(log):
        po = prophecy[idx] if idx < len(prophecy) else {"kind": PROPHECY_UNDECIDED, "payload": 0}
        if slot["state"] == SLOT_COMMITTED:
            if po["kind"] != PROPHECY_WILL_COMMIT or po["payload"] != slot["payload"]:
                return False
        elif slot["state"] == SLOT_NULLIFIED:
            if po["kind"] != PROPHECY_WILL_NULLIFY:
                return False
    return True


def eval_stephen_python(inp: dict[str, Any]) -> dict[str, Any]:
    """Exact Python reference evaluation matching `UnisonBftCert.Spec.stephenTransition`."""
    mode = int(inp["mode"])
    n = int(inp["n"])
    f = int(inp["f"])
    cur_view = int(inp["current_view"])
    log = [
        {"state": int(s["state"]), "view": int(s["view"]), "payload": int(s["payload"])}
        for s in inp["log"]
    ]
    prophecy = [{"kind": int(p["kind"]), "payload": int(p["payload"])} for p in inp["prophecy"]]
    act = inp["action"]
    kind = int(act["kind"])
    view = int(act["view"])
    slot = int(act["slot"])
    payload = int(act["payload"])
    q_size = int(act["q_size"])

    q_ok = True if kind == ACT_SEQ_TENTATIVE else stephen_quorum_ok(mode, n, f, q_size)

    def _finish(
        accepted: bool,
        reason: int,
        nxt_view: int,
        nxt_log: list[dict[str, int]],
        nxt_pm: list[dict[str, int]],
    ) -> dict[str, Any]:
        return {
            "accepted": accepted,
            "reason_code": reason,
            "next_view": nxt_view,
            "next_log": nxt_log,
            "next_prophecy": nxt_pm,
            "committed_prefix_len": committed_prefix_len(nxt_log),
            "prophecy_consistent": prophecy_consistent(nxt_log, nxt_pm),
            "quorum_ok": q_ok,
        }

    if not (slot < len(log) and slot < len(prophecy)):
        return _finish(False, REASON_INVALID_SLOT, cur_view, log, prophecy)

    cur = log[slot]
    nxt_log = [dict(s) for s in log]
    nxt_pm = [dict(p) for p in prophecy]

    if kind == ACT_SEQ_TENTATIVE:
        if view != cur_view:
            return _finish(False, REASON_STALE_VIEW, cur_view, log, prophecy)
        if cur["state"] == SLOT_EMPTY:
            nxt_log[slot] = {"state": SLOT_TENTATIVE, "view": view, "payload": payload}
            return _finish(True, REASON_OK, cur_view, nxt_log, nxt_pm)
        if cur["state"] == SLOT_NULLIFIED:
            return _finish(False, REASON_NULLIFIED_IRREVERSIBLE, cur_view, log, prophecy)
        if cur["state"] == SLOT_COMMITTED:
            return _finish(False, REASON_COMMIT_CONFLICT, cur_view, log, prophecy)
        return _finish(False, REASON_SLOT_NOT_EMPTY, cur_view, log, prophecy)

    if kind == ACT_QUORUM_COMMIT:
        if view != cur_view:
            return _finish(False, REASON_STALE_VIEW, cur_view, log, prophecy)
        if not stephen_quorum_ok(mode, n, f, q_size):
            return _finish(False, REASON_UNDER_QUORUM, cur_view, log, prophecy)
        if cur["state"] == SLOT_NULLIFIED:
            return _finish(False, REASON_NULLIFIED_IRREVERSIBLE, cur_view, log, prophecy)
        if cur["state"] == SLOT_COMMITTED:
            if cur["payload"] != payload:
                return _finish(False, REASON_COMMIT_CONFLICT, cur_view, log, prophecy)
            if not prophecy_allows_commit(prophecy, slot, payload):
                return _finish(False, REASON_PROPHECY_VIOLATION, cur_view, log, prophecy)
            nxt_log[slot] = {"state": SLOT_COMMITTED, "view": cur["view"], "payload": cur["payload"]}
            nxt_pm[slot] = {"kind": PROPHECY_WILL_COMMIT, "payload": cur["payload"]}
            return _finish(True, REASON_OK, cur_view, nxt_log, nxt_pm)
        if not prophecy_allows_commit(prophecy, slot, payload):
            return _finish(False, REASON_PROPHECY_VIOLATION, cur_view, log, prophecy)
        nxt_log[slot] = {"state": SLOT_COMMITTED, "view": cur_view, "payload": payload}
        nxt_pm[slot] = {"kind": PROPHECY_WILL_COMMIT, "payload": payload}
        return _finish(True, REASON_OK, cur_view, nxt_log, nxt_pm)

    if kind == ACT_VIEW_CHANGE_NULLIFY:
        if not (cur_view < view):
            return _finish(False, REASON_NON_MONOTONE_VIEW, cur_view, log, prophecy)
        if not stephen_quorum_ok(mode, n, f, q_size):
            return _finish(False, REASON_UNDER_QUORUM, cur_view, log, prophecy)
        if cur["state"] == SLOT_COMMITTED:
            return _finish(False, REASON_COMMIT_CONFLICT, cur_view, log, prophecy)
        if not prophecy_allows_nullify(prophecy, slot):
            return _finish(False, REASON_PROPHECY_VIOLATION, cur_view, log, prophecy)
        nv = cur["view"] if cur["state"] == SLOT_NULLIFIED else view
        nxt_log[slot] = {"state": SLOT_NULLIFIED, "view": nv, "payload": 0}
        nxt_pm[slot] = {"kind": PROPHECY_WILL_NULLIFY, "payload": 0}
        return _finish(True, REASON_OK, view, nxt_log, nxt_pm)

    if kind == ACT_VIEW_CHANGE_RECOVER_COMMIT:
        if not (cur_view < view):
            return _finish(False, REASON_NON_MONOTONE_VIEW, cur_view, log, prophecy)
        if not stephen_quorum_ok(mode, n, f, q_size):
            return _finish(False, REASON_UNDER_QUORUM, cur_view, log, prophecy)
        if cur["state"] == SLOT_NULLIFIED:
            return _finish(False, REASON_NULLIFIED_IRREVERSIBLE, cur_view, log, prophecy)
        if cur["state"] == SLOT_COMMITTED:
            if cur["payload"] != payload:
                return _finish(False, REASON_COMMIT_CONFLICT, cur_view, log, prophecy)
            if not prophecy_allows_commit(prophecy, slot, payload):
                return _finish(False, REASON_PROPHECY_VIOLATION, cur_view, log, prophecy)
            nxt_log[slot] = {"state": SLOT_COMMITTED, "view": cur["view"], "payload": cur["payload"]}
            nxt_pm[slot] = {"kind": PROPHECY_WILL_COMMIT, "payload": cur["payload"]}
            return _finish(True, REASON_OK, view, nxt_log, nxt_pm)
        if not prophecy_allows_commit(prophecy, slot, payload):
            return _finish(False, REASON_PROPHECY_VIOLATION, cur_view, log, prophecy)
        nxt_log[slot] = {"state": SLOT_COMMITTED, "view": view, "payload": payload}
        nxt_pm[slot] = {"kind": PROPHECY_WILL_COMMIT, "payload": payload}
        return _finish(True, REASON_OK, view, nxt_log, nxt_pm)

    return _finish(False, REASON_INVALID_SLOT, cur_view, log, prophecy)


@dataclass(frozen=True)
class C11Toolchain:
    kind: str  # "msvc" | "clang" | "gcc"
    compiler_path: str
    compiler_used: str  # Host-path-free public label
    env: dict[str, str]


def _discover_msvc_toolchain() -> C11Toolchain | None:
    if os.name != "nt":
        return None
    pf86 = os.environ.get("ProgramFiles(x86)", "")
    pf = os.environ.get("ProgramFiles", "")
    roots = [
        Path(base) / "Microsoft Visual Studio" / year / ed / "VC" / "Tools" / "MSVC"
        for base in (pf86, pf)
        if base
        for year in ("2022", "2026", "2019")
        for ed in ("BuildTools", "Community", "Professional", "Enterprise")
    ]
    msvc_ver_dir: Path | None = None
    for root in roots:
        if root.is_dir():
            cands = sorted([p for p in root.iterdir() if p.is_dir()], reverse=True)
            for cand in cands:
                if (cand / "bin" / "Hostx64" / "x64" / "cl.exe").is_file():
                    msvc_ver_dir = cand
                    break
        if msvc_ver_dir is not None:
            break
    if msvc_ver_dir is None:
        return None

    kits_root = Path(pf86) / "Windows Kits" / "10" if pf86 else None
    sdk_inc_dirs: list[str] = []
    sdk_lib_dirs: list[str] = []
    if kits_root and (kits_root / "Include").is_dir() and (kits_root / "Lib").is_dir():
        vers = sorted([p for p in (kits_root / "Include").iterdir() if p.is_dir()], reverse=True)
        for vdir in vers:
            ucrt_inc = vdir / "ucrt"
            ucrt_lib = kits_root / "Lib" / vdir.name / "ucrt" / "x64"
            um_lib = kits_root / "Lib" / vdir.name / "um" / "x64"
            if ucrt_inc.is_dir() and ucrt_lib.is_dir() and um_lib.is_dir():
                sdk_inc_dirs = [str(ucrt_inc), str(vdir / "shared"), str(vdir / "um")]
                sdk_lib_dirs = [str(ucrt_lib), str(um_lib)]
                break

    if not sdk_inc_dirs or not sdk_lib_dirs:
        return None

    cl_exe = msvc_ver_dir / "bin" / "Hostx64" / "x64" / "cl.exe"
    bin_dir = str(cl_exe.parent)
    env = dict(os.environ)
    env["PATH"] = bin_dir + os.pathsep + env.get("PATH", "")
    env["INCLUDE"] = os.pathsep.join([str(msvc_ver_dir / "include"), *sdk_inc_dirs])
    env["LIB"] = os.pathsep.join([str(msvc_ver_dir / "lib" / "x64"), *sdk_lib_dirs])
    label = f"msvc-cl-{msvc_ver_dir.name} (/nologo /std:c11 /O1 /Z7 /W4 /WX)"
    return C11Toolchain(kind="msvc", compiler_path=str(cl_exe), compiler_used=label, env=env)


def discover_c11_toolchain() -> C11Toolchain:
    """Resolve an available C11 compiler natively (POSIX clang/gcc or Windows MSVC cl.exe)."""
    for tool_kind, bin_name in (("clang", "clang-18"), ("clang", "clang"), ("gcc", "gcc")):
        found = shutil.which(bin_name)
        if found:
            ver_proc = subprocess.run(
                [found, "--version"],
                check=False,
                capture_output=True,
                text=True,
                timeout=10,
            )
            first_ln = (ver_proc.stdout.splitlines() or [bin_name])[0].strip()
            ver_clean = re.sub(r"[^A-Za-z0-9._ +-]", "", first_ln)[:48]
            label = f"{tool_kind} ({ver_clean}; -std=c11 -O1 -g -Wall -Wextra -Werror)"
            return C11Toolchain(kind=tool_kind, compiler_path=found, compiler_used=label, env=dict(os.environ))

    msvc = _discover_msvc_toolchain()
    if msvc is not None:
        return msvc
    raise RuntimeError("No C11 compiler found (tried clang-18, clang, gcc, MSVC cl.exe)")


def compile_c11_source(src_c: Path, out_exe: Path, tc: C11Toolchain) -> subprocess.CompletedProcess[str]:
    """Compile a C11 source file strictly with warnings-as-errors into `out_exe`."""
    src_abs = src_c.resolve()
    out_abs = out_exe.resolve()
    out_abs.parent.mkdir(parents=True, exist_ok=True)
    if tc.kind == "msvc":
        obj_file = out_abs.with_suffix(".obj")
        pdb_file = out_abs.with_suffix(".pdb")
        cmd = [
            tc.compiler_path,
            "/nologo",
            "/std:c11",
            "/O1",
            "/Z7",
            "/W4",
            "/WX",
            f"/Fo{obj_file}",
            f"/Fd{pdb_file}",
            f"/Fe{out_abs}",
            str(src_abs),
        ]
    else:
        cmd = [
            tc.compiler_path,
            "-std=c11",
            "-O1",
            "-g",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-o",
            str(out_abs),
            str(src_abs),
        ]
    return subprocess.run(
        cmd,
        check=False,
        cwd=out_abs.parent,
        env=tc.env,
        capture_output=True,
        text=True,
        timeout=30,
    )


def _encode_vector_tsv_line(inp: dict[str, Any]) -> str:
    act = inp["action"]
    log = inp["log"]
    pm = inp["prophecy"]
    fields: list[str] = [
        str(int(inp["mode"])),
        str(int(inp["n"])),
        str(int(inp["f"])),
        str(int(inp["current_view"])),
        str(len(log)),
        str(int(act["kind"])),
        str(int(act["view"])),
        str(int(act["slot"])),
        str(int(act["payload"])),
        str(int(act["q_size"])),
    ]
    for s in log:
        fields.extend([str(int(s["state"])), str(int(s["view"])), str(int(s["payload"]))])
    for p in pm:
        fields.extend([str(int(p["kind"])), str(int(p["payload"]))])
    return "\t".join(fields)


def _decode_c11_tsv_line(line: str, num_slots: int) -> dict[str, Any]:
    parts = line.strip().split("\t")
    expected_cols = 6 + 3 * num_slots + 2 * num_slots
    if len(parts) != expected_cols:
        raise ValueError(f"Expected {expected_cols} TSV columns from C11 binary, got {len(parts)}")
    accepted = int(parts[0]) == 1
    reason_code = int(parts[1])
    next_view = int(parts[2])
    pref_len = int(parts[3])
    p_cons = int(parts[4]) == 1
    q_ok = int(parts[5]) == 1
    idx = 6
    nxt_log: list[dict[str, int]] = []
    for _ in range(num_slots):
        nxt_log.append(
            {"state": int(parts[idx]), "view": int(parts[idx + 1]), "payload": int(parts[idx + 2])}
        )
        idx += 3
    nxt_pm: list[dict[str, int]] = []
    for _ in range(num_slots):
        nxt_pm.append({"kind": int(parts[idx]), "payload": int(parts[idx + 1])})
        idx += 2
    return {
        "accepted": accepted,
        "reason_code": reason_code,
        "next_view": next_view,
        "next_log": nxt_log,
        "next_prophecy": nxt_pm,
        "committed_prefix_len": pref_len,
        "prophecy_consistent": p_cons,
        "quorum_ok": q_ok,
    }


def eval_vectors_c11(exe_path: Path, vectors: list[dict[str, Any]], tc: C11Toolchain) -> list[dict[str, Any]]:
    """Stream all JSON vectors into the compiled C11 binary over stdin and decode every output."""
    stdin_payload = "\n".join(_encode_vector_tsv_line(v["input"]) for v in vectors) + "\n"
    proc = subprocess.run(
        [str(exe_path), "--eval-tsv"],
        input=stdin_payload,
        check=False,
        env=tc.env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"C11 binary failed (rc={proc.returncode}): {proc.stderr.strip()}")
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(vectors):
        raise RuntimeError(f"C11 binary emitted {len(lines)} lines for {len(vectors)} vectors")
    return [
        _decode_c11_tsv_line(ln, len(v["input"]["log"]))
        for ln, v in zip(lines, vectors, strict=True)
    ]


def _exact_equal(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(_exact_equal(x, y) for x, y in zip(a, b, strict=True))
    if isinstance(a, dict):
        return set(a.keys()) == set(b.keys()) and all(_exact_equal(a[k], b[k]) for k in a)
    return bool(a == b)


def _flatten_scalars(obj: Any) -> list[float]:
    out: list[float] = []
    if isinstance(obj, bool):
        out.append(1.0 if obj else 0.0)
    elif isinstance(obj, int):
        out.append(float(obj))
    elif isinstance(obj, list):
        for item in obj:
            out.extend(_flatten_scalars(item))
    elif isinstance(obj, dict):
        for k in sorted(obj.keys()):
            out.extend(_flatten_scalars(obj[k]))
    return out


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    if len(xs) != len(ys) or len(xs) < 2:
        return 1.0 if xs == ys else 0.0
    if xs == ys:
        return 1.0
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 and dy == 0.0:
        return 1.0 if xs == ys else 0.0
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return max(-1.0, min(1.0, num / (dx * dy)))


def verify_stephen_three_way_parity(
    golden_path: Path,
    c_source_path: Path,
    *,
    toolchain: C11Toolchain | None = None,
) -> dict[str, Any]:
    """Run full 64/64 3-way parity (`Lean 4.37 <-> C11 <-> Python`) inside a disposable TempDir."""
    tc = toolchain or discover_c11_toolchain()
    raw = golden_path.read_bytes().replace(b"\r\n", b"\n")
    golden_sha = hashlib.sha256(raw).hexdigest()
    doc = json.loads(raw.decode("utf-8"))
    vectors: list[dict[str, Any]] = doc.get("vectors", [])

    with tempfile.TemporaryDirectory(prefix="stephen_c11_") as td:
        exe_name = "stephen_bft_runtime.exe" if os.name == "nt" else "stephen_bft_runtime"
        exe_path = Path(td) / exe_name
        comp = compile_c11_source(c_source_path, exe_path, tc)
        if comp.returncode != 0:
            raise RuntimeError(f"C11 compile failed ({tc.compiler_used}): {comp.stdout}\n{comp.stderr}")

        st_proc = subprocess.run(
            [str(exe_path), "--self-test"],
            check=False,
            env=tc.env,
            capture_output=True,
            text=True,
            timeout=15,
        )
        if st_proc.returncode != 0 or "STEPHEN_C11_SELF_TEST_OK" not in st_proc.stdout:
            raise RuntimeError(f"C11 self-test failed: rc={st_proc.returncode} {st_proc.stdout}")

        c11_outputs = eval_vectors_c11(exe_path, vectors, tc)

    mismatches: list[dict[str, Any]] = []
    lean_scalars: list[float] = []
    py_scalars: list[float] = []
    c11_scalars: list[float] = []
    accept_count = 0
    reject_count = 0

    for row, c11_out in zip(vectors, c11_outputs, strict=True):
        vid = str(row["id"])
        fam = str(row["family"])
        lean_exp = dict(row["expected"])
        py_out = eval_stephen_python(row["input"])
        if lean_exp.get("accepted") is True:
            accept_count += 1
        elif lean_exp.get("accepted") is False:
            reject_count += 1

        lean_vs_py = _exact_equal(lean_exp, py_out)
        lean_vs_c11 = _exact_equal(lean_exp, c11_out)
        py_vs_c11 = _exact_equal(py_out, c11_out)
        if not (lean_vs_py and lean_vs_c11 and py_vs_c11):
            mismatches.append(
                {
                    "id": vid,
                    "family": fam,
                    "lean_vs_py": lean_vs_py,
                    "lean_vs_c11": lean_vs_c11,
                    "py_vs_c11": py_vs_c11,
                    "lean_accepted": lean_exp.get("accepted"),
                    "py_accepted": py_out.get("accepted"),
                    "c11_accepted": c11_out.get("accepted"),
                    "lean_reason": lean_exp.get("reason_code"),
                    "c11_reason": c11_out.get("reason_code"),
                }
            )
        lean_scalars.extend(_flatten_scalars(lean_exp))
        py_scalars.extend(_flatten_scalars(py_out))
        c11_scalars.extend(_flatten_scalars(c11_out))

    total = len(vectors)
    exact_matches = total - len(mismatches)
    agreement = (exact_matches / total) if total > 0 else 0.0
    r_lean_py = _pearson_r(lean_scalars, py_scalars)
    r_lean_c11 = _pearson_r(lean_scalars, c11_scalars)
    r_py_c11 = _pearson_r(py_scalars, c11_scalars)
    max_drift = max(
        max((abs(a - b) for a, b in zip(lean_scalars, py_scalars, strict=True)), default=0.0),
        max((abs(a - b) for a, b in zip(lean_scalars, c11_scalars, strict=True)), default=0.0),
    )
    passed = (
        total == int(doc.get("total_vectors", -1))
        and total > 0
        and len(mismatches) == 0
        and agreement == 1.0
        and r_lean_py == 1.0
        and r_lean_c11 == 1.0
        and r_py_c11 == 1.0
        and max_drift == 0.0
    )
    return {
        "schema_version": "unisonbftcert.stephen_prophecy_parity.v1",
        "paper_ref": "arXiv:2611.23811",
        "verdict": "PASS_THREE_WAY_PARITY" if passed else "FAIL_PARITY_MISMATCH",
        "pass": passed,
        "compiler_used": tc.compiler_used,
        "golden_vectors_sha256": golden_sha,
        "total_vectors": total,
        "accept_vectors": accept_count,
        "reject_vectors": reject_count,
        "exact_matches": exact_matches,
        "agreement_rate": agreement,
        "pearson_r_lean_python": r_lean_py,
        "pearson_r_lean_c11": r_lean_c11,
        "pearson_r_python_c11": r_py_c11,
        "max_abs_drift": max_drift,
        "scalar_comparisons": len(lean_scalars),
        "mismatches": mismatches,
    }


def apply_unified_diff_text(original: str, diff_text: str) -> str:
    """Apply a standard unified diff cleanly in-memory (strict line-context verification)."""
    orig_lines = original.splitlines(keepends=True)
    diff_lines = diff_text.splitlines(keepends=True)
    out: list[str] = []
    orig_idx = 0
    i = 0
    hunk_re = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
    applied_hunks = 0
    while i < len(diff_lines):
        m = hunk_re.match(diff_lines[i])
        if not m:
            i += 1
            continue
        applied_hunks += 1
        start_old = int(m.group(1)) - 1
        if start_old < orig_idx:
            raise ValueError("Overlapping or out-of-order unified diff hunk")
        out.extend(orig_lines[orig_idx:start_old])
        orig_idx = start_old
        i += 1
        while i < len(diff_lines) and not diff_lines[i].startswith("@@ "):
            dl = diff_lines[i]
            if dl.startswith("\\ No newline"):
                i += 1
                continue
            if dl.startswith(" "):
                expected = dl[1:]
                if orig_idx >= len(orig_lines) or orig_lines[orig_idx] != expected:
                    raise ValueError(f"Context mismatch at line {orig_idx + 1}: expected {expected!r}")
                out.append(orig_lines[orig_idx])
                orig_idx += 1
            elif dl.startswith("-"):
                expected = dl[1:]
                if orig_idx >= len(orig_lines) or orig_lines[orig_idx] != expected:
                    raise ValueError(f"Deletion mismatch at line {orig_idx + 1}: expected {expected!r}")
                orig_idx += 1
            elif dl.startswith("+"):
                out.append(dl[1:])
            else:
                break
            i += 1
    if applied_hunks == 0:
        raise ValueError("Unified diff contained 0 hunks")
    out.extend(orig_lines[orig_idx:])
    return "".join(out)


def compute_tree_sha256(root: Path, rel_paths: list[str]) -> str:
    """Compute deterministic SHA-256 fingerprint across live repository subtrees."""
    h = hashlib.sha256()
    for rel in sorted(rel_paths):
        base = root / rel
        if base.is_file():
            h.update(rel.encode("utf-8") + b"\x00" + base.read_bytes() + b"\x00")
        elif base.is_dir():
            for p in sorted(base.rglob("*")):
                if p.is_file() and ".lake" not in p.parts and "__pycache__" not in p.parts:
                    rp = p.relative_to(root).as_posix()
                    h.update(rp.encode("utf-8") + b"\x00" + p.read_bytes() + b"\x00")
    return h.hexdigest()


def run_isolated_c11_mutants(
    repo_root: Path,
    golden_path: Path,
    c_source_path: Path,
    mutant_specs: list[tuple[str, Path, str]],
    *,
    toolchain: C11Toolchain | None = None,
) -> dict[str, Any]:
    """Run all C11 BugInjection mutants inside isolated `TemporaryDirectory()` copies."""
    tc = toolchain or discover_c11_toolchain()
    watched = ["c_stephen", "mutants", "lean/UnisonBftCert", "python", "artifacts/stephen_prophecy_golden_vectors.json"]
    tree_sha_before = compute_tree_sha256(repo_root, watched)

    orig_src = c_source_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    vectors: list[dict[str, Any]] = json.loads(
        golden_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    )["vectors"]

    results: list[dict[str, Any]] = []
    for mutant_id, diff_path, witness_token in mutant_specs:
        diff_raw = diff_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
        diff_sha = hashlib.sha256(diff_raw.encode("utf-8")).hexdigest()
        mutated_src = apply_unified_diff_text(orig_src, diff_raw)

        with tempfile.TemporaryDirectory(prefix=f"stephen_mut_{mutant_id}_") as td:
            td_path = Path(td)
            mut_c = td_path / "stephen_bft_runtime.c"
            mut_c.write_text(mutated_src, encoding="utf-8", newline="\n")
            exe_name = "stephen_mut.exe" if os.name == "nt" else "stephen_mut"
            mut_exe = td_path / exe_name

            comp = compile_c11_source(mut_c, mut_exe, tc)
            if comp.returncode != 0:
                results.append(
                    {
                        "mutant_id": mutant_id,
                        "diff_file": diff_path.relative_to(repo_root).as_posix(),
                        "diff_sha256": diff_sha,
                        "witness_token": witness_token,
                        "compiled_clean": False,
                        "verdict": "COMPILE_ERROR_NOT_WITNESS",
                        "mismatched_vectors": 0,
                        "false_accepts": 0,
                    }
                )
                continue

            c11_outs = eval_vectors_c11(mut_exe, vectors, tc)
            mismatched_ids: list[str] = []
            false_accepts = 0
            for row, c_out in zip(vectors, c11_outs, strict=True):
                exp = dict(row["expected"])
                if not _exact_equal(exp, c_out):
                    mismatched_ids.append(str(row["id"]))
                    if exp["accepted"] is False and c_out["accepted"] is True:
                        false_accepts += 1

            caught = len(mismatched_ids) >= 1 and false_accepts >= 1
            results.append(
                {
                    "mutant_id": mutant_id,
                    "diff_file": diff_path.relative_to(repo_root).as_posix(),
                    "diff_sha256": diff_sha,
                    "witness_token": witness_token,
                    "compiled_clean": True,
                    "verdict": "PASS_BUG_CAUGHT" if caught else "FAIL_SILENT_PASS_MIRAGE",
                    "mismatched_vectors": len(mismatched_ids),
                    "false_accepts": false_accepts,
                    "sample_caught_ids": mismatched_ids[:4],
                }
            )

    tree_sha_after = compute_tree_sha256(repo_root, watched)
    live_unchanged = tree_sha_before == tree_sha_after
    all_caught = (
        len(results) == len(mutant_specs)
        and all(r["verdict"] == "PASS_BUG_CAUGHT" for r in results)
        and live_unchanged
    )
    return {
        "schema_version": "unisonbftcert.stephen_c11_mutants.v1",
        "paper_ref": "arXiv:2611.23811",
        "ok": all_caught,
        "compiler_used": tc.compiler_used,
        "total_mutants": len(results),
        "caught_mutants": sum(1 for r in results if r["verdict"] == "PASS_BUG_CAUGHT"),
        "live_repo_unchanged": live_unchanged,
        "live_tree_sha256_before": tree_sha_before,
        "live_tree_sha256_after": tree_sha_after,
        "results": results,
    }
