#!/usr/bin/env python3
"""Comprehensive archival, parity, Channel-1, TCB, and governance test suite for UnisonBftCert."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from verify_parity import verify_golden_vectors

from scripts.build_comparator import compute_comparator_hash
from scripts.channel1_connectome_unison_audit import run_channel1_audit
from scripts.trust_audit import (
    run_hard_negative_self_tests,
    scan_trust_boundary,
    strip_lean_comments_and_strings,
)

REPO_ROOT = Path(__file__).resolve().parent.parent

EXPECTED_CORE_VERSION = "2.0.0"
EXPECTED_CORE_COMMIT = "f195c7e6e3f2d26ea8346d56290e245bbb4ab3a0"
EXPECTED_CORE_SHA256 = "70b26e3c3f774b0b06b71ea53a3c6af8cd9599fa52db77fc4a46f228d2df3044"
EXPECTED_CORE_BYTES = 318445
EXPECTED_TOTAL_VECTORS = 128
EXPECTED_STEPHEN_VECTORS = 64
EXPECTED_CHALLENGE_PINS = 60
EXPECTED_CHALLENGE_EXAMPLES = 60
EXPECTED_VERIFY_AXIOMS_PINS = 81
EXPECTED_NEG_FILES = 13
EXPECTED_NAMESPACE_AXIOMS = {
    "UnisonBftCert": (2, 2),
    "UnisonBftCert.Core": (8, 13),
    "UnisonBftCert.Proofs": (15, 41),
}

HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]+(?:Users|Anti"
    + r"gravity)"
    + r"|/mnt/[a-z]/+(?:Users|Anti"
    + r"gravity)"
    + r"|AppData[/\\]+Local[/\\]+Temp"
    + r"|\b"
    + "jd"
    + "end"
    + r"\b)",
    re.IGNORECASE,
)

FORBIDDEN_LABELS = (
    "Google " + "Research",
    "Anthro" + "pic",
    "NATURE " + "2-COL",
    "Nature " + "Preprint PDF",
)


def _sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _parse_axiom_pins(lean_file: Path) -> dict[str, str]:
    txt = lean_file.read_text(encoding="utf-8")
    pins: dict[str, str] = {}
    for m in re.finditer(
        r"/--\s*info:\s*'([^']+)'\s+(does not depend on any axioms|depends on axioms: \[[^\]]+\])\s*-/",
        txt,
    ):
        pins[m.group(1)] = m.group(2)
    return pins


def test_constellation_core_v200_pin_exact() -> None:
    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    pin_path = REPO_ROOT / "artifacts" / "constellation_core_pin.json"
    assert vendor.is_file() and pin_path.is_file()
    raw = vendor.read_bytes()
    assert b"\r\n" not in raw
    assert len(raw) == EXPECTED_CORE_BYTES
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_CORE_SHA256
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    assert pin["version"] == EXPECTED_CORE_VERSION
    assert pin["tag_commit"] == EXPECTED_CORE_COMMIT
    assert pin["sha256"] == EXPECTED_CORE_SHA256
    assert pin["bytes"] == EXPECTED_CORE_BYTES


def test_golden_vectors_128_exact_parity_and_mutation_rejection(tmp_path: Path) -> None:
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    assert golden_path.is_file()
    res = verify_golden_vectors(golden_path)
    assert res["pass"] is True
    assert res["total_vectors"] == EXPECTED_TOTAL_VECTORS
    assert res["exact_matches"] == EXPECTED_TOTAL_VECTORS
    assert res["agreement_rate"] == 1.0
    assert res["pearson_r"] == 1.0
    assert res["max_abs_drift"] == 0.0
    assert res["mismatches"] == []
    assert len(res["families"]) == 8
    assert all(cnt == 16 for cnt in res["families"].values())

    # Hard-negative mutation check: corrupting a single integer output MUST fail closed
    mutated = json.loads(golden_path.read_text(encoding="utf-8"))
    mutated["vectors"][0]["expected"]["dot_forward"] = 1001
    bad_path = tmp_path / "mutated_golden.json"
    bad_path.write_text(json.dumps(mutated), encoding="utf-8", newline="\n")
    bad_res = verify_golden_vectors(bad_path)
    assert bad_res["pass"] is False
    assert len(bad_res["mismatches"]) == 1

    # Hard-negative bool/int type-confusion check: replacing bool True with int 1 MUST fail closed
    type_mut = json.loads(golden_path.read_text(encoding="utf-8"))
    type_mut["vectors"][0]["expected"]["dot_match"] = 1
    type_bad = tmp_path / "type_mut_golden.json"
    type_bad.write_text(json.dumps(type_mut), encoding="utf-8", newline="\n")
    type_res = verify_golden_vectors(type_bad)
    assert type_res["pass"] is False
    assert len(type_res["mismatches"]) == 1


def test_channel1_connectome_read_only_audit(tmp_path: Path) -> None:
    # Offline deterministic fallback with zero external writes
    receipt = run_channel1_audit(
        spherelut_parity_path=REPO_ROOT / "nonexistent_parity.json",
        mirage_report_path=REPO_ROOT / "nonexistent_mirage.json",
        freeze_ledger_path=REPO_ROOT / "nonexistent_ledger.json",
    )
    assert receipt["ok"] is True
    assert receipt["read_only_enforced"] is True
    assert receipt["external_writes"] == 0
    assert receipt["gpu_vram_mib"] == 0
    assert receipt["spherelut_audit"]["zero_float_drift_verified"] is True
    assert receipt["mirage_bench_audit"]["overall_pass"] is True
    assert receipt["unison_quorum_margin_sweep"]["all_passed"] is True

    # Fail-closed negative check: empty {} parity_meta.json MUST fail closed
    empty_sp = tmp_path / "empty_parity.json"
    empty_sp.write_text("{}\n", encoding="utf-8", newline="\n")
    bad_ch1 = run_channel1_audit(
        spherelut_parity_path=empty_sp,
        mirage_report_path=REPO_ROOT / "nonexistent_mirage.json",
        freeze_ledger_path=REPO_ROOT / "nonexistent_ledger.json",
    )
    assert bad_ch1["ok"] is False
    assert bad_ch1["spherelut_audit"]["zero_float_drift_verified"] is False

    # Tracked redacted artifact check
    art_path = REPO_ROOT / "artifacts" / "channel1_unison_audit.json"
    assert art_path.is_file()
    art = json.loads(art_path.read_text(encoding="utf-8"))
    assert art["ok"] is True
    assert art["read_only_enforced"] is True
    assert art["external_writes"] == 0
    assert art["gpu_vram_mib"] == 0


def test_verify_axioms_and_challenge_pins_strictly_propext() -> None:
    va_pins = _parse_axiom_pins(REPO_ROOT / "lean" / "VerifyAxioms.lean")
    ch_pins = _parse_axiom_pins(REPO_ROOT / "lean" / "Challenge.lean")
    ch_txt = (REPO_ROOT / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    ch_examples = len(re.findall(r"^example\b", ch_txt, re.MULTILINE))
    assert len(va_pins) == EXPECTED_VERIFY_AXIOMS_PINS
    assert len(ch_pins) == EXPECTED_CHALLENGE_PINS
    assert ch_examples == EXPECTED_CHALLENGE_EXAMPLES

    for name, msg in {**va_pins, **ch_pins}.items():
        assert "Classical.choice" not in msg, f"Disallowed Classical.choice in {name}"
        assert "Quot.sound" not in msg, f"Disallowed Quot.sound in {name}"
        assert "sorryAx" not in msg, f"Disallowed sorryAx in {name}"
        assert msg in (
            "does not depend on any axioms",
            "depends on axioms: [propext]",
        ), f"Unexpected axioms for {name}: {msg}"

    # Verify per-namespace splits match exact locked counts
    splits: dict[str, list[int]] = {}
    for name, msg in va_pins.items():
        ns = name.rsplit(".", 1)[0]
        pair = splits.setdefault(ns, [0, 0])
        if msg == "does not depend on any axioms":
            pair[0] += 1
        else:
            pair[1] += 1
    assert {k: tuple(v) for k, v in splits.items()} == EXPECTED_NAMESPACE_AXIOMS

    # Verify 100% of project-owned public theorems in lean/ are audited in VerifyAxioms.lean
    lean_dir = REPO_ROOT / "lean"
    found_pub: set[str] = set()
    for lf in sorted(lean_dir.rglob("*.lean")):
        if "Vendor" in lf.parts or "neg" in lf.parts:
            continue
        if lf.name in (
            "VerifyAxioms.lean",
            "Challenge.lean",
            "EmitGoldenVectors.lean",
            "EmitStephenVectors.lean",
        ):
            continue
        stripped = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        ns = ""
        for line in stripped.splitlines():
            mns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
            if mns:
                ns = mns.group(1)
            mt = re.match(r"^\s*theorem\s+([A-Za-z0-9_']+)", line)
            if mt:
                found_pub.add(f"{ns}.{mt.group(1)}" if ns else mt.group(1))
    assert found_pub == set(va_pins.keys())


def test_negative_controls_lowercase_ntfs_safe() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    assert neg_dir.is_dir()
    all_names = sorted(p.name for p in neg_dir.glob("*.lean"))
    assert len(all_names) == EXPECTED_NEG_FILES
    assert [n for n in all_names if n.startswith("Neg")] == []
    assert all(n.startswith("neg_") for n in all_names)
    for nf in sorted(neg_dir.glob("*.lean")):
        stripped = strip_lean_comments_and_strings(nf.read_text(encoding="utf-8"))
        assert not re.search(r"\bsorry\b", stripped), f"Literal sorry in {nf.name}"


def test_dual_tcb_anti_goodhart_self_tests_and_dynamic_sorry_rejection(tmp_path: Path) -> None:
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["passed"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["strata_4_project_owned"]["tier1_ratio"] <= 0.05
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["total_cases"] >= 17
    assert st["passed_cases"] == st["total_cases"]

    # Dynamic sorry rejection in disposable tmp_path
    (tmp_path / "lean" / "UnisonBftCert" / "Spec").mkdir(parents=True)
    (tmp_path / "lean" / "UnisonBftCert" / "Spec" / "SecuritySpec.lean").write_text(
        "def s : Nat := 1\n", encoding="utf-8"
    )
    (tmp_path / "lean" / "UnisonBftCert" / "Bad.lean").write_text(
        "theorem bad : False := sorry\n", encoding="utf-8"
    )
    bad_rep = scan_trust_boundary(tmp_path, max_tier1_ratio=0.5)
    assert bad_rep["passed"] is False
    assert bad_rep["lean_holes_count"] == 1

    # Disk parity with artifacts/trust_boundary_report.json
    disk_path = REPO_ROOT / "artifacts" / "trust_boundary_report.json"
    assert disk_path.is_file()
    disk = json.loads(disk_path.read_text(encoding="utf-8"))
    assert (
        disk["strata_4_project_owned"]["tier1_spec_loc"]
        == rep["strata_4_project_owned"]["tier1_spec_loc"]
    )
    assert (
        disk["strata_4_project_owned"]["total_project_owned_loc"]
        == rep["strata_4_project_owned"]["total_project_owned_loc"]
    )
    assert (
        disk["stratum_5_vendored_canon"]["full_repo_loc"]
        == rep["stratum_5_vendored_canon"]["full_repo_loc"]
    )


def test_comparator_and_formalization_yaml_parity() -> None:
    comp_root = REPO_ROOT / "comparator.json"
    comp_mirror = REPO_ROOT / "comparator" / "unisonbft.json"
    assert comp_root.is_file() and comp_mirror.is_file()
    assert comp_root.read_bytes() == comp_mirror.read_bytes()

    comp = json.loads(comp_root.read_text(encoding="utf-8"))
    assert comp["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert comp["solution_module"] == "UnisonBftCert"
    assert comp["challenge_module"] == "Challenge"
    assert comp["lake_dir"] == "lean"
    assert len(comp["theorem_names"]) == EXPECTED_CHALLENGE_PINS
    for rel, expected_sha in comp["file_sha256"].items():
        assert _sha256_lf(REPO_ROOT / rel) == expected_sha

    fy_path = REPO_ROOT / "formalization.yaml"
    assert fy_path.is_file()
    fy_txt = fy_path.read_text(encoding="utf-8")
    va_pins = _parse_axiom_pins(REPO_ROOT / "lean" / "VerifyAxioms.lean")
    decls = re.findall(r'^\s*-\s+declaration:\s+"([^"]+)"', fy_txt, re.MULTILINE)
    assert len(decls) == EXPECTED_CHALLENGE_PINS
    for d in decls:
        assert d in va_pins, f"formalization.yaml declaration missing from VerifyAxioms.lean: {d}"


def test_report_theorem_names_exist_in_verify_axioms() -> None:
    report_path = REPO_ROOT / "docs" / "REPORT.md"
    assert report_path.is_file()
    report_txt = report_path.read_text(encoding="utf-8")
    va_pins = set(_parse_axiom_pins(REPO_ROOT / "lean" / "VerifyAxioms.lean").keys())
    cited = set(re.findall(r"`(UnisonBftCert(?:\.[A-Za-z0-9_']+)+)`", report_txt))
    checked = 0
    for sym in sorted(cited):
        leaf = sym.rsplit(".", 1)[-1]
        if leaf == "lean" or not leaf[0].islower():
            continue
        assert sym in va_pins, f"Theorem cited in docs/REPORT.md not in VerifyAxioms.lean: {sym}"
        checked += 1
    assert checked >= 15


def test_host_leak_regex_catches_json_escaped_paths_and_repo_is_clean() -> None:
    fake_escaped = json.dumps({"repo_root": "C:" + "\\" + "Anti" + "gravity" + "\\" + "foo"})
    assert HOST_LEAK_RE.search(fake_escaped) is not None

    skip_dirs = {
        ".git",
        ".lake",
        ".pytest_cache",
        ".ruff_cache",
        ".venv",
        "__pycache__",
        "build",
        "out",
        "tmp",
    }
    text_exts = {
        ".lean",
        ".py",
        ".c",
        ".h",
        ".diff",
        ".sh",
        ".json",
        ".sha256",
        ".toml",
        ".yaml",
        ".yml",
        ".md",
        ".txt",
        ".svg",
        ".cff",
    }
    assert not (REPO_ROOT / "lean-toolchain").exists()
    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(REPO_ROOT)
        if any(part in skip_dirs for part in rel.parts):
            continue
        if p.suffix in text_exts:
            raw = p.read_bytes()
            assert b"\r\n" not in raw, f"CRLF detected in {rel.as_posix()}"
            txt = raw.decode("utf-8")
            assert HOST_LEAK_RE.search(txt) is None, f"Host path leak in {rel.as_posix()}"
            for lbl in FORBIDDEN_LABELS:
                assert lbl not in txt, f"Forbidden label {lbl!r} in {rel.as_posix()}"


def test_verify_all_report_has_no_volatile_elapsed_sec() -> None:
    vr_path = REPO_ROOT / "artifacts" / "verify_all_report.json"
    assert vr_path.is_file()
    vr = json.loads(vr_path.read_text(encoding="utf-8"))
    assert vr["ok"] is True
    assert "elapsed_sec" not in vr
    assert "duration_sec" not in vr
    assert vr["golden_vectors_parity"]["total_vectors"] == EXPECTED_TOTAL_VECTORS
    assert vr["negative_controls"]["passed"] == EXPECTED_NEG_FILES
