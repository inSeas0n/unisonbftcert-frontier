#!/usr/bin/env python3
"""64/64 3-way parity (`Lean 4.37 <-> C11 <-> Python`), tampered-JSON fail-closed check,
and 4/4 isolated `TemporaryDirectory()` C11 BugInjection mutant suite for Stephen Cross-View
Prophecy (`arXiv:2611.23811`: Corfu / NOPaxos / LazyLog / SwitchBFT).
"""

from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from stephen_prophecy import (  # noqa: E402
    discover_c11_toolchain,
    run_isolated_c11_mutants,
    verify_stephen_three_way_parity,
)

GOLDEN_PATH = REPO_ROOT / "artifacts" / "stephen_prophecy_golden_vectors.json"
C_SOURCE_PATH = REPO_ROOT / "c_stephen" / "stephen_bft_runtime.c"
MUTANT_SPECS = [
    (
        "m01",
        REPO_ROOT / "mutants" / "m01_stephen_under_quorum_merge.diff",
        "WITNESS_M01_UNDER_QUORUM_VIEW_CHANGE",
    ),
    (
        "m02",
        REPO_ROOT / "mutants" / "m02_stephen_overwrite_nullified_slot.diff",
        "WITNESS_M02_OVERWRITE_NULLIFIED_SLOT",
    ),
    (
        "m03",
        REPO_ROOT / "mutants" / "m03_stephen_accept_stale_view_msg.diff",
        "WITNESS_M03_STALE_VIEW_SEQUENCER_MSG",
    ),
    (
        "m04",
        REPO_ROOT / "mutants" / "m04_stephen_skip_prophecy_check.diff",
        "WITNESS_M04_SKIP_PROPHECY_CHECK",
    ),
]


def test_stephen_prophecy_64_three_way_parity_lean_c11_python() -> None:
    """Assert 64/64 exact 3-way parity (`32` accept + `32` reject, `r = 1.0`, `0.0` drift)."""
    assert GOLDEN_PATH.is_file(), "Missing Lean-emitted artifacts/stephen_prophecy_golden_vectors.json"
    assert C_SOURCE_PATH.is_file(), "Missing c_stephen/stephen_bft_runtime.c"

    tc = discover_c11_toolchain()
    res = verify_stephen_three_way_parity(GOLDEN_PATH, C_SOURCE_PATH, toolchain=tc)
    assert res["verdict"] == "PASS_THREE_WAY_PARITY"
    assert res["pass"] is True
    assert res["total_vectors"] == 64
    assert res["accept_vectors"] == 32
    assert res["reject_vectors"] == 32
    assert res["exact_matches"] == 64
    assert res["agreement_rate"] == 1.0
    assert res["pearson_r_lean_python"] == 1.0
    assert res["pearson_r_lean_c11"] == 1.0
    assert res["pearson_r_python_c11"] == 1.0
    assert res["max_abs_drift"] == 0.0
    assert res["mismatches"] == []
    assert res["compiler_used"] != ""


def test_stephen_prophecy_tampered_json_fails_closed(tmp_path: Path) -> None:
    """Tampering a single expected field in a copy of the golden JSON MUST return FAIL_PARITY_MISMATCH."""
    doc = copy.deepcopy(json.loads(GOLDEN_PATH.read_text(encoding="utf-8")))
    doc["vectors"][0]["expected"]["accepted"] = not doc["vectors"][0]["expected"]["accepted"]
    tampered = tmp_path / "tampered_stephen_vectors.json"
    tampered.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8", newline="\n")

    tc = discover_c11_toolchain()
    res = verify_stephen_three_way_parity(tampered, C_SOURCE_PATH, toolchain=tc)
    assert res["verdict"] == "FAIL_PARITY_MISMATCH"
    assert res["pass"] is False
    assert len(res["mismatches"]) >= 1
    assert res["agreement_rate"] < 1.0


def test_stephen_prophecy_4_isolated_tempdir_c11_mutants_caught_and_live_tree_unchanged() -> None:
    """All 4 BugInjection C11 mutants must compile cleanly in isolated TempDirs, trigger
    `PASS_BUG_CAUGHT`, and leave the live repository tree SHA-256 bit-exact unchanged.
    """
    tc = discover_c11_toolchain()
    report = run_isolated_c11_mutants(
        REPO_ROOT,
        GOLDEN_PATH,
        C_SOURCE_PATH,
        MUTANT_SPECS,
        toolchain=tc,
    )
    assert report["ok"] is True
    assert report["total_mutants"] == 4
    assert report["caught_mutants"] == 4
    assert report["live_repo_unchanged"] is True
    assert report["live_tree_sha256_before"] == report["live_tree_sha256_after"]
    for item in report["results"]:
        assert item["compiled_clean"] is True, f"Mutant {item['mutant_id']} failed to compile"
        assert item["verdict"] == "PASS_BUG_CAUGHT", f"Mutant {item['mutant_id']} escaped: {item}"
        assert item["mismatched_vectors"] >= 1
        assert item["false_accepts"] >= 1
