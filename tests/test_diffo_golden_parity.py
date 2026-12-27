#!/usr/bin/env python3
"""Diffo C3/A end-to-end Lean-to-Python golden-vector parity & mutation negative-control test."""

from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from verify_parity import verify_golden_vectors  # noqa: E402


def test_diffo_lean_model_vs_python_reference_accept_and_reject() -> None:
    """Verify 100% Lean-emitted golden_vectors.json parity against live python/unison_bft.py reference."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    assert golden_path.is_file(), "Missing Lean-emitted artifacts/golden_vectors.json"

    lean_doc = json.loads(golden_path.read_text(encoding="utf-8"))
    vectors = lean_doc["vectors"]
    assert len(vectors) == lean_doc["total_vectors"] == 128

    # Ensure non-vacuous coverage of both accept (valid/safe) and reject (invalid/unsafe) outcomes.
    accept_rows = [
        v for v in vectors
        if any(val is True for val in v["expected"].values())
    ]
    reject_rows = [
        v for v in vectors
        if any(val is False for val in v["expected"].values())
    ]
    assert len(accept_rows) >= 20, "Insufficient accept vectors in Lean golden set"
    assert len(reject_rows) >= 20, "Insufficient reject vectors in Lean golden set"

    py_out = verify_golden_vectors(golden_path)
    assert py_out["pass"] is True
    assert py_out["total_vectors"] == 128
    assert py_out["exact_matches"] == 128
    assert py_out["agreement_rate"] == 1.0
    assert py_out["pearson_r"] == 1.0
    assert py_out["max_abs_drift"] == 0.0
    assert py_out["mismatches"] == []


def test_diffo_planted_mutation_negative_control_must_fail(tmp_path: Path) -> None:
    """Mutation negative control: tampering a Lean expected outcome MUST trigger drift_detected."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    mutant_doc = copy.deepcopy(json.loads(golden_path.read_text(encoding="utf-8")))

    flipped = False
    for row in mutant_doc["vectors"]:
        for key, val in row["expected"].items():
            if isinstance(val, bool):
                row["expected"][key] = not val
                flipped = True
                break
        if flipped:
            break
    assert flipped, "No boolean expected field found to plant mutant"

    mutant_path = tmp_path / "tampered_golden_vectors.json"
    mutant_path.write_text(json.dumps(mutant_doc, indent=2) + "\n", encoding="utf-8", newline="\n")

    mutant_res = verify_golden_vectors(mutant_path)
    drift_detected = (not mutant_res["pass"]) and (len(mutant_res["mismatches"]) >= 1)
    assert drift_detected is True, "Parity verifier must_fail on planted golden-vector mutant"
    assert mutant_res["agreement_rate"] < 1.0
