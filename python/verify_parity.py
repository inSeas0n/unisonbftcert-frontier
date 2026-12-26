#!/usr/bin/env python3
"""Lean-to-Python exact golden-vector parity verifier for UnisonBftCert (`arXiv:2612.08359`).

Verifies 100% of Lean-emitted `artifacts/golden_vectors.json` rows bit-for-bit against
zero-dependency `python/unison_bft.py`, enforcing exact key-set equality (fail-closed on
missing or extra fields), `agreement_rate == 1.0`, `pearson_r == 1.0`, and `max_abs_drift == 0.0`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from unison_bft import evaluate_vector_row  # noqa: E402

RATIONAL_PAIR_KEYS = frozenset({"exact_rat", "margin_rat"})


def _exact_equal(a: Any, b: Any) -> bool:
    """Strict recursive type-and-value equality (rejects bool/int conflation like True == 1)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(_exact_equal(x, y) for x, y in zip(a, b, strict=True))
    if isinstance(a, dict):
        return set(a.keys()) == set(b.keys()) and all(_exact_equal(a[k], b[k]) for k in a)
    return bool(a == b)


def _extract_numeric_scalars(obj: Any, key: str = "") -> list[float]:
    """Flatten exact numeric fields (ints, bools as 0/1, rational pairs for explicit rational keys)."""
    out: list[float] = []
    if isinstance(obj, bool):
        out.append(1.0 if obj else 0.0)
    elif isinstance(obj, int):
        out.append(float(obj))
    elif isinstance(obj, list):
        if (
            key in RATIONAL_PAIR_KEYS
            and len(obj) == 2
            and all(isinstance(x, int) and not isinstance(x, bool) for x in obj)
            and obj[1] > 0
        ):
            out.append(float(Fraction(obj[0], obj[1])))
        else:
            for item in obj:
                out.extend(_extract_numeric_scalars(item))
    elif isinstance(obj, dict):
        for k in sorted(obj.keys()):
            out.extend(_extract_numeric_scalars(obj[k], key=k))
    return out


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    if len(xs) != len(ys) or len(xs) < 2:
        return 1.0 if xs == ys else 0.0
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


def verify_golden_vectors(golden_path: Path) -> dict[str, Any]:
    """Verify every golden vector row fail-closed against `python/unison_bft.py`."""
    raw = golden_path.read_bytes().replace(b"\r\n", b"\n")
    sha = hashlib.sha256(raw).hexdigest()
    doc = json.loads(raw.decode("utf-8"))
    vectors = doc.get("vectors", [])
    declared_total = doc.get("total_vectors", -1)

    families: dict[str, int] = {}
    mismatches: list[dict[str, Any]] = []
    exp_scalars: list[float] = []
    act_scalars: list[float] = []

    for row in vectors:
        vid = str(row["id"])
        fam = str(row["family"])
        families[fam] = families.get(fam, 0) + 1
        expected = dict(row["expected"])
        actual = evaluate_vector_row(fam, row["input"])

        if set(actual.keys()) != set(expected.keys()):
            mismatches.append(
                {
                    "id": vid,
                    "family": fam,
                    "reason": "key_set_mismatch",
                    "expected_keys": sorted(expected.keys()),
                    "actual_keys": sorted(actual.keys()),
                }
            )
            continue

        row_diffs: dict[str, Any] = {}
        for k in sorted(expected.keys()):
            if not _exact_equal(actual[k], expected[k]):
                row_diffs[k] = {"expected": expected[k], "actual": actual[k]}
        if row_diffs:
            mismatches.append({"id": vid, "family": fam, "diffs": row_diffs})

        exp_scalars.extend(_extract_numeric_scalars(expected))
        act_scalars.extend(_extract_numeric_scalars(actual))

    total = len(vectors)
    exact_matches = total - len(mismatches)
    agreement = (exact_matches / total) if total > 0 else 0.0
    max_drift = (
        max((abs(a - b) for a, b in zip(exp_scalars, act_scalars, strict=True)), default=0.0)
        if len(exp_scalars) == len(act_scalars)
        else float("inf")
    )
    r_val = _pearson_r(exp_scalars, act_scalars) if len(exp_scalars) == len(act_scalars) else 0.0
    passed = (
        total > 0
        and total == declared_total
        and len(mismatches) == 0
        and agreement == 1.0
        and max_drift == 0.0
        and r_val == 1.0
    )
    return {
        "schema_version": "unisonbftcert.parity_receipt.v1",
        "pass": passed,
        "golden_vectors_sha256": sha,
        "total_vectors": total,
        "declared_total": declared_total,
        "exact_matches": exact_matches,
        "agreement_rate": agreement,
        "pearson_r": r_val,
        "max_abs_drift": max_drift,
        "scalar_comparisons": len(exp_scalars),
        "families": dict(sorted(families.items())),
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="UnisonBftCert Lean-to-Python Golden-Vector Parity Verifier")
    ap.add_argument(
        "--golden",
        default=str(REPO_ROOT / "artifacts" / "golden_vectors.json"),
        help="Path to golden_vectors.json",
    )
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--write", default="", help="Optional path to write parity receipt JSON")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    res = verify_golden_vectors(Path(args.golden))
    payload = json.dumps(res, indent=2 if (args.pretty or args.write) else None) + "\n"
    if args.write:
        out = Path(args.write)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if res["pass"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
