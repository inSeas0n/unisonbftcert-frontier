# Security Policy

## Scope & Defensive-Only Verification Posture

`UnisonBftCert` is a defensive-only formal verification and cross-language exact-integer parity repository certifying Byzantine fault-tolerant canonical-integer LLM inference (`arXiv:2612.08359`) in Pure-`Init` Lean `4.37.0` paired with a zero-dependency exact-integer Python reference verifier.

- **Fail-closed quorum & exact-integer verification:** Pillars `P1`–`P4` certify reduction-tree determinism over exact integers, `f + 1` verified-generation honesty and anti-steering under `n >= 3f + 1`, `2f + 1` checkpoint quorum intersection and accountable Byzantine equivocation slashing, and `K`-token speculative-batch rejection on single-token corruption.
- **Read-only Channel-1 audit:** `scripts/channel1_connectome_unison_audit.py` operates strictly read-only (`0` writes to external state, `0 B` GPU) and emits path-redacted receipts with zero repository-embargo or host-path leakage.
- **Zero external network calls:** All proofs, golden-vector parity checks, red-team tests, and verification scripts execute deterministically offline (`0` network mutations, `0` exploit or DoS payloads).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `UnisonBftCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
