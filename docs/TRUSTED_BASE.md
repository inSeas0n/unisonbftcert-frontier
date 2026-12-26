# Trusted Computing Base & Anti-Goodhart Dual-TCB Accounting (`UnisonBftCert`)

This document defines the exact verification boundary for **`UnisonBftCert v1.0.0`** (`arXiv:2612.08359`) and enforces **Anti-Goodhart Dual-TCB accounting**: verbatim vendored canon (`lean/Vendor/ConstellationCoreSingle.lean`, `ConstellationCore v2.0.0`) is strictly excluded from both the Tier-1 numerator and the project-owned denominator, preventing denominator inflation from disguising an oversized specification surface.

## 1. Four-Strata Project-Owned & Five-Strata Full-Repo TCB Breakdown

Measured programmatically by `python -B scripts/trust_audit.py --self-test --write artifacts/trust_boundary_report.json --pretty` after source freeze (`24` project-owned code files + `1` vendored canon file = `25` total files; `lean/neg/` excluded as intentionally failing negative controls):

| Stratum | Scope | Code LOC | Share of Project (`4,310` LOC) | Share of Full Repo (`10,036` LOC) | Audit Role |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Stratum 1 (Tier-1 Spec)** | `lean/UnisonBftCert/Spec/SecuritySpec.lean` (dynamic transitive import closure = `49` LOC; imports only `Vendor.ConstellationCoreSingle`) | **`49`** | **`1.1369%`** (`<= 5.00%`) | `0.4882%` | **Human-reviewed normative specification** (10 declarative `Prop` definitions + constructive `ubIntAt`, `0` orphaned) |
| **Stratum 2 (Tier-2 Models)** | `lean/UnisonBftCert/Core.lean` (`191`), `Spec/{ArgmaxAndBatchVerify 52, CanonicalIntLayer 51, CheckpointEquivocation 41, VerifiedGenQuorum 29, Channel1SphereLutBridge 27}.lean` | `391` | `9.0719%` | `3.8960%` | Executable exact-integer models, witness definitions, and constructive algebraic helpers |
| **Stratum 3 (Disjoint Proofs)** | `Proofs/{ArgmaxAndBatchVerify 294, CheckpointEquivocation 112, CanonicalIntLayer 88, Channel1SphereLutBridge 68, VerifiedGenQuorum 64}.lean`, `UnisonBftCert.lean` (`90`), `Challenge.lean` (`306`), `VerifyAxioms.lean` (`123`), `EmitGoldenVectors.lean` (`455`) | `1,600` | `37.1230%` | `15.9426%` | Machine-checked Lean `4.37.0` proofs, axiom pins, and JSON golden-vector emitter |
| **Stratum 4 (Safe Host Code)** | `python/{unison_bft 339, verify_parity 143}.py`, `scripts/{trust_audit 675, verify_all 401, channel1_connectome_unison_audit 222, build_comparator 100}.py`, `tests/{test_unisonbftcert 300, test_red_team 90}.py` | `2,270` | `52.6682%` | `22.6186%` | Zero-dependency stdlib Python (`hashlib`/`struct`/`Fraction`), parity checks, red-team suite, audits |
| **4-Strata Project Total** | **All project-owned Lean + Python (`24` files)** | **`4,310`** | **`100.0000%`** | `42.9454%` | **Anti-Goodhart denominator for Tier-1 `<= 5.00%` gate** |
| **Stratum 5 (Vendored Canon)** | `lean/Vendor/ConstellationCoreSingle.lean` (`ConstellationCore v2.0.0`, `7,131` raw lines, `318,445` bytes, SHA-256 `70b26e3c...df3044`) | `5,726` | *Excluded* | `57.0546%` | Verbatim unmodified shared Pure-`Init` proof canon (`PIN_VERIFIED`, `49` refs across `7` pillars, `0` duplicates) |
| **5-Strata Full-Repo Total** | **All `25` Lean + Python code files** | **`10,036`** | — | **`100.0000%`** | Complete repository code inventory |

### Transitive Tier-1 Import Closure

`scripts/trust_audit.py` computes the transitive project-owned `import` closure of `TIER1_FILES` dynamically (enforcing `tier1_closure_ratio <= 5.00%`). Because `lean/UnisonBftCert/Spec/SecuritySpec.lean` imports **only** `Vendor.ConstellationCoreSingle` (`0` project-owned Tier-2 imports), the transitive project-owned Tier-1 import closure equals `49` LOC (`1.1369% <= 5.00%`). Every one of its `10` normative specifications is universally discharged in `lean/UnisonBftCert/Proofs/` and mirrored in `lean/Challenge.lean` (`0` orphaned predicates).

## 2. Exact Reconciliation with `rc trust-audit boundary`

Running `rc trust-audit boundary . --exclude-dir neg --pretty` (archived redacted at `artifacts/rc_trust_boundary_receipt.json`) yields:

- **Verdict:** `PASS_BOUNDARY_WITHIN_BUDGET`, `beta_audit = 0.0000%` (`limit 5.00%`), `sorry_count = 0`, `critical_lean_hole_count = 0`, `boundary_loc = 0`, `gpu_vram_mib = 0`.
- **Files scanned:** `25` total (`17` Lean + `8` Python) — exact 1:1 match with `scripts/trust_audit.py`.
- **Lean LOC reconciliation:** `49 + 391 + 1,600 + 5,726 = 7,766` == `rc machine_verified_loc = 7,766` (**`0`-LOC Lean delta**).
- **Python LOC reconciliation:** `scripts/trust_audit.py` counts `2,270` Python code LOC == `rc safe_host_loc = 2,270` (**`0`-LOC Python delta**; **`0`-LOC total delta** across all `10,036` code LOC).

## 3. Kernel Replay, Axiom Ceiling & Hard-Negative Scanner Self-Tests

1. **Five-Kernel Independent Replay (`KERNEL_PARANOID`):** All `40` headline theorems pinned in `lean/Challenge.lean` are exported and independently replayed across `5/5` Lean 4 kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) with zero `sorryAx`, zero `native_decide`, zero `Classical.choice`, and zero `Quot.sound` (strictly $`\subseteq \{\mathrm{propext}\}`$).
2. **Seventeen Hard-Negative Scanner Self-Tests (`17/17` PASS):** `scripts/trust_audit.py --self-test` verifies `anti_goodhart_vendor_excluded` (a 600-LOC vendored canon cannot rescue a `20%` project-owned Tier-1 breach), dynamic transitive Tier-1 import-closure breach rejection, Lean hole detection after `"--"` string literals, escaped-quote char literals, primed identifiers (`s'`), nested `/- ... -/` block comments, interpolated `s!"{sorry}"` / `m!"{sorry}"` strings (including nested inner-quote `"--"` interpolations), raw `r#"..."#` strings with embedded `"--"` text, and benign double-backtick Name literals (`` ``sorryAx ``), plus zero-exemption Python `ast.parse`/`ast.walk` detection of direct/aliased `eval()`, `os.system()`, `getattr(builtins, 'eval')`, and constant/variable `subprocess.run(..., shell=...)` kwargs while accepting benign string literals.
3. **Nine Lowercase Negative Controls (`lean/neg/neg_01..09.lean`, `9/9` genuine `rc = 1`):** Refute false claims across all five pillars (`P1`–`P5`), concrete separation witnesses (`W1`–`W3`), and the `Classical.choice` axiom ceiling without using literal `sorry`.
4. **Zero Escape Findings (`rc purple audit-escapes --strict`):** `0` findings across `ESC-01` through `ESC-10`, including non-vacuity witness enforcement (`UnisonBftCert.nonvacuity_valid_unison_inhabitant`).

## 4. Modeling Boundaries & Explicit Assumptions

- **Exact-Integer & Exact-Rational Algebraic Formulation:** All Lean proofs operate over exact `Int`, `Nat`, `Fin n → Bool`, and `ConstellationCore.RatQ` without IEEE-754 floating-point axioms (`0` Mathlib). Pillar P1 abstracts heterogeneous GPU GEMM/attention reductions as arbitrary binary trees (`RedTree`) over exact integers, proving that bit-level vendor non-associativity disappears once all providers execute the canonical exact-integer arithmetic specification (`arXiv:2612.08359`).
- **Cryptographic Signature & Network Abstraction:** Following standard BFT protocol verification, unforgeable provider signatures and reliable authenticated channels are modeled via `Fin n → Bool` signer bitsets with at most `f` Byzantine providers (`countFin byz ≤ f`) and honest non-equivocation axioms passed explicitly as theorem hypotheses in `EquivocationSlashingSpec`; checkpoint payload binding is concretely instantiated via Pure-`Init` NIST FIPS 180-4 SHA-256 (`ConstellationCore.CryptoPrim.sha256Bytes` over `WireJson.writeBE32` records) and parity-checked bit-for-bit against Python `hashlib.sha256`.
- **Host Parity Boundary:** The Python reference verifier (`python/unison_bft.py`) uses strictly stdlib exact integer, `fractions.Fraction`, `struct`, and `hashlib.sha256` arithmetic and is cross-checked bit-for-bit against Lean-emitted `artifacts/golden_vectors.json` across `128/128` balanced vectors (`811` scalar comparisons + `32` live SHA-256 hex digests, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
- **Read-Only Channel-1 Scope:** `scripts/channel1_connectome_unison_audit.py` reads local `SphereLUT`, `mirage-bench`, and `constellation_freeze_ledger.json` telemetry strictly read-only (`0` writes, `0 B` GPU, zero repo-name or host-path leakage) and falls back deterministically offline on clean CI runners.
