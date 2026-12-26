<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="UnisonBftCert v1.0.0: Pure-Init Lean 4.37.0 Verification of Byzantine Fault-Tolerant Canonical-Integer LLM Inference (arXiv:2612.08359)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`etcd-codecert`](https://doi.org/10.5281/zenodo.25631977) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# UnisonBftCert: Pure-`Init` Lean `4.37.0` Verification of Byzantine Fault-Tolerant Canonical-Integer LLM Inference (`arXiv:2612.08359`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-128%2F128%20%28r%3D1.0%29-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-1.1369%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and zero-dependency exact-integer Python reference verifier for **Alberto Sonnino & Lefteris Kokoris-Kogias ([`arXiv:2612.08359`](https://arxiv.org/abs/2612.08359))**, *"Unison: Byzantine Fault Tolerant LLM Inference on Heterogeneous GPUs"*.

Consumes verbatim vendored **`ConstellationCore v2.0.0`** (`Consensus`, `LinAlg`, `RatQ`, `CryptoPrim`, `WireJson`, `Protocol`, `CertComb`; `49` canon refs across `7` pillars, `0` duplicates, `PIN_VERIFIED`), certifies all five pillars (`P1`–`P5`), and verifies **`128 / 128`** Lean-emitted balanced golden vectors bit-for-bit (`r = 1.0`, `0.0` drift, live SHA-256 parity).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Proof Tower (`lean/`)** | **59 / 59** Lake jobs (`17` positive modules: `16` project + `1` vendored `ConstellationCore v2.0.0`), **61** project public theorems (`20 []`, `41 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) + **438** canon = **499** total | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **40** anonymous `example`s, **40** `#guard_msgs` pins (`12 []`, `28 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Lean-to-Python Golden Parity** | **128 / 128** balanced exact vectors (`8` families × `16`, `811` scalar comparisons + live SHA-256 hex digests) emitted via `ConstellationCore.WireJson`, verified 1:1 against zero-dep `python/unison_bft.py` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) · [`python/unison_bft.py`](python/unison_bft.py) |
| **Red-Team Suite & Channel-1 Audit** | **4 / 4** adversarial red-team classes (`RT1`–`RT4`); read-only Channel-1 Connectome audit (`0` external writes, `0 B` GPU: `SphereLUT` `7/7` zero-drift projections `max_abs_diff = 0.0`, `mirage-bench` `40` tasks / `4/4` gates, `5/5` BFT quorum sweep) | [`tests/test_red_team.py`](tests/test_red_team.py) · [`artifacts/channel1_unison_audit.json`](artifacts/channel1_unison_audit.json) |
| **Anti-Goodhart Dual TCB (`24` Project Files)** | **Tier-1:** `49` LOC (**`1.1369%`** `<= 5.00%` of `4,310` project LOC) · **Tier-2:** `391` LOC · **Proofs:** `1,600` LOC · **Safe Host:** `2,270` LOC · **Vendor (`5,726` LOC):** excluded (`10,036` full-repo, `0.4882%`, `0`-LOC delta vs. `rc`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Governance Suite** | **9 / 9** lowercase `lean/neg/neg_01..09.lean` genuine kernel refutations (`rc = 1`, zero literal `sorry`); **17 / 17** hard-negative `trust_audit` self-tests; `0` `ESC-01..10` findings; **14 / 14** pytest; `0` `ruff` / `ty` issues; `reuse-audit` `PIN_VERIFIED` (`49` refs, `0` duplicates) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/UnisonBftCert/`)

| Pillar | Lean Module | Certified Theorems & Separation Witnesses (`arXiv:2612.08359`) | Theorems (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/UnisonBftCert/Spec/SecuritySpec.lean) | Tier-1 normative declarative specification (`49` LOC, `1.1369%`, `0` orphaned): `CanonicalDotDeterminismSpec`, `CanonicalQuantScaleSpec`, `VerifiedGenHonestySpec`, `VerifiedGenAntiSteeringSpec`, `VerifiedGenLivenessSpec`, `CheckpointQuorumIntersectionSpec`, `EquivocationSlashingSpec`, `CanonicalArgmaxSpec`, `SpeculativeBatchSoundnessSpec`, `Channel1ZeroFloatDriftSpec` | Spec (`0`) |
| **Core** | [`Core.lean`](lean/UnisonBftCert/Core.lean) | Constructive `countFin` complement/split/intersection algebra, `sumInt`/`dotIntList` reversal invariance, constructive `Int`/`RatQ` order bridges, and `CryptoPrim.digestEq` reflexivity | `21` (`8` / `13`) |
| **P1** | [`Proofs/CanonicalIntLayer.lean`](lean/UnisonBftCert/Proofs/CanonicalIntLayer.lean) | **UB01–UB02 & W2:** arbitrary binary reduction-tree invariance (`RedTree.eval = sumInt`), 3-term vendor reassociation, forward/reversed `dotIntList` invariance, `LinAlg` GEMM linearity, floor/Euclidean (`fdiv = ediv`) fixed-point quantization scaling, and **W2** (`1000 == 1000` vs. FP drift `1000 != 1001`) | `10` (`2` / `8`) |
| **P2** | [`Proofs/VerifiedGenQuorum.lean`](lean/UnisonBftCert/Proofs/VerifiedGenQuorum.lean) | **UB03–UB05 & W1:** verified-generation $`f + 1`$ honesty (`>= 1` honest provider), anti-steering safety (`proposedTok = canonicalTok`), crash/omission liveness ($`H \ge 2f + 1 \ge f + 1`$), and **W1** (`n = 7, f = 2, |C| = f` steering `99 != 7` rejected by $`f + 1`$) | `6` (`1` / `5`) |
| **P3** | [`Proofs/CheckpointEquivocation.lean`](lean/UnisonBftCert/Proofs/CheckpointEquivocation.lean) | **UB06–UB07 & W3:** $`2f + 1`$ checkpoint quorum intersection ($`\lvert Q_1 \cap Q_2 \rvert \ge f + 1`$, `>= 1` honest), equivocation safety & Byzantine double-signer slashing accountability, `Consensus.election_safety` & `commit_mono_no_rollback` bridges, `CryptoPrim.sha256Bytes` digest determinism, and **W3** (`n = 4, f = 1, q1 = q2 = 3 => inter = 2`) | `7` (`2` / `5`) |
| **P4** | [`Proofs/ArgmaxAndBatchVerify.lean`](lean/UnisonBftCert/Proofs/ArgmaxAndBatchVerify.lean) | **UB08–UB09 & RT4:** exact 3-logit & arbitrary-length canonical lowest-ID integer argmax reduction invariance (`argmaxLR = argmaxRL`), uniqueness of `CanonicalArgmaxSpec`, $`K`$-token speculative-batch exactness in $`1 < K`$ rounds, and single-token poison rejection | `8` (`3` / `5`) |
| **P5** | [`Proofs/Channel1SphereLutBridge.lean`](lean/UnisonBftCert/Proofs/Channel1SphereLutBridge.lean) | **UB10:** Channel-1 Connectome `SphereLUT` / `mirage-bench` zero-float-drift soundness (`sBest - sRunner >= 1` eliminates integer argmax flip), packed-vs-dense exact integer parity, and joint quorum + margin audit gate soundness | `5` (`2` / `3`) |
| **Root** | [`UnisonBftCert.lean`](lean/UnisonBftCert.lean) | Zero-axiom `WireJson` LF-hygiene certificates, concrete non-vacuity inhabitant `nonvacuity_valid_unison_inhabitant`, and unified 5-pillar capstone `unisonbftcert_frontier_complete_pack` | `4` (`2` / `2`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (unisonbftcert-frontier/)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
uv run --no-project --with pytest pytest tests/ -v -p no:cacheprovider
uv run --no-project --with ruff ruff check --no-cache python/ scripts/ tests/
uv run --no-project --with ty ty check python/ scripts/
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, Python golden-vector parity checks, and `5/5` independent kernel replays were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2612.08359`, Mysten Labs, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
