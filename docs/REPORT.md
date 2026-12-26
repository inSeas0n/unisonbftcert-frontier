# UnisonBftCert Technical Report: Pure-`Init` Lean `4.37.0` Formalization of Byzantine Fault-Tolerant Canonical-Integer LLM Inference (`arXiv:2612.08359`)

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`)
**AI Assistance:** Developed with AI assistance from Gemini 4 Neon (XHigh); every Lean `4.37.0` proof, axiom pin, negative control, golden-vector parity test, and 5-kernel replay was independently machine-verified (`0 B` GPU).
**Non-Affiliation Disclaimer:** Independent personal research; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2612.08359`, Mysten Labs, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Problem Formulation & Motivation

Byzantine fault-tolerant (BFT) replication tolerates up to $`f`$ arbitrary faulty nodes out of $`n \ge 3f + 1`$ independent replicas (Lamport, Shostak, & Pease, 1982; Castro & Liskov, 2002) under the assumption that honest replicas execute a deterministic state transition and produce bit-identical outputs. Modern Large Language Model (LLM) inference violates this determinism assumption across heterogeneous GPU architectures: NVIDIA, AMD, and TPU matrix-multiply and attention reductions apply different floating-point accumulation orders and rounding modes, causing bit-level divergence across honest providers even on identical inputs.

Sonnino and Kokoris-Kogias (2026, `arXiv:2612.08359`) resolve cross-vendor hardware non-determinism in **Unison** by defining a canonical inference specification over **exact integer arithmetic** (`y = floor((sum_j w_j x_j) / Q)`) paired with a **verified-generation protocol**:

- An untrusted provider drafts speculative token batches (building on the draft-and-parallel-verify paradigm of Leviathan, Kalman, & Matias, 2023), while independent providers verify the exact-integer specification in parallel;
- Any output certified by $`|C| \ge f + 1`$ providers contains at least one honest provider, preventing Byzantine steering without per-token BFT consensus;
- Any two $`2f + 1`$ state-checkpoint quorums over $`n = 3f + 1`$ providers intersect in at least $`f + 1`$ nodes (including at least one honest node), making conflicting checkpoints cryptographically slashable.

**`UnisonBftCert`** delivers a Pure-`Init` Lean `4.37.0` (de Moura & Ullrich, 2021) formalization of these five structural pillars (`P1`–`P5`), consuming verbatim vendored `ConstellationCore v2.0.0` (`Consensus`, `LinAlg`, `RatQ`, `CryptoPrim`, `WireJson`, `Protocol`, `CertComb`; `49` canon refs across `7` pillars, `0` duplicate candidates, `PIN_VERIFIED`), paired with a zero-dependency exact-integer Python verifier, `128/128` golden-vector parity, `4/4` adversarial red-team classes (`RT1`–`RT4`), and a read-only Channel-1 Connectome `SphereLUT` and `mirage-bench` audit.

---

## 2. Five-Pillar Pure-`Init` Lean `4.37.0` Architecture & Axiom Audit

All `17` positive Pure-`Init` Lean `4.37.0` modules under `lean/` (`16` project-owned + `1` vendored `ConstellationCoreSingle.lean v2.0.0`, `59/59` Lake jobs, `-DwarningAsError=true -Dwarn.sorry=true`) compile with `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, and `0 Quot.sound`. Every project-owned public theorem (`61` total) is audited in `lean/VerifyAxioms.lean` (`20` zero-axiom `[]`, `41` `[propext]`), plus `438` vendored canon theorems (`499` public theorems total).

| Namespace | Module Scope | Zero-Axiom `[]` | `[propext]` | Total Public | Disallowed Axioms |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `UnisonBftCert` | `lean/UnisonBftCert.lean` (root capstone, non-vacuity inhabitant, `WireJson` hygiene) | `2` | `2` | `4` | `0` |
| `UnisonBftCert.Core` | `lean/UnisonBftCert/Core.lean` (`countFin`, `sumInt`/`dotIntList`, `Int`/`RatQ`, `digestEq`) | `8` | `13` | `21` | `0` |
| `UnisonBftCert.Proofs` | `lean/UnisonBftCert/Proofs/*.lean` (Pillars `P1`–`P5`, witnesses `W1`–`W3`) | `10` | `26` | `36` | `0` |
| **Project-Owned Total** | **`16` project-owned Lean modules (`lean/VerifyAxioms.lean`)** | **`20`** | **`41`** | **`61`** | **`0`** |
| `ConstellationCore` (Vendor) | `lean/Vendor/ConstellationCoreSingle.lean` (`v2.0.0`, excluded from Tier-1) | — | — | `438` | `0` |
| **Full Tower Total** | **`17` positive Pure-`Init` Lean modules** | — | — | **`499`** | **`0`** |

### 2.1 Pillar P1 — Canonical Exact-Integer GEMM & Quantization Determinism (`UB01`, `UB02`, `W2`)

- **Heterogeneous Reduction-Tree Invariance (`UB01`):** `UnisonBftCert.Proofs.ub01_redTree_eval_eq_sumInt` proves by structural induction on arbitrary binary reduction trees `RedTree` that `t.eval = sumInt t.flatten`; `UnisonBftCert.Proofs.ub01_heterogeneous_tree_invariance` immediately discharges `CanonicalDotDeterminismSpec` for any two vendor reduction topologies sharing the same product leaves.
- **Reassociation, Reversal & `LinAlg` GEMM Bridges:** `UnisonBftCert.Proofs.ub01_dot_three_term_reassoc_comm`, `UnisonBftCert.Proofs.ub01_prodTerms_sum_eq_dotIntList`, `UnisonBftCert.Proofs.ub01_dotIntList_reverse_invariance`, and `UnisonBftCert.Proofs.ub01_dotInt_fin_comm_and_linearity` certify 3-term vendor reassociation, forward-vs-reversed exact dot products, and `ConstellationCore.LinAlg` commutativity, additivity, scaling, and matrix row linearity.
- **Fixed-Point Quantization Determinism & Witness `W2` (`UB02`):** `UnisonBftCert.Proofs.ub02_fixed_point_quant_scale_invariance`, `UnisonBftCert.Proofs.ub02_quant_layer_tree_determinism`, and `UnisonBftCert.Proofs.ub02_canonical_vs_reversed_layer_eq` prove identical floor (`Int.fdiv`), Euclidean (`Int.ediv`), `fdiv = ediv` coincidence, and `ConstellationCore.RatQ.ofIntDen` outputs for every `scaleQ >= 1`. Zero-axiom `UnisonBftCert.Proofs.p1_w2_exact_int_vs_fp_drift` certifies witness `W2` (`1000 = 1000` across exact integer trees vs. FP drift `1000 != 1001`).

### 2.2 Pillar P2 — Verified-Generation `f + 1` Honesty, Anti-Steering & Liveness (`UB03`–`UB05`, `W1`)

- **`f + 1` Honesty Guarantee (`UB03`):** Built on `UnisonBftCert.Core.ubCountFin_honest_ge_of_excess` and `UnisonBftCert.Core.ubExists_honest_in_set`, `UnisonBftCert.Proofs.ub03_verified_gen_f_plus_1_honesty` proves over `Fin n -> Bool` provider bitsets that under `3f + 1 <= n` and `|byz| <= f`, every certificate of size `>= f + 1` contains at least `1` honest provider; `UnisonBftCert.Proofs.ub03_card_honest_ge_one` and `UnisonBftCert.Proofs.p2_verifiedGenCertAccept_sound` establish the cardinality and executable-checker forms.
- **Anti-Steering & Crash/Omission Liveness (`UB04`, `UB05`):** `UnisonBftCert.Proofs.ub04_verified_gen_anti_steering` proves Byzantine coalitions of size `<= f` cannot steer a certified token away from `canonicalTok`; `UnisonBftCert.Proofs.ub05_liveness_under_f_byzantine` proves at least `2f + 1` (hence at least `f + 1`) providers remain honest to certify tokens and checkpoints under `f` crash/omission faults.
- **Threshold-Boundary Witness `W1`:** Zero-axiom `UnisonBftCert.Proofs.p2_w1_subthreshold_steering_separation` certifies `n = 7, f = 2`, where an all-Byzantine `|C| = f = 2` certificate has `0` honest signers and attempts to steer token `99 != 7`, while Unison's `f + 1 = 3` gate rejects it and guarantees `>= 1` honest signer in `w1ValidCert`.

### 2.3 Pillar P3 — `2f + 1` Checkpoint Quorum Intersection & Equivocation Slashing (`UB06`, `UB07`, `W3`)

- **Quorum Intersection (`UB06`):** `UnisonBftCert.Proofs.ub06_checkpoint_quorum_intersection` proves via `UnisonBftCert.Core.ubCountFin_inter_lower` that any two `2f + 1` checkpoint quorums over `n = 3f + 1` intersect in at least `f + 1` providers, including at least `1` honest node.
- **Equivocation Safety & Accountable Slashing (`UB07`):** `UnisonBftCert.Proofs.ub07_equivocation_safety_no_conflict` proves conflicting `2f + 1` checkpoints cannot arise under `<= f` Byzantine faults and honest non-equivocation; `UnisonBftCert.Proofs.ub07_equivocation_slashing_accountability` proves that if conflicting `2f + 1` checkpoints (`tok1 != tok2`) ever occur, every node in `q1 ∩ q2` is provably Byzantine, triggers `isSlashableEquivocator`, and exposes at least `f + 1` slashable equivocators.
- **`ConstellationCore.{Consensus,CryptoPrim}` Bridges & Witness `W3`:** `UnisonBftCert.Proofs.p3_consensus_election_safety_bridge` and `UnisonBftCert.Proofs.p3_checkpoint_commit_mono_no_rollback` connect Unison checkpoints directly to `ConstellationCore.Consensus.election_safety` and `commit_mono_no_rollback`; `UnisonBftCert.Proofs.p3_checkpoint_digest_deterministic` binds canonical big-endian checkpoint records via `ConstellationCore.CryptoPrim.sha256Bytes` and `padSha256_len_mod_64`; and zero-axiom `UnisonBftCert.Proofs.p3_w3_quorum_intersection_slash_witness` certifies `W3` (`n = 4, f = 1, q1 = q2 = 3 => inter = 2`).

### 2.4 Pillar P4 — Canonical Lowest-ID Argmax & `K`-Token Speculative Batch Soundness (`UB08`, `UB09`)

- **Canonical Lowest-ID Argmax Invariance (`UB08`):** `UnisonBftCert.Proofs.ub08_argmax3_lr_eq_rl` certifies the 3-logit reduction-order equality and strict tie-break law. For arbitrary non-empty logit lists, `UnisonBftCert.Proofs.ub08_argmax_unique_of_canonical_spec`, `UnisonBftCert.Proofs.ub08_argmaxLR_satisfies_canonical_spec`, `UnisonBftCert.Proofs.ub08_argmaxRL_satisfies_canonical_spec`, and `UnisonBftCert.Proofs.ub08_argmaxLR_eq_argmaxRL` prove constructively (`0 Classical.choice`, `0 Quot.sound`) that left-to-right and right-to-left scans return identical `(index, logit)` pairs for every vocabulary size.
- **Decoupled `K`-Token Speculative Batch Soundness (`UB09`):** Built on `ConstellationCore.CertComb.checkAllZip`, zero-axiom `UnisonBftCert.Proofs.ub09_verifySpecBatch_iff_eq`, `UnisonBftCert.Proofs.ub09_spec_batch_soundness`, and `UnisonBftCert.Proofs.ub09_spec_batch_single_poison_rejects` certify `1 < K` certificate rounds for `K >= 2`, bit-exact canonical batch acceptance, and fail-closed rejection on single-token corruption at any index `k < K`.

### 2.5 Pillar P5 — Channel-1 `SphereLUT` / `mirage-bench` Zero-Float-Drift Bridge (`UB10`) & Capstone

- `UnisonBftCert.Proofs.ub10_channel1_zero_float_drift` and `UnisonBftCert.Proofs.ub10_no_integer_flip_of_margin` prove that any positive exact-integer logit margin `sBest - sRunner >= 1` guarantees strict winner ordering `sRunner < sBest`, positive exact `ConstellationCore.RatQ` margin, and `integerArgmaxFlip = false`.
- `UnisonBftCert.Proofs.p5_spherelut_packed_exact_zero_drift`, `UnisonBftCert.Proofs.p5_channel1_audit_gate_sound`, and zero-axiom `UnisonBftCert.Proofs.p5_channel1_witness_zero_drift` bind zero-drift packed-vs-dense `SphereLUT` integer weights directly to Unison's `f + 1` quorum gate.
- Root theorems `UnisonBftCert.unisonbftcert_wire_json_lf_hygiene`, `UnisonBftCert.unisonbftcert_golden_rows_lf_hygiene`, `UnisonBftCert.nonvacuity_valid_unison_inhabitant`, and `UnisonBftCert.unisonbftcert_frontier_complete_pack` certify LF-safe golden serialization, concrete 5-pillar non-vacuity, and the unified five-pillar capstone.

---

## 3. Exact-Integer Golden-Vector Parity, Red-Team Suite (`RT1`–`RT4`), & Channel-1 Audit

1. **128 / 128 Balanced Golden-Vector Parity (`artifacts/parity_receipt.json`):** `lean/EmitGoldenVectors.lean` emits `128` deterministic exact vectors (`8` balanced families × `16` vectors covering every pillar, boundary, witness, and fail-closed rejection branch, including live Pure-`Init` `ConstellationCore.CryptoPrim.sha256Bytes` digests) via `ConstellationCore.WireJson`. Independent recomputation in zero-dependency `python/unison_bft.py` (`python/verify_parity.py --strict`) achieves **`128 / 128` exact matches** (`811` scalar comparisons + `32` SHA-256 hex digests), `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, and fails closed on single-field value or `bool`/`int` type corruption.
2. **Four-Class Adversarial Red-Team Suite (`tests/test_red_team.py`, `4/4` PASS):**
   - **RT1 (Sub-Threshold `|C| = f` Token Steering):** Confirms `n = 7, f = 2, |C| = 2` all-Byzantine collusion has `0` honest signers and attempts to steer `99 != 7` (`W1`), while Unison's `f + 1 = 3` threshold deterministically blocks steering.
   - **RT2 (Cross-Vendor FP16 Reduction Divergence):** Confirms non-associative float accumulation and 1-tick rounding drift (`1000` vs. `1001`, `W2`) flip argmax on naive float replicas while Unison's exact-integer forward, reversed, and balanced-tree reductions plus `argmax_lr == argmax_rl` stay bit-identical.
   - **RT3 (Conflicting `2f + 1` Checkpoint Equivocation):** Confirms conflicting `2f + 1` checkpoints in `n = 4, f = 1` (`W3`) extract a verified `CheckpointSlashCertificate` identifying `2 >= f + 1` Byzantine double-signers `(0, 1)` with distinct 64-hex SHA-256 checkpoint digests.
   - **RT4 (Speculative Batch Poisoning):** Injects a single corrupted token at every index `k in [0, 7]` inside an 8-token batch plus length-mismatch payloads and confirms `verify_spec_batch` rejects every poisoned batch before commit.
3. **Read-Only Channel-1 Connectome Audit (`artifacts/channel1_unison_audit.json`):** Running strictly read-only (`0` external writes, `0 B` GPU), `scripts/channel1_connectome_unison_audit.py` audited local `SphereLUT` packed-vs-dense telemetry (`7 / 7` projection layers at `max_abs_diff = 0.0`, `max_rel_diff = 0.0`), `mirage-bench` (`overall_pass = true`, `40` tasks, `20` mirages with `mirage_lock4_fail_all = true`, `4 / 4` gates), aggregate `constellation_freeze_ledger.json` counts (`96` shipped Zenodo entries, zero repo-name leakage), and a 5-cluster Unison BFT quorum & margin sweep (`f = 1..5`, `n = 4..16`, `5 / 5` passing).

---

## 4. Verification Summary & Dual-TCB Governance

- **Palomar 5-Kernel Replay:** `40` headline theorems (`40` anonymous `example`s) in `lean/Challenge.lean` replay cleanly across `5/5` independent Lean 4 kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) at `KERNEL_PARANOID`.
- **Negative Controls & Escape Audit:** `9/9` lowercase files in `lean/neg/neg_01..09.lean` fail genuinely with `rc = 1` (`0` literal `sorry`); `rc purple audit-escapes --strict` reports `0` findings across `ESC-01..ESC-10`.
- **Anti-Goodhart Dual TCB:** Tier-1 `SecuritySpec.lean` occupies `49 / 4,310` project-owned code LOC (**`1.1369% <= 5.00%`**), excluding `5,726` LOC of vendored `ConstellationCore v2.0.0` (`10,036` full-repo LOC, `0.4882%`, `0`-LOC delta vs. `rc trust-audit boundary` at `beta_audit = 0.0000%`, `17/17` hard-negative self-tests).

---

## References

1. Alberto Sonnino and Lefteris Kokoris-Kogias (2026). *Unison: Byzantine Fault Tolerant LLM Inference on Heterogeneous GPUs*. arXiv preprint arXiv:2612.08359.
2. Leslie Lamport, Robert Shostak, and Marshall Pease (1982). *The Byzantine Generals Problem*. ACM Transactions on Programming Languages and Systems, vol. 4, no. 3, pp. 382–401. DOI: 10.1145/357172.357176.
3. Miguel Castro and Barbara Liskov (2002). *Practical Byzantine Fault Tolerance and Proactive Recovery*. ACM Transactions on Computer Systems, vol. 20, no. 4, pp. 398–461. DOI: 10.1145/571637.571640.
4. Yaniv Leviathan, Matan Kalman, and Yossi Matias (2023). *Fast Inference from Transformers via Speculative Decoding*. Proceedings of the 40th International Conference on Machine Learning (ICML 2023), Proceedings of Machine Learning Research, vol. 202, pp. 19274–19286. arXiv:2211.17192.
5. Leonardo de Moura and Sebastian Ullrich (2021). *The Lean 4 Theorem Prover and Programming Language*. In Automated Deduction – CADE 28, Lecture Notes in Computer Science, vol. 12699, pp. 625–635. Springer. DOI: 10.1007/978-3-030-79876-5_37.
