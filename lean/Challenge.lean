/-
  Challenge — Palomar Mirror of Headline P1–P6 Theorems, Stephen Cross-View Prophecy & Capstone
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every headline theorem is restated as an anonymous `example` and pinned with
  `#guard_msgs (whitespace := lax) in #print axioms` confirming axioms strictly <= {propext}.
-/
import UnisonBftCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CryptoPrim
open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden
open UnisonBftCert
open UnisonBftCert.Core
open UnisonBftCert.Spec
open UnisonBftCert.Proofs

/-! ### P1: Canonical Exact-Integer GEMM & Quantization Determinism (`UB01`, `UB02`, `W2`) -/

example (t : RedTree) : t.eval = sumInt t.flatten :=
  ub01_redTree_eval_eq_sumInt t

example (tA tB : RedTree) (hflat : tA.flatten = tB.flatten) :
    CanonicalDotDeterminismSpec tA.eval tB.eval :=
  ub01_heterogeneous_tree_invariance tA tB hflat

example (w1 w2 w3 x1 x2 x3 : Int) :
    CanonicalDotDeterminismSpec
      (dot3VendorA w1 w2 w3 x1 x2 x3)
      (dot3VendorB w1 w2 w3 x1 x2 x3) :=
  ub01_dot_three_term_reassoc_comm w1 w2 w3 x1 x2 x3

example (ws xs : List Int) :
    sumInt (prodTermsList ws xs) = dotIntList ws xs :=
  ub01_prodTerms_sum_eq_dotIntList ws xs

example (ws xs : List Int) (hlen : ws.length = xs.length) :
    CanonicalDotDeterminismSpec (dotIntList ws xs) (dotIntList ws.reverse xs.reverse) :=
  ub01_dotIntList_reverse_invariance ws xs hlen

example {m k n : Nat} (c : Int)
    (u v w : Fin k → Int) (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    dotInt u v = dotInt v u ∧
    dotInt (vecAdd u v) w = dotInt u w + dotInt v w ∧
    dotInt (vecScale c u) v = c * dotInt u v ∧
    (∀ i j, matMul (fun r t => c * A r t) B i j = c * matMul A B i j) :=
  ub01_dotInt_fin_comm_and_linearity c u v w A B

example (acc1 acc2 scaleQ : Int) :
    CanonicalQuantScaleSpec acc1 acc2 scaleQ :=
  ub02_fixed_point_quant_scale_invariance acc1 acc2 scaleQ

example (tA tB : RedTree) (scaleQ : Int) (hq : (0 : Int) < scaleQ) (hflat : tA.flatten = tB.flatten) :
    quantFloor tA.eval scaleQ = quantFloor tB.eval scaleQ ∧
    quantEdiv tA.eval scaleQ = quantEdiv tB.eval scaleQ ∧
    quantFloor tA.eval scaleQ = quantEdiv tA.eval scaleQ ∧
    RatQ.eqv (RatQ.ofIntDen tA.eval scaleQ hq) (RatQ.ofIntDen tB.eval scaleQ hq) :=
  ub02_quant_layer_tree_determinism tA tB scaleQ hq hflat

example (ws xs : List Int) (scaleQ : Int) (hlen : ws.length = xs.length) :
    canonicalIntLayer ws xs scaleQ = reversedIntLayer ws xs scaleQ :=
  ub02_canonical_vs_reversed_layer_eq ws xs scaleQ hlen

example :
    CanonicalDotDeterminismSpec w2AccA w2AccB ∧
    w2AccA = 1000 ∧ w2AccB = 1000 ∧
    w2FpA = 1000 ∧ w2FpB = 1001 ∧ w2FpA ≠ w2FpB :=
  p1_w2_exact_int_vs_fp_drift

/-! ### P2: Verified-Generation `f + 1` Honesty, Anti-Steering & Liveness (`UB03`–`UB05`, `W1`) -/

example {n : Nat} (f : Nat) (byz cert : Fin n → Bool) :
    VerifiedGenHonestySpec f byz cert :=
  ub03_verified_gen_f_plus_1_honesty f byz cert

example (n f B certSz byzInCert : Nat)
    (hn : 3 * f + 1 ≤ n) (hB : B ≤ f) (hcert : f + 1 ≤ certSz) (hbc : byzInCert ≤ B) :
    1 ≤ certSz - byzInCert :=
  ub03_card_honest_ge_one n f B certSz byzInCert hn hB hcert hbc

example {n : Nat} (f : Nat) (byz cert : Fin n → Bool) (proposedTok canonicalTok : Nat) :
    VerifiedGenAntiSteeringSpec f byz cert proposedTok canonicalTok :=
  ub04_verified_gen_anti_steering f byz cert proposedTok canonicalTok

example {n : Nat} (f : Nat) (byz : Fin n → Bool) :
    VerifiedGenLivenessSpec f byz :=
  ub05_liveness_under_f_byzantine f byz

example {n : Nat} (f : Nat) (byz cert : Fin n → Bool)
    (hn : 3 * f + 1 ≤ n) (hbyz : countFin byz ≤ f) (hacc : verifiedGenCertAccept f cert = true) :
    1 ≤ honestSignersInCert byz cert ∧ ∃ v : Fin n, cert v = true ∧ byz v = false :=
  p2_verifiedGenCertAccept_sound f byz cert hn hbyz hacc

example :
    bftClusterValid w1Cluster = true ∧
    countFin w1Byz = 2 ∧ countFin w1SubCert = 2 ∧
    honestSignersInCert w1Byz w1SubCert = 0 ∧
    verifiedGenCertAccept w1Cluster.f w1SubCert = false ∧
    w1ProposedSteered ≠ w1CanonicalTok ∧
    verifiedGenCertAccept w1Cluster.f w1ValidCert = true ∧
    honestSignersInCert w1Byz w1ValidCert = 1 :=
  p2_w1_subthreshold_steering_separation

/-! ### P3: `2f + 1` Checkpoint Quorum Intersection & Equivocation Slashing (`UB06`, `UB07`, `W3`) -/

example {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool) :
    CheckpointQuorumIntersectionSpec f byz q1 q2 :=
  ub06_checkpoint_quorum_intersection f byz q1 q2

example {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool) (tok1 tok2 : Nat) :
    EquivocationSlashingSpec f byz q1 q2 tok1 tok2 :=
  ub07_equivocation_safety_no_conflict f byz q1 q2 tok1 tok2

example {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool) (tok1 tok2 : Nat)
    (hn : n = 3 * f + 1) (hq1 : 2 * f + 1 ≤ countFin q1) (hq2 : 2 * f + 1 ≤ countFin q2)
    (hne : tok1 ≠ tok2)
    (hhon : ∀ v : Fin n, byz v = false → q1 v = true → q2 v = true → tok1 = tok2) :
    f + 1 ≤ quorumIntersectionCount q1 q2 ∧
    (∀ v : Fin n, q1 v = true → q2 v = true →
      byz v = true ∧ isSlashableEquivocator q1 q2 tok1 tok2 v = true) ∧
    f + 1 ≤ countFin byz :=
  ub07_equivocation_slashing_accountability f byz q1 q2 tok1 tok2 hn hq1 hq2 hne hhon

example {n f : Nat} (vr : VoteRecord n) (tok1 tok2 : Nat)
    (hn : n = 3 * f + 1) (h1 : 2 * f + 1 ≤ quorumVotes vr tok1)
    (h2 : 2 * f + 1 ≤ quorumVotes vr tok2) :
    tok1 = tok2 :=
  p3_consensus_election_safety_bridge vr tok1 tok2 hn h1 h2

example {s0 s : CheckpointChainState} (hr : ReachableFrom checkpointTransSys s0 s) :
    s0.commitStep ≤ s.commitStep ∧ ¬ (s.commitStep < s0.commitStep) ∧ s0.epoch ≤ s.epoch :=
  p3_checkpoint_commit_mono_no_rollback hr

example (epoch stepIdx tokId : Nat) :
    digestEq (checkpointDigest epoch stepIdx tokId) (checkpointDigest epoch stepIdx tokId) = true ∧
    (padSha256 (checkpointWireBytes epoch stepIdx tokId)).length % 64 = 0 :=
  p3_checkpoint_digest_deterministic epoch stepIdx tokId

example :
    checkpointQuorumAccept 1 w3Quorum1 = true ∧
    checkpointQuorumAccept 1 w3Quorum2 = true ∧
    quorumIntersectionCount w3Quorum1 w3Quorum2 = 2 ∧
    isSlashableEquivocator w3Quorum1 w3Quorum2 7 99 ⟨0, by decide⟩ = true ∧
    isSlashableEquivocator w3Quorum1 w3Quorum2 7 99 ⟨1, by decide⟩ = true :=
  p3_w3_quorum_intersection_slash_witness

/-! ### P4: Canonical Lowest-ID Argmax & `K`-Token Speculative Batch Soundness (`UB08`, `UB09`) -/

example (l0 l1 l2 : Int) :
    pickLR3 l0 l1 l2 = pickRL3 l0 l1 l2 ∧
    l0 ≤ valPick3 l0 l1 l2 (pickLR3 l0 l1 l2) ∧
    l1 ≤ valPick3 l0 l1 l2 (pickLR3 l0 l1 l2) ∧
    l2 ≤ valPick3 l0 l1 l2 (pickLR3 l0 l1 l2) ∧
    (pickLR3 l0 l1 l2 = 1 → l0 < l1) ∧
    (pickLR3 l0 l1 l2 = 2 → l0 < l2 ∧ l1 < l2) :=
  ub08_argmax3_lr_eq_rl l0 l1 l2

example (logits : List Int) (i1 i2 : Nat) (v1 v2 : Int)
    (h1 : CanonicalArgmaxSpec logits i1 v1) (h2 : CanonicalArgmaxSpec logits i2 v2) :
    i1 = i2 ∧ v1 = v2 :=
  ub08_argmax_unique_of_canonical_spec logits i1 i2 v1 v2 h1 h2

example (x : Int) (xs : List Int) :
    CanonicalArgmaxSpec (x :: xs) (argmaxLR x xs).1 (argmaxLR x xs).2 :=
  ub08_argmaxLR_satisfies_canonical_spec x xs

example (x : Int) (xs : List Int) :
    CanonicalArgmaxSpec (x :: xs) (argmaxRL x xs).1 (argmaxRL x xs).2 :=
  ub08_argmaxRL_satisfies_canonical_spec x xs

example (x : Int) (xs : List Int) :
    argmaxLR x xs = argmaxRL x xs :=
  ub08_argmaxLR_eq_argmaxRL x xs

example (proposed canonical : List Int) :
    verifySpecBatch proposed canonical = true ↔ proposed = canonical :=
  ub09_verifySpecBatch_iff_eq proposed canonical

example (proposed canonical : List Int) :
    SpeculativeBatchSoundnessSpec
      proposed.length specBatchCertRounds (seqTokenRounds proposed.length)
      proposed canonical (verifySpecBatch proposed canonical) :=
  ub09_spec_batch_soundness proposed canonical

example (proposed canonical : List Int)
    (k : Nat) (hp : k < proposed.length) (hc : k < canonical.length)
    (hne : proposed[k] ≠ canonical[k]) :
    verifySpecBatch proposed canonical = false :=
  ub09_spec_batch_single_poison_rejects proposed canonical k hp hc hne

/-! ### P5: Channel-1 SphereLUT / `mirage-bench` Zero-Float-Drift Bridge (`UB10`) & Hygiene -/

example (sBest sRunner : Int) (scaleQ : Nat) (hq : 0 < scaleQ) :
    Channel1ZeroFloatDriftSpec sBest sRunner (exactMarginRatQ sBest sRunner scaleQ hq) :=
  ub10_channel1_zero_float_drift sBest sRunner scaleQ hq

example (sBest sRunner : Int) (hmargin : (1 : Int) ≤ sBest - sRunner) :
    sRunner < sBest ∧ integerArgmaxFlip sBest sRunner = false :=
  ub10_no_integer_flip_of_margin sBest sRunner hmargin

example (wDense wPacked act : List Int) (scaleQ : Int)
    (hmatch : sphereLutPackedExactMatch wDense wPacked = true) :
    wDense = wPacked ∧
    dotIntList wDense act = dotIntList wPacked act ∧
    canonicalIntLayer wDense act scaleQ = canonicalIntLayer wPacked act scaleQ :=
  p5_spherelut_packed_exact_zero_drift wDense wPacked act scaleQ hmatch

example {n : Nat} (f : Nat) (byz cert : Fin n → Bool)
    (wDense wPacked act : List Int) (sBest sRunner : Int) (scaleQ : Nat) (hq : 0 < scaleQ)
    (hbyz : countFin byz ≤ f)
    (hgate : channel1AuditGate f cert wDense wPacked sBest sRunner = true) :
    1 ≤ honestSignersInCert byz cert ∧
    (∃ v : Fin n, cert v = true ∧ byz v = false) ∧
    dotIntList wDense act = dotIntList wPacked act ∧
    sRunner < sBest ∧
    RatQ.lt RatQ.zero (exactMarginRatQ sBest sRunner scaleQ hq) ∧
    integerArgmaxFlip sBest sRunner = false :=
  p5_channel1_audit_gate_sound f byz cert wDense wPacked act sBest sRunner scaleQ hq hbyz hgate

example :
    (1 : Int) ≤ ch1WitnessBest - ch1WitnessRunner ∧
    ch1WitnessRunner < ch1WitnessBest ∧
    RatQ.eqv
      (exactMarginRatQ ch1WitnessBest ch1WitnessRunner ch1WitnessScaleQ (by decide))
      (RatQ.mkQ 1 4) ∧
    RatQ.lt RatQ.zero
      (exactMarginRatQ ch1WitnessBest ch1WitnessRunner ch1WitnessScaleQ (by decide)) ∧
    integerArgmaxFlip ch1WitnessBest ch1WitnessRunner = false :=
  p5_channel1_witness_zero_drift

example (cs : List Char) :
    noRawCrLfChars (jsonEscapeChars cs) = true :=
  unisonbftcert_wire_json_lf_hygiene cs

example (rows : List (List Char × List Char × Bool × List Char))
    (h : ∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) :
    noRawCrLfChars (buildGoldenRowsChars rows) = true :=
  unisonbftcert_golden_rows_lf_hygiene rows h

example
    (tA tB : RedTree) (scaleQ : Int) (hflat : tA.flatten = tB.flatten)
    {n : Nat} (f : Nat) (byz cert q1 q2 : Fin n → Bool)
    (proposedTok canonicalTok tok1 tok2 : Nat)
    (x : Int) (xs proposedBatch canonicalBatch : List Int)
    (sBest sRunner : Int) (chScale : Nat) (hch : 0 < chScale) :
    CanonicalDotDeterminismSpec tA.eval tB.eval ∧
    CanonicalQuantScaleSpec tA.eval tB.eval scaleQ ∧
    VerifiedGenHonestySpec f byz cert ∧
    VerifiedGenAntiSteeringSpec f byz cert proposedTok canonicalTok ∧
    VerifiedGenLivenessSpec f byz ∧
    CheckpointQuorumIntersectionSpec f byz q1 q2 ∧
    EquivocationSlashingSpec f byz q1 q2 tok1 tok2 ∧
    (argmaxLR x xs = argmaxRL x xs) ∧
    SpeculativeBatchSoundnessSpec
      proposedBatch.length specBatchCertRounds (seqTokenRounds proposedBatch.length)
      proposedBatch canonicalBatch (verifySpecBatch proposedBatch canonicalBatch) ∧
    Channel1ZeroFloatDriftSpec sBest sRunner (exactMarginRatQ sBest sRunner chScale hch) :=
  unisonbftcert_frontier_complete_pack tA tB scaleQ hflat f byz cert q1 q2
    proposedTok canonicalTok tok1 tok2 x xs proposedBatch canonicalBatch sBest sRunner chScale hch

example :
    CanonicalDotDeterminismSpec w2AccA w2AccB ∧
    ((0 : Int) < 8 ∧ CanonicalQuantScaleSpec w2AccA w2AccB 8) ∧
    (3 * 1 + 1 ≤ 4 ∧ countFin w3Byz ≤ 1 ∧ 1 + 1 ≤ countFin w3Quorum1) ∧
    VerifiedGenHonestySpec 1 w3Byz w3Quorum1 ∧
    VerifiedGenAntiSteeringSpec 1 w3Byz w3Quorum1 7 7 ∧
    VerifiedGenLivenessSpec 1 w3Byz ∧
    (4 = 3 * 1 + 1 ∧ 2 * 1 + 1 ≤ countFin w3Quorum1 ∧ 2 * 1 + 1 ≤ countFin w3Quorum2) ∧
    CheckpointQuorumIntersectionSpec 1 w3Byz w3Quorum1 w3Quorum2 ∧
    EquivocationSlashingSpec 1 w3Byz w3Quorum1 w3Quorum2 7 7 ∧
    CanonicalArgmaxSpec [1000, 992, 512] (argmaxLR 1000 [992, 512]).1 (argmaxLR 1000 [992, 512]).2 ∧
    (argmaxLR 1000 [992, 512] = argmaxRL 1000 [992, 512]) ∧
    (2 ≤ [7, 8, 12].length ∧
      SpeculativeBatchSoundnessSpec [7, 8, 12].length specBatchCertRounds (seqTokenRounds [7, 8, 12].length)
        [7, 8, 12] [7, 8, 12] (verifySpecBatch [7, 8, 12] [7, 8, 12])) ∧
    ((1 : Int) ≤ ch1WitnessBest - ch1WitnessRunner ∧
      Channel1ZeroFloatDriftSpec ch1WitnessBest ch1WitnessRunner
        (exactMarginRatQ ch1WitnessBest ch1WitnessRunner ch1WitnessScaleQ (by decide))) :=
  nonvacuity_valid_unison_inhabitant

/-! ### P6: Stephen Sequencer-Aided Coordination & Cross-View Prophecy (`arXiv:2611.23811`) -/

example (n f q1 q2 : Nat) :
    (byzQuorumOk n f q1 = true → byzQuorumOk n f q2 = true →
      n + f < 2 * q1 ∧ n + f < q1 + q2 ∧ f + 1 ≤ q1 + q2 - n) ∧
    (crashQuorumOk n f q1 = true → crashQuorumOk n f q2 = true →
      n < 2 * q1 ∧ n < q1 + q2 ∧ 1 ≤ q1 + q2 - n) :=
  stephen_honest_quorum_overlap n f q1 q2

example {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool)
    (hn : n = 3 * f + 1) (hbyz : countFin byz ≤ f)
    (hq1 : 2 * f + 1 ≤ countFin q1) (hq2 : 2 * f + 1 ≤ countFin q2) :
    ∃ v : Fin n, q1 v = true ∧ q2 v = true ∧ byz v = false :=
  stephen_byz_quorum_honest_witness f byz q1 q2 hn hbyz hq1 hq2

example {n : Nat} (f : Nat) (q1 q2 : Fin n → Bool)
    (hn : n = 2 * f + 1)
    (hq1 : f + 1 ≤ countFin q1) (hq2 : f + 1 ≤ countFin q2) :
    ∃ v : Fin n, q1 v = true ∧ q2 v = true :=
  stephen_crash_quorum_overlap_witness f q1 q2 hn hq1 hq2

example (st : StephenState) (act : StephenAction) :
    st.currentView ≤ (stephenTransition st act).nextState.currentView :=
  stephen_view_monotone st act

example (st : StephenState) (act : StephenAction)
    (hrej : (stephenTransition st act).accepted = false) :
    (stephenTransition st act).nextState = st :=
  stephen_rejected_preserves_state st act hrej

example (st : StephenState) (msg : SeqMsg) (qSize : Nat)
    (hstale : msg.view < st.currentView) :
    (stephenTransition st (.seqTentative msg)).accepted = false ∧
    (stephenTransition st (.seqTentative msg)).nextState = st ∧
    (stephenTransition st (.quorumCommit msg qSize)).accepted = false ∧
    (stephenTransition st (.quorumCommit msg qSize)).nextState = st :=
  stephen_stale_view_sequencer_msg_rejected st msg qSize hstale

example (st : StephenState) (act : StephenAction)
    (s : SlotId) (v0 : ViewId) (hnull : logGet st.log s = .Nullified v0) :
    logGet (stephenTransition st act).nextState.log s = .Nullified v0 :=
  stephen_nullified_slot_irreversible st act s v0 hnull

example {s0 s1 : StephenState}
    (hr : StephenReachable s0 s1) (slot : SlotId) (v0 : ViewId)
    (hnull : logGet s0.log slot = .Nullified v0) :
    logGet s1.log slot = .Nullified v0 ∧
    ∀ (v : ViewId) (p : PayloadId), logGet s1.log slot ≠ .Committed v p :=
  stephen_nullified_slot_irreversible_reachable hr slot v0 hnull

example (st : StephenState) (act : StephenAction)
    (s : SlotId) (v0 : ViewId) (p0 : PayloadId)
    (hcomm : logGet st.log s = .Committed v0 p0) :
    ∃ v1 : ViewId, logGet (stephenTransition st act).nextState.log s = .Committed v1 p0 :=
  stephen_committed_slot_immutable st act s v0 p0 hcomm

example {s0 s1 : StephenState} (hr : StephenReachable s0 s1) :
    s0.currentView ≤ s1.currentView ∧
    (∀ (slot : SlotId) (v0 : ViewId) (p : PayloadId),
      logGet s0.log slot = .Committed v0 p → ∃ v1 : ViewId, logGet s1.log slot = .Committed v1 p) ∧
    committedPrefixLen s0.log ≤ committedPrefixLen s1.log :=
  stephen_linearizable_prefix_monotone hr

example {s0 s1 : StephenState} (hinv : StephenProphecyInv s0) (hr : StephenReachable s0 s1) :
    StephenProphecyInv s1 :=
  stephen_prophecy_consistency_preserved hinv hr

example {s0 s1 s2 : StephenState}
    (hinv0 : StephenProphecyInv s0)
    (hr01 : StephenReachable s0 s1) (hr12 : StephenReachable s1 s2)
    (slot : SlotId) (v1 v2 : ViewId) (p1 p2 : PayloadId)
    (hc1 : logGet s1.log slot = .Committed v1 p1)
    (hc2 : logGet s2.log slot = .Committed v2 p2) :
    p1 = p2 ∧ s1.currentView ≤ s2.currentView ∧
    (∀ (logA logB : ReplicaLog) (pm : ProphecyMap), CrossViewProphecyOracleSpec logA logB pm) :=
  stephen_cross_view_prophecy_agreement hinv0 hr01 hr12 slot v1 v2 p1 p2 hc1 hc2

example {s0 s1 : StephenState}
    (hinv0 : StephenProphecyInv s0) (hr : StephenReachable s0 s1)
    (slot : SlotId) (p : PayloadId)
    (hpm : prophecyPeek s0.prophecy slot = .WillCommit p) :
    ∀ v : ViewId, logGet s1.log slot ≠ .Nullified v :=
  stephen_prophecy_rules_out_nullify_after_commit hinv0 hr slot p hpm

example (st : StephenState) (msg : SeqMsg)
    (nextView : ViewId) (slot : SlotId) (payload qSize : Nat)
    (hbad : stephenQuorumOk st.mode st.n st.f qSize = false) :
    (stephenTransition st (.quorumCommit msg qSize)).accepted = false ∧
    (stephenTransition st (.viewChangeNullify nextView slot qSize)).accepted = false ∧
    (stephenTransition st (.viewChangeRecoverCommit nextView slot payload qSize)).accepted = false :=
  stephen_under_quorum_rejected st msg nextView slot payload qSize hbad

example (st : StephenState) (msg : SeqMsg)
    (nextView : ViewId) (slot : SlotId) (qSize : Nat) :
    (prophecyAllowsCommit st.prophecy msg.slot msg.payload = false →
      (stephenTransition st (.quorumCommit msg qSize)).accepted = false) ∧
    (prophecyAllowsNullify st.prophecy slot = false →
      (stephenTransition st (.viewChangeNullify nextView slot qSize)).accepted = false) :=
  stephen_prophecy_violation_rejected st msg nextView slot qSize

example :
    stephenNonVacStep1.accepted = true ∧
    stephenNonVacStep2.accepted = true ∧
    stephenNonVacStep3.accepted = true ∧
    stephenNonVacStep4.accepted = true ∧
    stephenNonVacCrashStep.accepted = true ∧
    logGet stephenNonVacStep4.nextState.log 0 = .Committed 1 42 ∧
    logGet stephenNonVacStep4.nextState.log 1 = .Nullified 2 ∧
    logGet stephenNonVacStep4.nextState.log 2 = .Committed 3 77 ∧
    stephenNonVacStep4.nextState.currentView = 3 ∧
    committedPrefixLen stephenNonVacStep4.nextState.log = 1 ∧
    prophecyConsistentBool stephenNonVacStep4.nextState.log stephenNonVacStep4.nextState.prophecy = true ∧
    prophecyConsistentBool stephenNonVacCrashStep.nextState.log stephenNonVacCrashStep.nextState.prophecy = true :=
  stephen_nonvacuity_inhabitant

example :
    stephenM01BuggyQuorumOk 4 1 2 = true ∧
    byzQuorumOk 4 1 2 = false ∧
    ¬ (4 + 1 < 2 * 2) ∧
    (stephenTransition stephenM01State stephenM01Action).accepted = false ∧
    (stephenTransition stephenM01State stephenM01Action).reasonCode = stephenReasonUnderQuorum :=
  stephen_mutant_m01_under_quorum_disproof

example :
    logGet stephenM02State.log 1 = .Nullified 1 ∧
    logGet stephenM02BuggyLog 1 = .Committed 2 99 ∧
    prophecyConsistentBool stephenM02BuggyLog stephenM02State.prophecy = false ∧
    (stephenTransition stephenM02State stephenM02Action).accepted = false ∧
    (stephenTransition stephenM02State stephenM02Action).reasonCode = stephenReasonNullifiedIrreversible :=
  stephen_mutant_m02_overwrite_nullified_disproof

example :
    stephenM03BuggyViewOk 0 2 = true ∧
    (0 < stephenM03State.currentView) ∧
    (stephenTransition stephenM03State stephenM03Action).accepted = false ∧
    (stephenTransition stephenM03State stephenM03Action).reasonCode = stephenReasonStaleView ∧
    (stephenTransition stephenM03State stephenM03Action).nextState = stephenM03State :=
  stephen_mutant_m03_stale_view_disproof

example :
    prophecyPeek stephenM04State.prophecy 0 = .WillCommit 77 ∧
    prophecyAllowsNullify stephenM04State.prophecy 0 = false ∧
    logGet stephenM04BuggyLog 0 = .Nullified 2 ∧
    prophecyConsistentBool stephenM04BuggyLog stephenM04State.prophecy = false ∧
    (stephenTransition stephenM04State stephenM04Action).accepted = false ∧
    (stephenTransition stephenM04State stephenM04Action).reasonCode = stephenReasonProphecyViolation :=
  stephen_mutant_m04_skip_prophecy_disproof

/-! ### Palomar `#print axioms` Pins (60 Headline Theorems, Strictly `<= {propext}`) -/

/-- info: 'UnisonBftCert.Proofs.ub01_redTree_eval_eq_sumInt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_redTree_eval_eq_sumInt

/-- info: 'UnisonBftCert.Proofs.ub01_heterogeneous_tree_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_heterogeneous_tree_invariance

/-- info: 'UnisonBftCert.Proofs.ub01_dot_three_term_reassoc_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_dot_three_term_reassoc_comm

/-- info: 'UnisonBftCert.Proofs.ub01_prodTerms_sum_eq_dotIntList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_prodTerms_sum_eq_dotIntList

/-- info: 'UnisonBftCert.Proofs.ub01_dotIntList_reverse_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_dotIntList_reverse_invariance

/-- info: 'UnisonBftCert.Proofs.ub01_dotInt_fin_comm_and_linearity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub01_dotInt_fin_comm_and_linearity

/-- info: 'UnisonBftCert.Proofs.ub02_fixed_point_quant_scale_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub02_fixed_point_quant_scale_invariance

/-- info: 'UnisonBftCert.Proofs.ub02_quant_layer_tree_determinism' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub02_quant_layer_tree_determinism

/-- info: 'UnisonBftCert.Proofs.ub02_canonical_vs_reversed_layer_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub02_canonical_vs_reversed_layer_eq

/-- info: 'UnisonBftCert.Proofs.p1_w2_exact_int_vs_fp_drift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p1_w2_exact_int_vs_fp_drift

/-- info: 'UnisonBftCert.Proofs.ub03_verified_gen_f_plus_1_honesty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub03_verified_gen_f_plus_1_honesty

/-- info: 'UnisonBftCert.Proofs.ub03_card_honest_ge_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub03_card_honest_ge_one

/-- info: 'UnisonBftCert.Proofs.ub04_verified_gen_anti_steering' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub04_verified_gen_anti_steering

/-- info: 'UnisonBftCert.Proofs.ub05_liveness_under_f_byzantine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub05_liveness_under_f_byzantine

/-- info: 'UnisonBftCert.Proofs.p2_verifiedGenCertAccept_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p2_verifiedGenCertAccept_sound

/-- info: 'UnisonBftCert.Proofs.p2_w1_subthreshold_steering_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p2_w1_subthreshold_steering_separation

/-- info: 'UnisonBftCert.Proofs.ub06_checkpoint_quorum_intersection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub06_checkpoint_quorum_intersection

/-- info: 'UnisonBftCert.Proofs.ub07_equivocation_safety_no_conflict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub07_equivocation_safety_no_conflict

/-- info: 'UnisonBftCert.Proofs.ub07_equivocation_slashing_accountability' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub07_equivocation_slashing_accountability

/-- info: 'UnisonBftCert.Proofs.p3_consensus_election_safety_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p3_consensus_election_safety_bridge

/-- info: 'UnisonBftCert.Proofs.p3_checkpoint_commit_mono_no_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p3_checkpoint_commit_mono_no_rollback

/-- info: 'UnisonBftCert.Proofs.p3_checkpoint_digest_deterministic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p3_checkpoint_digest_deterministic

/-- info: 'UnisonBftCert.Proofs.p3_w3_quorum_intersection_slash_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p3_w3_quorum_intersection_slash_witness

/-- info: 'UnisonBftCert.Proofs.ub08_argmax3_lr_eq_rl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmax3_lr_eq_rl

/-- info: 'UnisonBftCert.Proofs.ub08_argmax_unique_of_canonical_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmax_unique_of_canonical_spec

/-- info: 'UnisonBftCert.Proofs.ub08_argmaxLR_satisfies_canonical_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmaxLR_satisfies_canonical_spec

/-- info: 'UnisonBftCert.Proofs.ub08_argmaxRL_satisfies_canonical_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmaxRL_satisfies_canonical_spec

/-- info: 'UnisonBftCert.Proofs.ub08_argmaxLR_eq_argmaxRL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub08_argmaxLR_eq_argmaxRL

/-- info: 'UnisonBftCert.Proofs.ub09_verifySpecBatch_iff_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub09_verifySpecBatch_iff_eq

/-- info: 'UnisonBftCert.Proofs.ub09_spec_batch_soundness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub09_spec_batch_soundness

/-- info: 'UnisonBftCert.Proofs.ub09_spec_batch_single_poison_rejects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub09_spec_batch_single_poison_rejects

/-- info: 'UnisonBftCert.Proofs.ub10_channel1_zero_float_drift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub10_channel1_zero_float_drift

/-- info: 'UnisonBftCert.Proofs.ub10_no_integer_flip_of_margin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.ub10_no_integer_flip_of_margin

/-- info: 'UnisonBftCert.Proofs.p5_spherelut_packed_exact_zero_drift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p5_spherelut_packed_exact_zero_drift

/-- info: 'UnisonBftCert.Proofs.p5_channel1_audit_gate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p5_channel1_audit_gate_sound

/-- info: 'UnisonBftCert.Proofs.p5_channel1_witness_zero_drift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.p5_channel1_witness_zero_drift

/-- info: 'UnisonBftCert.unisonbftcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.unisonbftcert_wire_json_lf_hygiene

/-- info: 'UnisonBftCert.unisonbftcert_golden_rows_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.unisonbftcert_golden_rows_lf_hygiene

/-- info: 'UnisonBftCert.unisonbftcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.unisonbftcert_frontier_complete_pack

/-- info: 'UnisonBftCert.nonvacuity_valid_unison_inhabitant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.nonvacuity_valid_unison_inhabitant

/-- info: 'UnisonBftCert.Proofs.stephen_honest_quorum_overlap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_honest_quorum_overlap

/-- info: 'UnisonBftCert.Proofs.stephen_byz_quorum_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_byz_quorum_honest_witness

/-- info: 'UnisonBftCert.Proofs.stephen_crash_quorum_overlap_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_crash_quorum_overlap_witness

/-- info: 'UnisonBftCert.Proofs.stephen_view_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_view_monotone

/-- info: 'UnisonBftCert.Proofs.stephen_rejected_preserves_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_rejected_preserves_state

/-- info: 'UnisonBftCert.Proofs.stephen_stale_view_sequencer_msg_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_stale_view_sequencer_msg_rejected

/-- info: 'UnisonBftCert.Proofs.stephen_nullified_slot_irreversible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_nullified_slot_irreversible

/-- info: 'UnisonBftCert.Proofs.stephen_nullified_slot_irreversible_reachable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_nullified_slot_irreversible_reachable

/-- info: 'UnisonBftCert.Proofs.stephen_committed_slot_immutable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_committed_slot_immutable

/-- info: 'UnisonBftCert.Proofs.stephen_linearizable_prefix_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_linearizable_prefix_monotone

/-- info: 'UnisonBftCert.Proofs.stephen_prophecy_consistency_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_prophecy_consistency_preserved

/-- info: 'UnisonBftCert.Proofs.stephen_cross_view_prophecy_agreement' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_cross_view_prophecy_agreement

/-- info: 'UnisonBftCert.Proofs.stephen_prophecy_rules_out_nullify_after_commit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_prophecy_rules_out_nullify_after_commit

/-- info: 'UnisonBftCert.Proofs.stephen_under_quorum_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_under_quorum_rejected

/-- info: 'UnisonBftCert.Proofs.stephen_prophecy_violation_rejected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_prophecy_violation_rejected

/-- info: 'UnisonBftCert.Proofs.stephen_nonvacuity_inhabitant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_nonvacuity_inhabitant

/-- info: 'UnisonBftCert.Proofs.stephen_mutant_m01_under_quorum_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_mutant_m01_under_quorum_disproof

/-- info: 'UnisonBftCert.Proofs.stephen_mutant_m02_overwrite_nullified_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_mutant_m02_overwrite_nullified_disproof

/-- info: 'UnisonBftCert.Proofs.stephen_mutant_m03_stale_view_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_mutant_m03_stale_view_disproof

/-- info: 'UnisonBftCert.Proofs.stephen_mutant_m04_skip_prophecy_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms UnisonBftCert.Proofs.stephen_mutant_m04_skip_prophecy_disproof
