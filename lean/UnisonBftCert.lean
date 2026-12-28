/-
  UnisonBftCert — Root Umbrella Module, WireJson LF Hygiene & 5-Pillar Capstone
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Consumes verbatim vendored `ConstellationCoreSingle.lean v2.0.0` across Consensus, LinAlg,
  RatQ, CryptoPrim, WireJson, Protocol, and CertComb.
-/
import Vendor.ConstellationCoreSingle
import UnisonBftCert.Core
import UnisonBftCert.Spec.SecuritySpec
import UnisonBftCert.Spec.CanonicalIntLayer
import UnisonBftCert.Spec.VerifiedGenQuorum
import UnisonBftCert.Spec.CheckpointEquivocation
import UnisonBftCert.Spec.ArgmaxAndBatchVerify
import UnisonBftCert.Spec.Channel1SphereLutBridge
import UnisonBftCert.Spec.StephenProphecySpec
import UnisonBftCert.Proofs.CanonicalIntLayer
import UnisonBftCert.Proofs.VerifiedGenQuorum
import UnisonBftCert.Proofs.CheckpointEquivocation
import UnisonBftCert.Proofs.ArgmaxAndBatchVerify
import UnisonBftCert.Proofs.Channel1SphereLutBridge
import UnisonBftCert.Proofs.StephenProphecyProofs

namespace UnisonBftCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden
open UnisonBftCert.Spec
open UnisonBftCert.Proofs

/-- Zero-axiom LF-hygiene certificate for `ConstellationCore.WireJson.Golden.jsonEscapeChars`. -/
theorem unisonbftcert_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (jsonEscapeChars cs) = true :=
  jsonEscapeChars_noRawCrLf cs

/-- Zero-axiom LF-hygiene certificate for golden-vector array serialization. -/
theorem unisonbftcert_golden_rows_lf_hygiene
    (rows : List (List Char × List Char × Bool × List Char))
    (h : ∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) :
    noRawCrLfChars (buildGoldenRowsChars rows) = true :=
  buildGoldenRowsChars_noRawCrLf rows h

/-- Unified Five-Pillar Capstone (`P1–P5`): Conjoins
    (P1) heterogeneous tree & fixed-point quantization determinism (`UB01`–`UB02`),
    (P2) `f + 1` verified-generation honesty, anti-steering, and crash liveness (`UB03`–`UB05`),
    (P3) `2f + 1` checkpoint quorum intersection & equivocation slashing safety (`UB06`–`UB07`),
    (P4) canonical lowest-ID argmax reduction invariance & `K`-token batch soundness (`UB08`–`UB09`), and
    (P5) Channel-1 SphereLUT zero-float-drift margin soundness (`UB10`). -/
theorem unisonbftcert_frontier_complete_pack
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
  ⟨ub01_heterogeneous_tree_invariance tA tB hflat,
   ub02_fixed_point_quant_scale_invariance tA.eval tB.eval scaleQ,
   ub03_verified_gen_f_plus_1_honesty f byz cert,
   ub04_verified_gen_anti_steering f byz cert proposedTok canonicalTok,
   ub05_liveness_under_f_byzantine f byz,
   ub06_checkpoint_quorum_intersection f byz q1 q2,
   ub07_equivocation_safety_no_conflict f byz q1 q2 tok1 tok2,
   ub08_argmaxLR_eq_argmaxRL x xs,
   ub09_spec_batch_soundness proposedBatch canonicalBatch,
   ub10_channel1_zero_float_drift sBest sRunner chScale hch⟩

/-- Concrete Non-Vacuity Inhabitant (`W1`/`W2`/`W3`/`Ch1`): Constructs a live concrete
    `n = 4, f = 1` Unison cluster instance explicitly witnessing every pillar's hypotheses
    and all ten Tier-1 specifications simultaneously (proving non-vacuity of the 5-pillar capstone). -/
theorem nonvacuity_valid_unison_inhabitant :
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
  ⟨rfl,
   ⟨by decide, ub02_fixed_point_quant_scale_invariance w2AccA w2AccB 8⟩,
   ⟨by decide, by decide, by decide⟩,
   ub03_verified_gen_f_plus_1_honesty 1 w3Byz w3Quorum1,
   ub04_verified_gen_anti_steering 1 w3Byz w3Quorum1 7 7,
   ub05_liveness_under_f_byzantine 1 w3Byz,
   ⟨rfl, by decide, by decide⟩,
   ub06_checkpoint_quorum_intersection 1 w3Byz w3Quorum1 w3Quorum2,
   ub07_equivocation_safety_no_conflict 1 w3Byz w3Quorum1 w3Quorum2 7 7,
   ub08_argmaxLR_satisfies_canonical_spec 1000 [992, 512],
   rfl,
   ⟨by decide, ub09_spec_batch_soundness [7, 8, 12] [7, 8, 12]⟩,
   ⟨by decide, ub10_channel1_zero_float_drift ch1WitnessBest ch1WitnessRunner ch1WitnessScaleQ (by decide)⟩⟩

end UnisonBftCert
