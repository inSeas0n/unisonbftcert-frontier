/-
  UnisonBftCert.Proofs.Channel1SphereLutBridge — Pillar P5 Proofs (`UB10`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Axiom ceiling: strictly <= {propext}.
-/
import UnisonBftCert.Spec.Channel1SphereLutBridge
import UnisonBftCert.Proofs.CanonicalIntLayer
import UnisonBftCert.Proofs.VerifiedGenQuorum
import UnisonBftCert.Proofs.ArgmaxAndBatchVerify

namespace UnisonBftCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.CertComb
open UnisonBftCert.Core
open UnisonBftCert.Spec

/-- UB10: Channel-1 Connectome SphereLUT / `mirage-bench` zero-float-drift soundness:
    any positive exact-integer logit margin `sBest - sRunner >= 1` guarantees strict
    winner ordering `sRunner < sBest` and strictly positive exact rational margin. -/
theorem ub10_channel1_zero_float_drift (sBest sRunner : Int) (scaleQ : Nat) (hq : 0 < scaleQ) :
    Channel1ZeroFloatDriftSpec sBest sRunner (exactMarginRatQ sBest sRunner scaleQ hq) := by
  intro hmargin
  exact ⟨ubInt_lt_of_one_le_sub sBest sRunner hmargin,
         ubRatQ_pos_of_int_pos (sBest - sRunner) scaleQ hq (ubInt_pos_of_one_le _ hmargin)⟩

/-- UB10 (Boolean Flip Elimination): Positive exact-integer margin eliminates integer
    argmax flip (`integerArgmaxFlip = false`). -/
theorem ub10_no_integer_flip_of_margin (sBest sRunner : Int)
    (hmargin : (1 : Int) ≤ sBest - sRunner) :
    sRunner < sBest ∧ integerArgmaxFlip sBest sRunner = false := by
  have hlt : sRunner < sBest := ubInt_lt_of_one_le_sub sBest sRunner hmargin
  refine ⟨hlt, ?_⟩
  unfold integerArgmaxFlip
  exact decide_eq_false (Int.not_le.mpr hlt)

/-- P5 (SphereLUT Zero-Drift Packed-vs-Dense Parity): Whenever packed SphereLUT integer
    weights pass `sphereLutPackedExactMatch`, exact integer dot products and quantized
    layer outputs match dense integer weights bit-for-bit across all activations. -/
theorem p5_spherelut_packed_exact_zero_drift (wDense wPacked act : List Int) (scaleQ : Int)
    (hmatch : sphereLutPackedExactMatch wDense wPacked = true) :
    wDense = wPacked ∧
    dotIntList wDense act = dotIntList wPacked act ∧
    canonicalIntLayer wDense act scaleQ = canonicalIntLayer wPacked act scaleQ := by
  have heq : wDense = wPacked := (ub09_verifySpecBatch_iff_eq wDense wPacked).mp hmatch
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

/-- P5 (Joint Channel-1 Connectome Audit Gate Soundness): Passing `channel1AuditGate`
    jointly certifies `f + 1` honest verification quorum, bit-exact SphereLUT zero-drift
    inference, and positive rational margin with zero argmax flip. -/
theorem p5_channel1_audit_gate_sound {n : Nat} (f : Nat) (byz cert : Fin n → Bool)
    (wDense wPacked act : List Int) (sBest sRunner : Int) (scaleQ : Nat) (hq : 0 < scaleQ)
    (hbyz : countFin byz ≤ f)
    (hgate : channel1AuditGate f cert wDense wPacked sBest sRunner = true) :
    1 ≤ honestSignersInCert byz cert ∧
    (∃ v : Fin n, cert v = true ∧ byz v = false) ∧
    dotIntList wDense act = dotIntList wPacked act ∧
    sRunner < sBest ∧
    RatQ.lt RatQ.zero (exactMarginRatQ sBest sRunner scaleQ hq) ∧
    integerArgmaxFlip sBest sRunner = false := by
  unfold channel1AuditGate at hgate
  have h123 := bool_and_left hgate
  have h4 := bool_and_right hgate
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  have hn : 3 * f + 1 ≤ n := of_decide_eq_true h1
  have hcert : f + 1 ≤ countFin cert := of_decide_eq_true h2
  have hmargin : (1 : Int) ≤ sBest - sRunner := of_decide_eq_true h4
  have hhon := ub03_verified_gen_f_plus_1_honesty f byz cert hn hbyz hcert
  have hsp := p5_spherelut_packed_exact_zero_drift wDense wPacked act (scaleQ : Int) h3
  have hz := ub10_channel1_zero_float_drift sBest sRunner scaleQ hq hmargin
  have hnf := ub10_no_integer_flip_of_margin sBest sRunner hmargin
  exact ⟨hhon.1, hhon.2, hsp.2.1, hz.1, hz.2, hnf.2⟩

/-- P5 Concrete Zero-Drift Witness: SphereLUT integer margin `1024 - 992 = 32` (`scaleQ = 128`,
    exact rational margin `32/128 = 1/4 > 0`) has zero argmax flip (`[]` zero axioms). -/
theorem p5_channel1_witness_zero_drift :
    (1 : Int) ≤ ch1WitnessBest - ch1WitnessRunner ∧
    ch1WitnessRunner < ch1WitnessBest ∧
    RatQ.eqv
      (exactMarginRatQ ch1WitnessBest ch1WitnessRunner ch1WitnessScaleQ (by decide))
      (RatQ.mkQ 1 4) ∧
    RatQ.lt RatQ.zero
      (exactMarginRatQ ch1WitnessBest ch1WitnessRunner ch1WitnessScaleQ (by decide)) ∧
    integerArgmaxFlip ch1WitnessBest ch1WitnessRunner = false :=
  ⟨by decide, by decide, rfl, by decide, rfl⟩

end UnisonBftCert.Proofs
