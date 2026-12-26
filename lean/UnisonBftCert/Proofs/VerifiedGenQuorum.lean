/-
  UnisonBftCert.Proofs.VerifiedGenQuorum — Pillar P2 Proofs (`UB03`, `UB04`, `UB05`, `W1`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Axiom ceiling: strictly <= {propext}.
-/
import UnisonBftCert.Spec.VerifiedGenQuorum

namespace UnisonBftCert.Proofs

open ConstellationCore.Protocol
open ConstellationCore.CertComb
open UnisonBftCert.Core
open UnisonBftCert.Spec

/-- UB03: Verified-generation `f + 1` honesty guarantee over `Fin n → Bool` provider bitsets:
    under `n >= 3f + 1` and `|byz| <= f`, every certificate with `|cert| >= f + 1` includes
    at least one honest provider. -/
theorem ub03_verified_gen_f_plus_1_honesty {n : Nat} (f : Nat) (byz cert : Fin n → Bool) :
    VerifiedGenHonestySpec f byz cert := by
  intro _ hbyz hcert
  exact ⟨ubCountFin_honest_ge_of_excess cert byz hbyz hcert,
         ubExists_honest_in_set cert byz hbyz hcert⟩

/-- UB03 (Cardinality Form): Pure integer cardinality witness `certSz - byzInCert >= 1`
    whenever `byzInCert <= B <= f` and `f + 1 <= certSz`. -/
theorem ub03_card_honest_ge_one (n f B certSz byzInCert : Nat)
    (_hn : 3 * f + 1 ≤ n) (hB : B ≤ f) (hcert : f + 1 ≤ certSz) (hbc : byzInCert ≤ B) :
    1 ≤ certSz - byzInCert := by
  have hbf : byzInCert ≤ f := Nat.le_trans hbc hB
  have h1 : 1 + byzInCert ≤ certSz := by
    rw [Nat.add_comm 1 byzInCert]
    exact Nat.le_trans (Nat.add_le_add_right hbf 1) hcert
  exact Nat.le_sub_of_add_le h1

/-- UB04: Anti-steering safety of verified generation: no coalition of `<= f` Byzantine
    providers can steer a certified token away from `canonicalTok` once `|cert| >= f + 1`. -/
theorem ub04_verified_gen_anti_steering {n : Nat} (f : Nat) (byz cert : Fin n → Bool)
    (proposedTok canonicalTok : Nat) :
    VerifiedGenAntiSteeringSpec f byz cert proposedTok canonicalTok := by
  intro hn hbyz hcert hhon
  exact hhon (ub03_verified_gen_f_plus_1_honesty f byz cert hn hbyz hcert).2

/-- UB05: Liveness under `f` Byzantine crash/omission faults: under `n >= 3f + 1` and
    `|byz| <= f`, at least `2f + 1` honest providers remain online (satisfying both the
    `2f + 1` checkpoint threshold and the `f + 1` verified-generation threshold). -/
theorem ub05_liveness_under_f_byzantine {n : Nat} (f : Nat) (byz : Fin n → Bool) :
    VerifiedGenLivenessSpec f byz := by
  intro hn hbyz
  have hcomp : countFin byz + countFin (fun i => !byz i) = n := ubCountFin_complement byz
  have h3f : (2 * f + 1) + f = 3 * f + 1 := by
    have h21 : 2 * f + f = 3 * f := by
      rw [← Nat.succ_mul 2 f]
    rw [Nat.add_right_comm (2 * f) 1 f, h21]
  have hle : (2 * f + 1) + f ≤ countFin (fun i => !byz i) + f := by
    rw [h3f]
    have hstep1 : 3 * f + 1 ≤ countFin byz + countFin (fun i => !byz i) := by
      rw [hcomp]
      exact hn
    have hstep2 : countFin byz + countFin (fun i => !byz i) ≤ f + countFin (fun i => !byz i) :=
      Nat.add_le_add_right hbyz _
    rw [Nat.add_comm f (countFin (fun i => !byz i))] at hstep2
    exact Nat.le_trans hstep1 hstep2
  have h2f1 : 2 * f + 1 ≤ countFin (fun i => !byz i) := Nat.le_of_add_le_add_right hle
  have hf1_le_2f1 : f + 1 ≤ 2 * f + 1 := by
    have h2 : 2 * f = f + f := by
      rw [Nat.succ_mul 1 f, Nat.one_mul]
    rw [h2]
    exact Nat.add_le_add_right (Nat.le_add_right f f) 1
  exact ⟨h2f1, Nat.le_trans hf1_le_2f1 h2f1⟩

/-- Executable soundness bridge: `verifiedGenCertAccept f cert = true` guarantees an honest
    provider inside `cert` whenever `3f + 1 <= n` and `|byz| <= f`. -/
theorem p2_verifiedGenCertAccept_sound {n : Nat} (f : Nat) (byz cert : Fin n → Bool)
    (hn : 3 * f + 1 ≤ n) (hbyz : countFin byz ≤ f) (hacc : verifiedGenCertAccept f cert = true) :
    1 ≤ honestSignersInCert byz cert ∧ ∃ v : Fin n, cert v = true ∧ byz v = false := by
  have hcert : f + 1 ≤ countFin cert := of_decide_eq_true hacc
  exact ub03_verified_gen_f_plus_1_honesty f byz cert hn hbyz hcert

/-- W1 Threshold-Boundary Separation Witness (`verify_unisonbft_z3.py` / RT1):
    For `n = 7, f = 2`, a sub-threshold certificate `|C| = f = 2` can be 100% Byzantine
    (`0` honest signers) and steer `99 != 7`, whereas Unison's `f + 1 = 3` threshold rejects
    `w1SubCert` and forces `>= 1` honest signer in `w1ValidCert`. -/
theorem p2_w1_subthreshold_steering_separation :
    bftClusterValid w1Cluster = true ∧
    countFin w1Byz = 2 ∧
    countFin w1SubCert = 2 ∧
    honestSignersInCert w1Byz w1SubCert = 0 ∧
    verifiedGenCertAccept w1Cluster.f w1SubCert = false ∧
    w1ProposedSteered ≠ w1CanonicalTok ∧
    verifiedGenCertAccept w1Cluster.f w1ValidCert = true ∧
    honestSignersInCert w1Byz w1ValidCert = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩

end UnisonBftCert.Proofs
