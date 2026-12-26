/-
  UnisonBftCert.Proofs.CheckpointEquivocation — Pillar P3 Proofs (`UB06`, `UB07`, `W3`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Axiom ceiling: strictly <= {propext}.
-/
import UnisonBftCert.Spec.CheckpointEquivocation

namespace UnisonBftCert.Proofs

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open UnisonBftCert.Core
open UnisonBftCert.Spec

private theorem p3_quorum_inter_ge_f_plus_1 {n : Nat} (f : Nat) (q1 q2 : Fin n → Bool)
    (hn : n = 3 * f + 1) (hq1 : 2 * f + 1 ≤ countFin q1) (hq2 : 2 * f + 1 ≤ countFin q2) :
    f + 1 ≤ countFin (fun i => q1 i && q2 i) := by
  have hsum : (2 * f + 1) + (2 * f + 1) ≤ countFin q1 + countFin q2 :=
    Nat.add_le_add hq1 hq2
  have hlow : countFin q1 + countFin q2 ≤ n + countFin (fun i => q1 i && q2 i) :=
    ubCountFin_inter_lower q1 q2
  have harith : (3 * f + 1) + (f + 1) = (2 * f + 1) + (2 * f + 1) := by
    have h4 : 3 * f + f = 2 * f + 2 * f := by
      have h31 : 3 * f + f = 4 * f := by rw [← Nat.succ_mul 3 f]
      have h22 : 2 * f + 2 * f = 4 * f := by rw [← Nat.add_mul 2 2 f]
      exact Eq.trans h31 h22.symm
    rw [Nat.add_assoc (3 * f) 1 (f + 1), Nat.add_left_comm 1 f 1,
        ← Nat.add_assoc (3 * f) f (1 + 1), h4]
    rw [Nat.add_assoc (2 * f) (2 * f) (1 + 1), Nat.add_left_comm (2 * f) 1 1,
        ← Nat.add_assoc (2 * f) 1 (2 * f + 1)]
  have hle : (3 * f + 1) + (f + 1) ≤ (3 * f + 1) + countFin (fun i => q1 i && q2 i) := by
    rw [harith, ← hn]
    exact Nat.le_trans hsum hlow
  exact Nat.le_of_add_le_add_left hle

/-- UB06: Checkpoint quorum intersection over `n = 3f + 1`: any two `2f + 1` quorums
    intersect in at least `f + 1` nodes, including at least `1` honest provider. -/
theorem ub06_checkpoint_quorum_intersection {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool) :
    CheckpointQuorumIntersectionSpec f byz q1 q2 := by
  intro hn hbyz hq1 hq2
  have hinter : f + 1 ≤ countFin (fun i => q1 i && q2 i) :=
    p3_quorum_inter_ge_f_plus_1 f q1 q2 hn hq1 hq2
  have hex := ubExists_honest_in_set (fun i => q1 i && q2 i) byz hbyz hinter
  refine ⟨hinter,
          ubCountFin_honest_ge_of_excess (fun i => q1 i && q2 i) byz hbyz hinter, ?_⟩
  match hex with
  | ⟨v, hv12, hvb⟩ => exact ⟨v, bool_and_left hv12, bool_and_right hv12, hvb⟩

/-- UB07 (Safety): Under `n = 3f + 1`, `|byz| <= f`, and honest non-equivocation, no two
    `2f + 1` checkpoint quorums can certify conflicting tokens `tok1 != tok2`. -/
theorem ub07_equivocation_safety_no_conflict {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool)
    (tok1 tok2 : Nat) :
    EquivocationSlashingSpec f byz q1 q2 tok1 tok2 := by
  intro hn hbyz hq1 hq2 hhon
  match (ub06_checkpoint_quorum_intersection f byz q1 q2 hn hbyz hq1 hq2).2.2 with
  | ⟨v, hv1, hv2, hvb⟩ => exact hhon v hvb hv1 hv2

/-- UB07 (Slashing Accountability): Whenever conflicting `2f + 1` checkpoints (`tok1 != tok2`)
    exist under honest non-equivocation, every double-signer in `q1 ∩ q2` is provably
    Byzantine, triggers `isSlashableEquivocator`, and forces `>= f + 1` Byzantine equivocators. -/
theorem ub07_equivocation_slashing_accountability {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool)
    (tok1 tok2 : Nat) (hn : n = 3 * f + 1)
    (hq1 : 2 * f + 1 ≤ countFin q1) (hq2 : 2 * f + 1 ≤ countFin q2)
    (hne : tok1 ≠ tok2)
    (hhon : ∀ v : Fin n, byz v = false → q1 v = true → q2 v = true → tok1 = tok2) :
    f + 1 ≤ quorumIntersectionCount q1 q2 ∧
    (∀ v : Fin n, q1 v = true → q2 v = true →
      byz v = true ∧ isSlashableEquivocator q1 q2 tok1 tok2 v = true) ∧
    f + 1 ≤ countFin byz := by
  have hinter : f + 1 ≤ quorumIntersectionCount q1 q2 :=
    p3_quorum_inter_ge_f_plus_1 f q1 q2 hn hq1 hq2
  have hallByz : ∀ v : Fin n, q1 v = true → q2 v = true →
      byz v = true ∧ isSlashableEquivocator q1 q2 tok1 tok2 v = true := by
    intro v hv1 hv2
    have hbv : byz v = true := by
      cases hb : byz v with
      | true => rfl
      | false => exact False.elim (hne (hhon v hb hv1 hv2))
    have hslash : isSlashableEquivocator q1 q2 tok1 tok2 v = true := by
      unfold isSlashableEquivocator
      rw [hv1, hv2, decide_eq_true hne]
      rfl
    exact ⟨hbv, hslash⟩
  have hmono : quorumIntersectionCount q1 q2 ≤ countFin byz := by
    apply ubCountFin_mono
    intro v hv
    exact (hallByz v (bool_and_left hv) (bool_and_right hv)).1
  exact ⟨hinter, hallByz, Nat.le_trans hinter hmono⟩

/-- `ConstellationCore.Consensus` Election-Safety Bridge: Unison `2f + 1` checkpoints over
    `n = 3f + 1` satisfy strict-majority `n < 2 * (2f + 1)`, directly inheriting
    `ConstellationCore.Consensus.election_safety` for single-vote checkpoint rounds. -/
theorem p3_consensus_election_safety_bridge {n f : Nat} (vr : VoteRecord n) (tok1 tok2 : Nat)
    (hn : n = 3 * f + 1) (h1 : 2 * f + 1 ≤ quorumVotes vr tok1)
    (h2 : 2 * f + 1 ≤ quorumVotes vr tok2) :
    tok1 = tok2 := by
  have hmaj : n < 2 * (2 * f + 1) := by
    rw [hn, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have h34 : 3 * f ≤ 4 * f := Nat.mul_le_mul_right f (by decide : 3 ≤ 4)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h34 1)
      (Nat.add_lt_add_left (by decide : 1 < 2) (4 * f))
  exact election_safety vr tok1 tok2 h1 h2 hmaj

/-- `ConstellationCore.Consensus` Commit-Monotonicity & Anti-Rollback Bridge: Every reachable
    checkpoint chain extension preserves monotonic `commitStep` and `epoch` with zero rollback. -/
theorem p3_checkpoint_commit_mono_no_rollback {s0 s : CheckpointChainState}
    (hr : ReachableFrom checkpointTransSys s0 s) :
    s0.commitStep ≤ s.commitStep ∧ ¬ (s.commitStep < s0.commitStep) ∧ s0.epoch ≤ s.epoch := by
  have hstepMono : EpochMono checkpointTransSys (fun st => st.commitStep) := by
    intro a b hst
    cases hst with
    | advance _ => exact Nat.le_succ a.commitStep
    | batchAdvance k _ _ => exact Nat.le_add_right a.commitStep k
  have hepochMono : EpochMono checkpointTransSys (fun st => st.epoch) := by
    intro a b hst
    cases hst with
    | advance _ => exact Nat.le_succ a.epoch
    | batchAdvance _ _ _ => exact Nat.le_succ a.epoch
  have hcm := commit_mono_no_rollback checkpointTransSys (fun st => st.commitStep) hstepMono hr
  have hem := epoch_mono_reachable checkpointTransSys (fun st => st.epoch) hepochMono hr
  exact ⟨hcm.1, hcm.2, hem⟩

/-- `ConstellationCore.CryptoPrim` + `WireJson` Bridge: Canonical big-endian checkpoint wire
    encoding produces deterministic self-equal SHA-256 digests and 64-byte aligned padding. -/
theorem p3_checkpoint_digest_deterministic (epoch stepIdx tokId : Nat) :
    digestEq (checkpointDigest epoch stepIdx tokId) (checkpointDigest epoch stepIdx tokId) = true ∧
    (padSha256 (checkpointWireBytes epoch stepIdx tokId)).length % 64 = 0 :=
  ⟨ubDigestEq_refl (checkpointDigest epoch stepIdx tokId),
   padSha256_len_mod_64 (checkpointWireBytes epoch stepIdx tokId)⟩

/-- W3 Quorum-Intersection & Slashing Witness (`verify_unisonbft_z3.py` / RT3):
    For `n = 4, f = 1`, `q1 = {0,1,2}` and `q2 = {0,1,3}` (`|q1| = |q2| = 3 = 2f + 1`)
    intersect in `2 >= f + 1` nodes (`0` and `1`), both slashable on conflicting tokens `7 != 99`. -/
theorem p3_w3_quorum_intersection_slash_witness :
    checkpointQuorumAccept 1 w3Quorum1 = true ∧
    checkpointQuorumAccept 1 w3Quorum2 = true ∧
    quorumIntersectionCount w3Quorum1 w3Quorum2 = 2 ∧
    isSlashableEquivocator w3Quorum1 w3Quorum2 7 99 ⟨0, by decide⟩ = true ∧
    isSlashableEquivocator w3Quorum1 w3Quorum2 7 99 ⟨1, by decide⟩ = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end UnisonBftCert.Proofs
