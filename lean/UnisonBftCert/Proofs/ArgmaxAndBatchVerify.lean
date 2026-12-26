/-
  UnisonBftCert.Proofs.ArgmaxAndBatchVerify — Pillar P4 Proofs (`UB08`, `UB09`, `RT4`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Axiom ceiling: strictly <= {propext}.
-/
import UnisonBftCert.Spec.ArgmaxAndBatchVerify

namespace UnisonBftCert.Proofs

open ConstellationCore.CertComb
open UnisonBftCert.Core
open UnisonBftCert.Spec

/-! ### 1. Exact 3-Logit `UB08` Lowest-ID Argmax Reduction Invariance (`verify_unisonbft_z3.py`) -/

theorem ub08_argmax3_lr_eq_rl (l0 l1 l2 : Int) :
    pickLR3 l0 l1 l2 = pickRL3 l0 l1 l2 ∧
    l0 ≤ valPick3 l0 l1 l2 (pickLR3 l0 l1 l2) ∧
    l1 ≤ valPick3 l0 l1 l2 (pickLR3 l0 l1 l2) ∧
    l2 ≤ valPick3 l0 l1 l2 (pickLR3 l0 l1 l2) ∧
    (pickLR3 l0 l1 l2 = 1 → l0 < l1) ∧
    (pickLR3 l0 l1 l2 = 2 → l0 < l2 ∧ l1 < l2) := by
  unfold pickLR3 pickRL3 valPick3
  cases h10 : decide (l1 ≤ l0) with
  | true =>
    have h10p : l1 ≤ l0 := of_decide_eq_true h10
    have h01f : decide (l0 < l1) = false := decide_eq_false (Int.not_lt.mpr h10p)
    cases h20 : decide (l2 ≤ l0) with
    | true =>
      have h20p : l2 ≤ l0 := of_decide_eq_true h20
      have h02f : decide (l0 < l2) = false := decide_eq_false (Int.not_lt.mpr h20p)
      cases h12 : decide (l1 < l2) with
      | true =>
        rw [h02f]
        exact ⟨rfl, Int.le_refl l0, h10p, h20p,
               (fun h => by cases h), (fun h => by cases h)⟩
      | false =>
        rw [h01f]
        exact ⟨rfl, Int.le_refl l0, h10p, h20p,
               (fun h => by cases h), (fun h => by cases h)⟩
    | false =>
      have h02p : l0 < l2 := Int.lt_of_not_ge (of_decide_eq_false h20)
      have h12p : l1 < l2 := Int.lt_of_le_of_lt h10p h02p
      have h02t : decide (l0 < l2) = true := decide_eq_true h02p
      have h12t : decide (l1 < l2) = true := decide_eq_true h12p
      rw [h12t, h02t]
      exact ⟨rfl, Int.le_of_lt h02p, Int.le_of_lt h12p, Int.le_refl l2,
             (fun h => by cases h), (fun _ => ⟨h02p, h12p⟩)⟩
  | false =>
    have h01p : l0 < l1 := Int.lt_of_not_ge (of_decide_eq_false h10)
    have h01t : decide (l0 < l1) = true := decide_eq_true h01p
    cases h21 : decide (l2 ≤ l1) with
    | true =>
      have h21p : l2 ≤ l1 := of_decide_eq_true h21
      have h12f : decide (l1 < l2) = false := decide_eq_false (Int.not_lt.mpr h21p)
      rw [h12f, h01t]
      exact ⟨rfl, Int.le_of_lt h01p, Int.le_refl l1, h21p,
             (fun _ => h01p), (fun h => by cases h)⟩
    | false =>
      have h12p : l1 < l2 := Int.lt_of_not_ge (of_decide_eq_false h21)
      have h02p : l0 < l2 := Int.lt_trans h01p h12p
      have h12t : decide (l1 < l2) = true := decide_eq_true h12p
      have h02t : decide (l0 < l2) = true := decide_eq_true h02p
      rw [h12t, h02t]
      exact ⟨rfl, Int.le_of_lt h02p, Int.le_of_lt h12p, Int.le_refl l2,
             (fun h => by cases h), (fun _ => ⟨h02p, h12p⟩)⟩

/-! ### 2. Arbitrary-Length Canonical Lowest-ID Argmax Uniqueness & `LR == RL` Invariance -/

/-- Any two argmax algorithms satisfying `CanonicalArgmaxSpec` on the same logit list
    must return the exact same `(chosenIdx, chosenVal)`. -/
theorem ub08_argmax_unique_of_canonical_spec (logits : List Int)
    (i1 i2 : Nat) (v1 v2 : Int)
    (h1 : CanonicalArgmaxSpec logits i1 v1)
    (h2 : CanonicalArgmaxSpec logits i2 v2) :
    i1 = i2 ∧ v1 = v2 := by
  have h12 := h1.2 i2 v2 h2.1.2
  have h21 := h2.2 i1 v1 h1.1.2
  have hv : v1 = v2 := Int.le_antisymm h21.1 h12.1
  have hi : i1 = i2 := Nat.le_antisymm (h12.2 hv.symm) (h21.2 hv)
  exact ⟨hi, hv⟩

private theorem ubArgmaxLRAux_inv :
    ∀ (vs : List Int) (bestIdx : Nat) (bestVal : Int) (curIdx : Nat),
      bestIdx < curIdx →
      let res := argmaxLRAux bestIdx bestVal curIdx vs
      ((res.1 = bestIdx ∧ res.2 = bestVal) ∨
       (∃ k : Nat, k < vs.length ∧ res.1 = curIdx + k ∧ ubIntAt vs k = some res.2 ∧ bestVal < res.2)) ∧
      bestVal ≤ res.2 ∧
      (bestVal = res.2 → res.1 = bestIdx) ∧
      (∀ (k : Nat) (v : Int), ubIntAt vs k = some v →
        v ≤ res.2 ∧ (v = res.2 → res.1 ≤ curIdx + k))
  | [], bestIdx, bestVal, _, _ =>
    ⟨Or.inl ⟨rfl, rfl⟩, Int.le_refl bestVal, fun _ => rfl,
     fun _ _ h => by cases h⟩
  | v :: vs, bestIdx, bestVal, curIdx, hlt => by
    unfold argmaxLRAux
    cases hcmp : decide (bestVal < v) with
    | true =>
      have hbv : bestVal < v := of_decide_eq_true hcmp
      have ih := ubArgmaxLRAux_inv vs curIdx v (curIdx + 1) (Nat.lt_succ_self curIdx)
      dsimp only at ih ⊢
      have hbv_lt_res : bestVal < (argmaxLRAux curIdx v (curIdx + 1) vs).2 :=
        Int.lt_of_lt_of_le hbv ih.2.1
      refine ⟨?_, Int.le_of_lt hbv_lt_res, fun heq => False.elim (Int.lt_irrefl _ (by rw [← heq] at hbv_lt_res; exact hbv_lt_res)), ?_⟩
      · cases ih.1 with
        | inl hkept =>
          refine Or.inr ⟨0, Nat.zero_lt_succ _, ?_, ?_, hbv_lt_res⟩
          · rw [hkept.1, Nat.add_zero]
          · rw [hkept.2]; rfl
        | inr htail =>
          match htail with
          | ⟨k, hklen, hr1, hget, _⟩ =>
            refine Or.inr ⟨k + 1, Nat.succ_lt_succ hklen, ?_, hget, hbv_lt_res⟩
            rw [hr1, Nat.add_assoc, Nat.add_comm 1 k]
      · intro k w hkw
        cases k with
        | zero =>
          have hweq : v = w := Option.some.inj hkw
          rw [← hweq]
          refine ⟨ih.2.1, fun hvres => ?_⟩
          rw [ih.2.2.1 hvres, Nat.add_zero]
          exact Nat.le_refl curIdx
        | succ k' =>
          have hsub := ih.2.2.2 k' w hkw
          refine ⟨hsub.1, fun hwres => ?_⟩
          have hle := hsub.2 hwres
          rw [Nat.add_right_comm curIdx 1 k'] at hle
          exact hle
    | false =>
      have hvle : v ≤ bestVal := Int.le_of_not_gt (of_decide_eq_false hcmp)
      have ih := ubArgmaxLRAux_inv vs bestIdx bestVal (curIdx + 1) (Nat.lt_succ_of_lt hlt)
      dsimp only at ih ⊢
      refine ⟨?_, ih.2.1, ih.2.2.1, ?_⟩
      · cases ih.1 with
        | inl hkept => exact Or.inl hkept
        | inr htail =>
          match htail with
          | ⟨k, hklen, hr1, hget, hstrict⟩ =>
            refine Or.inr ⟨k + 1, Nat.succ_lt_succ hklen, ?_, hget, hstrict⟩
            rw [hr1, Nat.add_assoc, Nat.add_comm 1 k]
      · intro k w hkw
        cases k with
        | zero =>
          have hweq : v = w := Option.some.inj hkw
          rw [← hweq]
          refine ⟨Int.le_trans hvle ih.2.1, fun hvres => ?_⟩
          have hbeq : bestVal = (argmaxLRAux bestIdx bestVal (curIdx + 1) vs).2 :=
            Int.le_antisymm ih.2.1 (by rw [← hvres]; exact hvle)
          rw [ih.2.2.1 hbeq, Nat.add_zero]
          exact Nat.le_of_lt hlt
        | succ k' =>
          have hsub := ih.2.2.2 k' w hkw
          refine ⟨hsub.1, fun hwres => ?_⟩
          have hle := hsub.2 hwres
          rw [Nat.add_right_comm curIdx 1 k'] at hle
          exact hle

/-- UB08 (General Left-to-Right): `argmaxLR` satisfies `CanonicalArgmaxSpec` for every
    non-empty integer logit vector of arbitrary vocabulary size. -/
theorem ub08_argmaxLR_satisfies_canonical_spec (x : Int) (xs : List Int) :
    CanonicalArgmaxSpec (x :: xs) (argmaxLR x xs).1 (argmaxLR x xs).2 := by
  have hinv := ubArgmaxLRAux_inv xs 0 x 1 Nat.zero_lt_one
  unfold argmaxLR
  refine ⟨?_, ?_⟩
  · cases hinv.1 with
    | inl hkept =>
      rw [hkept.1, hkept.2]
      exact ⟨Nat.zero_lt_succ _, rfl⟩
    | inr htail =>
      match htail with
      | ⟨k, hklen, hr1, hget, _⟩ =>
        have hr1' : (argmaxLRAux 0 x 1 xs).1 = k + 1 := by
          rw [hr1, Nat.add_comm]
        rw [hr1']
        exact ⟨Nat.succ_lt_succ hklen, hget⟩
  · intro j v hjv
    cases j with
    | zero =>
      have hxe : x = v := Option.some.inj hjv
      rw [← hxe]
      refine ⟨hinv.2.1, fun hxeq => ?_⟩
      rw [hinv.2.2.1 hxeq]
      exact Nat.le_refl 0
    | succ k =>
      have hsub := hinv.2.2.2 k v hjv
      refine ⟨hsub.1, fun hveq => ?_⟩
      have hle := hsub.2 hveq
      rw [Nat.add_comm 1 k] at hle
      exact hle

private theorem ubArgmaxRLFrom_inv :
    ∀ (xs : List Int) (base : Nat) (x : Int),
      let res := argmaxRLFrom base x xs
      (∃ k : Nat, k < (x :: xs).length ∧ res.1 = base + k ∧ ubIntAt (x :: xs) k = some res.2) ∧
      (∀ (j : Nat) (v : Int), ubIntAt (x :: xs) j = some v →
        v ≤ res.2 ∧ (v = res.2 → res.1 ≤ base + j))
  | [], base, x => by
    unfold argmaxRLFrom
    refine ⟨⟨0, Nat.zero_lt_succ 0, (Nat.add_zero base).symm, rfl⟩, ?_⟩
    intro j v hjv
    cases j with
    | zero =>
      have hxe : x = v := Option.some.inj hjv
      rw [← hxe, Nat.add_zero]
      exact ⟨Int.le_refl x, fun _ => Nat.le_refl base⟩
    | succ k => cases hjv
  | y :: ys, base, x => by
    unfold argmaxRLFrom
    have ih := ubArgmaxRLFrom_inv ys (base + 1) y
    dsimp only at ih ⊢
    cases hcmp : decide ((argmaxRLFrom (base + 1) y ys).2 ≤ x) with
    | true =>
      have htx : (argmaxRLFrom (base + 1) y ys).2 ≤ x := of_decide_eq_true hcmp
      refine ⟨⟨0, Nat.zero_lt_succ _, (Nat.add_zero base).symm, rfl⟩, ?_⟩
      intro j v hjv
      cases j with
      | zero =>
        have hxe : x = v := Option.some.inj hjv
        rw [← hxe, Nat.add_zero]
        exact ⟨Int.le_refl x, fun _ => Nat.le_refl base⟩
      | succ k =>
        have hsub := ih.2 k v hjv
        exact ⟨Int.le_trans hsub.1 htx, fun _ => Nat.le_add_right base (k + 1)⟩
    | false =>
      have hxt : x < (argmaxRLFrom (base + 1) y ys).2 :=
        Int.lt_of_not_ge (of_decide_eq_false hcmp)
      refine ⟨?_, ?_⟩
      · match ih.1 with
        | ⟨k, hklen, hr1, hget⟩ =>
          refine ⟨k + 1, Nat.succ_lt_succ hklen, ?_, hget⟩
          rw [hr1, Nat.add_assoc, Nat.add_comm 1 k]
      · intro j v hjv
        cases j with
        | zero =>
          have hxe : x = v := Option.some.inj hjv
          rw [← hxe]
          exact ⟨Int.le_of_lt hxt, fun heq => False.elim (Int.lt_irrefl _ (by rw [heq] at hxt; exact hxt))⟩
        | succ k =>
          have hsub := ih.2 k v hjv
          refine ⟨hsub.1, fun hveq => ?_⟩
          have hle := hsub.2 hveq
          rw [Nat.add_right_comm base 1 k] at hle
          exact hle

/-- UB08 (General Right-to-Left): `argmaxRL` satisfies `CanonicalArgmaxSpec` for every
    non-empty integer logit vector of arbitrary vocabulary size. -/
theorem ub08_argmaxRL_satisfies_canonical_spec (x : Int) (xs : List Int) :
    CanonicalArgmaxSpec (x :: xs) (argmaxRL x xs).1 (argmaxRL x xs).2 := by
  have hinv := ubArgmaxRLFrom_inv xs 0 x
  unfold argmaxRL
  refine ⟨?_, ?_⟩
  · match hinv.1 with
    | ⟨k, hklen, hr1, hget⟩ =>
      have hr1' : (argmaxRLFrom 0 x xs).1 = k := by
        rw [hr1, Nat.zero_add]
      rw [hr1']
      exact ⟨hklen, hget⟩
  · intro j v hjv
    have hsub := hinv.2 j v hjv
    refine ⟨hsub.1, fun hveq => ?_⟩
    have hle := hsub.2 hveq
    rw [Nat.zero_add] at hle
    exact hle

/-- UB08 (Arbitrary-Length Reduction-Order Invariance): Left-to-right and right-to-left
    canonical lowest-ID integer argmax return the exact same `(index, logit)` for every
    non-empty logit list. -/
theorem ub08_argmaxLR_eq_argmaxRL (x : Int) (xs : List Int) :
    argmaxLR x xs = argmaxRL x xs := by
  have huniq := ub08_argmax_unique_of_canonical_spec (x :: xs)
    (argmaxLR x xs).1 (argmaxRL x xs).1 (argmaxLR x xs).2 (argmaxRL x xs).2
    (ub08_argmaxLR_satisfies_canonical_spec x xs)
    (ub08_argmaxRL_satisfies_canonical_spec x xs)
  cases hlr : argmaxLR x xs with
  | mk i1 v1 =>
    cases hrl : argmaxRL x xs with
    | mk i2 v2 =>
      rw [hlr, hrl] at huniq
      dsimp only at huniq
      rw [huniq.1, huniq.2]

/-! ### 3. Decoupled `K`-Token Speculative-Batch Verification Soundness (`UB09`, `RT4`) -/

private theorem ubCheckAllZip_eq_imp_list_eq :
    ∀ (xs ys : List Int),
      checkAllZip (fun a b => decide (a = b)) xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    have hxy : x = y := of_decide_eq_true (bool_and_left h)
    have htl : xs = ys := ubCheckAllZip_eq_imp_list_eq xs ys (bool_and_right h)
    rw [hxy, htl]

private theorem ubCheckAllZip_eq_refl :
    ∀ (xs : List Int), checkAllZip (fun a b => decide (a = b)) xs xs = true
  | [] => rfl
  | x :: xs => by
    show (decide (x = x) && checkAllZip (fun a b => decide (a = b)) xs xs) = true
    rw [decide_eq_true rfl, ubCheckAllZip_eq_refl xs]
    rfl

/-- UB09 (Exact Equivalence): Parallel speculative-batch verification accepts iff the
    proposed `K`-token batch is bit-identical to the canonical exact-integer sequence. -/
theorem ub09_verifySpecBatch_iff_eq (proposed canonical : List Int) :
    verifySpecBatch proposed canonical = true ↔ proposed = canonical :=
  ⟨ubCheckAllZip_eq_imp_list_eq proposed canonical,
   fun heq => by rw [heq]; exact ubCheckAllZip_eq_refl canonical⟩

/-- UB09 (Tier-1 Spec): Decoupled `K`-token verified generation certifies `K >= 2` tokens
    in `1 < K` certificate rounds and accepts only exact canonical batches. -/
theorem ub09_spec_batch_soundness (proposed canonical : List Int) :
    SpeculativeBatchSoundnessSpec
      proposed.length specBatchCertRounds (seqTokenRounds proposed.length)
      proposed canonical (verifySpecBatch proposed canonical) := by
  refine ⟨?_, ?_⟩
  · intro hK h1 hseq
    rw [h1, hseq]
    exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hK
  · exact (ub09_verifySpecBatch_iff_eq proposed canonical).mp

/-- UB09 / RT4 (Single-Token Poisoning Rejection): Corrupting even a single token at any
    index `k < K` inside a speculative batch causes `verifySpecBatch` to reject (`false`). -/
theorem ub09_spec_batch_single_poison_rejects (proposed canonical : List Int)
    (k : Nat) (hp : k < proposed.length) (hc : k < canonical.length)
    (hne : proposed[k] ≠ canonical[k]) :
    verifySpecBatch proposed canonical = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have heq : proposed = canonical := (ub09_verifySpecBatch_iff_eq proposed canonical).mp hacc
  subst heq
  exact hne rfl

end UnisonBftCert.Proofs
