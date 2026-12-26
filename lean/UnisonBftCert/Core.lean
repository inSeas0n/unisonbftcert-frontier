/-
  UnisonBftCert.Core — Constructive Shared Algebra & ConstellationCore v2.0.0 Bridges
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Axiom ceiling: strictly <= {propext}.
-/
import Vendor.ConstellationCoreSingle

namespace UnisonBftCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.CertComb
open ConstellationCore.CryptoPrim

/-! ### 1. Finite Bitset Cardinality (`ConstellationCore.Protocol.countFin`) -/

private theorem ubBoolBit_not_add (b : Bool) :
    boolBit b + boolBit (!b) = 1 := by
  cases b <;> rfl

private theorem ubBoolBit_split (a b : Bool) :
    boolBit a = boolBit (a && !b) + boolBit (a && b) := by
  cases a <;> cases b <;> rfl

private theorem ubBoolBit_mono {a b : Bool} (h : a = true → b = true) :
    boolBit a ≤ boolBit b := by
  cases a with
  | false => exact Nat.zero_le _
  | true =>
    have hb : b = true := h rfl
    rw [hb]
    exact Nat.le_refl 1

theorem ubCountFin_complement {n : Nat} (p : Fin n → Bool) :
    countFin p + countFin (fun i => !p i) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (p ⟨n, Nat.lt_succ_self n⟩)) +
         (countFin (fun i : Fin n => !p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (!p ⟨n, Nat.lt_succ_self n⟩)) = n + 1
    have hsub := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hbit := ubBoolBit_not_add (p ⟨n, Nat.lt_succ_self n⟩)
    have hrearr :
        ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]
    rw [hrearr, hsub, hbit]

theorem ubCountFin_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i : Fin n, p i = true → q i = true) :
    countFin p ≤ countFin q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    show countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         boolBit (p ⟨n, Nat.lt_succ_self n⟩) ≤
         countFin (fun i : Fin n => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         boolBit (q ⟨n, Nat.lt_succ_self n⟩)
    exact Nat.add_le_add
      (ih (fun i hp => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hp))
      (ubBoolBit_mono (h ⟨n, Nat.lt_succ_self n⟩))

theorem ubCountFin_split {n : Nat} (a b : Fin n → Bool) :
    countFin a = countFin (fun i => a i && !b i) + countFin (fun i => a i && b i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show countFin (fun i : Fin n => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         boolBit (a ⟨n, Nat.lt_succ_self n⟩) =
         (countFin (fun i : Fin n => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
                                     !b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (a ⟨n, Nat.lt_succ_self n⟩ && !b ⟨n, Nat.lt_succ_self n⟩)) +
         (countFin (fun i : Fin n => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
                                     b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (a ⟨n, Nat.lt_succ_self n⟩ && b ⟨n, Nat.lt_succ_self n⟩))
    have hsub := ih (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hbit := ubBoolBit_split (a ⟨n, Nat.lt_succ_self n⟩) (b ⟨n, Nat.lt_succ_self n⟩)
    have hrearr :
        ∀ x y z w : Nat, (x + y) + (z + w) = (x + z) + (y + w) := by
      intro x y z w
      rw [Nat.add_assoc x y (z + w), Nat.add_left_comm y z w, ← Nat.add_assoc x z (y + w)]
    rw [hrearr, ← hsub, ← hbit]

theorem ubCountFin_and_le_right {n : Nat} (a b : Fin n → Bool) :
    countFin (fun i => a i && b i) ≤ countFin b :=
  ubCountFin_mono (fun _ h => bool_and_right h)

theorem ubCountFin_and_le_left {n : Nat} (a b : Fin n → Bool) :
    countFin (fun i => a i && b i) ≤ countFin a :=
  ubCountFin_mono (fun _ h => bool_and_left h)

theorem ubCountFin_and_not_add_ge {n : Nat} (a b : Fin n → Bool) :
    countFin a ≤ countFin (fun i => a i && !b i) + countFin b := by
  rw [ubCountFin_split a b]
  exact Nat.add_le_add_left (ubCountFin_and_le_right a b) _

theorem ubCountFin_inter_lower {n : Nat} (p q : Fin n → Bool) :
    countFin p + countFin q ≤ n + countFin (fun i => p i && q i) := by
  rw [← countFin_union_inter p q]
  exact Nat.add_le_add_right (countFin_le (fun i => p i || q i)) _

theorem ubCountFin_honest_ge_of_excess {n k : Nat} (a b : Fin n → Bool)
    (hb : countFin b ≤ k) (ha : k + 1 ≤ countFin a) :
    1 ≤ countFin (fun i => a i && !b i) := by
  have h1 : k + 1 ≤ countFin (fun i => a i && !b i) + countFin b :=
    Nat.le_trans ha (ubCountFin_and_not_add_ge a b)
  have h2 : 1 + k ≤ countFin (fun i => a i && !b i) + k := by
    rw [Nat.add_comm 1 k]
    exact Nat.le_trans h1 (Nat.add_le_add_left hb _)
  exact Nat.le_of_add_le_add_right h2

theorem ubExists_honest_in_set {n k : Nat} (a b : Fin n → Bool)
    (hb : countFin b ≤ k) (ha : k + 1 ≤ countFin a) :
    ∃ v : Fin n, a v = true ∧ b v = false := by
  have hpos : 0 < countFin (fun i => a i && !b i) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (ubCountFin_honest_ge_of_excess a b hb ha)
  match exists_of_countFin_pos (fun i => a i && !b i) hpos with
  | ⟨v, hv⟩ =>
    have hav : a v = true := bool_and_left hv
    have hnbv : (!b v) = true := bool_and_right hv
    cases hbv : b v with
    | false => exact ⟨v, hav, hbv⟩
    | true =>
      rw [hbv] at hnbv
      exact False.elim (Bool.noConfusion hnbv)

/-! ### 2. Exact Integer Sum & Dot-Product Algebra (`ConstellationCore.LinAlg`) -/

theorem ubSumInt_rev (xs : List Int) : sumInt xs.reverse = sumInt xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, sumInt_append, ih]
    show sumInt xs + (x + 0) = x + sumInt xs
    rw [Int.add_zero, Int.add_comm]

theorem ubSumInt_foldl_eq (acc : Int) (xs : List Int) :
    xs.foldl (· + ·) acc = acc + sumInt xs := by
  induction xs generalizing acc with
  | nil =>
    show acc = acc + 0
    rw [Int.add_zero]
  | cons x xs ih =>
    show xs.foldl (· + ·) (acc + x) = acc + (x + sumInt xs)
    rw [ih (acc + x), Int.add_assoc]

theorem ubDotIntList_comm : ∀ (ws xs : List Int), dotIntList ws xs = dotIntList xs ws
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | w :: ws, x :: xs => by
    show w * x + dotIntList ws xs = x * w + dotIntList xs ws
    rw [Int.mul_comm w x, ubDotIntList_comm ws xs]

theorem ubDotIntList_append :
    ∀ (ws1 ws2 xs1 xs2 : List Int),
      ws1.length = xs1.length →
      dotIntList (ws1 ++ ws2) (xs1 ++ xs2) = dotIntList ws1 xs1 + dotIntList ws2 xs2
  | [], ws2, [], xs2, _ => by
    show dotIntList ws2 xs2 = 0 + dotIntList ws2 xs2
    rw [Int.zero_add]
  | [], _, _ :: _, _, h => Nat.noConfusion h
  | _ :: _, _, [], _, h => Nat.noConfusion h
  | w :: ws1, ws2, x :: xs1, xs2, h => by
    show w * x + dotIntList (ws1 ++ ws2) (xs1 ++ xs2) =
         (w * x + dotIntList ws1 xs1) + dotIntList ws2 xs2
    rw [ubDotIntList_append ws1 ws2 xs1 xs2 (Nat.succ.inj h), Int.add_assoc]

theorem ubDotIntList_rev :
    ∀ (ws xs : List Int),
      ws.length = xs.length →
      dotIntList ws.reverse xs.reverse = dotIntList ws xs
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | w :: ws, x :: xs, h => by
    have htl : ws.length = xs.length := Nat.succ.inj h
    have hrevLen : ws.reverse.length = xs.reverse.length := by
      rw [List.length_reverse, List.length_reverse, htl]
    rw [List.reverse_cons, List.reverse_cons,
        ubDotIntList_append ws.reverse [w] xs.reverse [x] hrevLen,
        ubDotIntList_rev ws xs htl]
    show dotIntList ws xs + (w * x + 0) = w * x + dotIntList ws xs
    rw [Int.add_zero, Int.add_comm]

/-! ### 3. Constructive Integer & Rational Order Helpers (Zero `Classical.choice`) -/

theorem ubInt_lt_of_one_le_sub (a b : Int) (h : (1 : Int) ≤ a - b) : b < a := by
  have h0 : (0 : Int) < a - b := Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) h
  have hadd := Int.add_lt_add_right h0 b
  rw [Int.zero_add, Int.sub_add_cancel] at hadd
  exact hadd

theorem ubInt_le_of_lt (a b : Int) (h : a < b) : a ≤ b :=
  Int.le_of_lt h

theorem ubInt_not_lt_of_le (a b : Int) (h : a ≤ b) : ¬ (b < a) :=
  Int.not_lt.mpr h

theorem ubInt_pos_of_one_le (x : Int) (h : (1 : Int) ≤ x) : (0 : Int) < x :=
  Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) h

theorem ubRatQ_pos_of_int_pos (a : Int) (d : Nat) (hd : 0 < d) (ha : (0 : Int) < a) :
    RatQ.lt RatQ.zero (RatQ.mkQ a d hd) := by
  show (0 : Int) * (d : Int) < a * (1 : Int)
  rw [Int.zero_mul, Int.mul_one]
  exact ha

theorem ubRatQ_ofIntDen_eqv_of_eq (acc1 acc2 scaleQ : Int) (hq : (0 : Int) < scaleQ)
    (heq : acc1 = acc2) :
    RatQ.eqv (RatQ.ofIntDen acc1 scaleQ hq) (RatQ.ofIntDen acc2 scaleQ hq) := by
  rw [heq]
  exact RatQ.eqv_refl _

/-! ### 4. `CryptoPrim.Digest256` Reflexivity Helper -/

private theorem ubNat_beq_refl : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | n + 1 => ubNat_beq_refl n

theorem ubDigestEq_refl (d : Digest256) : digestEq d d = true := by
  unfold digestEq
  rw [ubNat_beq_refl d.h0, ubNat_beq_refl d.h1, ubNat_beq_refl d.h2, ubNat_beq_refl d.h3,
      ubNat_beq_refl d.h4, ubNat_beq_refl d.h5, ubNat_beq_refl d.h6, ubNat_beq_refl d.h7]
  rfl

end UnisonBftCert.Core
