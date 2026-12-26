/-
  UnisonBftCert.Proofs.CanonicalIntLayer — Pillar P1 Proofs (`UB01`, `UB02`, `W2`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Axiom ceiling: strictly <= {propext}.
-/
import UnisonBftCert.Spec.CanonicalIntLayer

namespace UnisonBftCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open UnisonBftCert.Core
open UnisonBftCert.Spec

/-- Any binary reduction tree evaluates identically to the canonical linear integer sum
    of its flattened leaves (hardware topology invariance across GPU vendors). -/
theorem ub01_redTree_eval_eq_sumInt :
    ∀ (t : RedTree), t.eval = sumInt t.flatten
  | .leaf v => by
    show v = v + 0
    rw [Int.add_zero]
  | .node l r => by
    show l.eval + r.eval = sumInt (l.flatten ++ r.flatten)
    rw [sumInt_append, ub01_redTree_eval_eq_sumInt l, ub01_redTree_eval_eq_sumInt r]

/-- UB01 (Tree-General): Any two heterogeneous GPU reduction trees sharing the same
    flattened exact-integer product stream produce bit-identical accumulators. -/
theorem ub01_heterogeneous_tree_invariance (tA tB : RedTree)
    (hflat : tA.flatten = tB.flatten) :
    CanonicalDotDeterminismSpec tA.eval tB.eval := by
  unfold CanonicalDotDeterminismSpec
  rw [ub01_redTree_eval_eq_sumInt tA, ub01_redTree_eval_eq_sumInt tB, hflat]

/-- UB01 (3-Term Z3 Mirror): Associativity and commutativity of 3-term exact integer
    dot products across opposite vendor reduction orders. -/
theorem ub01_dot_three_term_reassoc_comm (w1 w2 w3 x1 x2 x3 : Int) :
    CanonicalDotDeterminismSpec
      (dot3VendorA w1 w2 w3 x1 x2 x3)
      (dot3VendorB w1 w2 w3 x1 x2 x3) := by
  unfold CanonicalDotDeterminismSpec dot3VendorA dot3VendorB
  rw [Int.add_comm ((w1 * x1) + (w2 * x2)) (w3 * x3), Int.add_comm (w1 * x1) (w2 * x2)]

/-- Flattened pairwise product list sums identically to `ConstellationCore.LinAlg.dotIntList`. -/
theorem ub01_prodTerms_sum_eq_dotIntList :
    ∀ (ws xs : List Int), sumInt (prodTermsList ws xs) = dotIntList ws xs
  | [], _ => rfl
  | w :: ws, xs => by
    cases xs with
    | nil => rfl
    | cons x xs' =>
      show w * x + sumInt (prodTermsList ws xs') = w * x + dotIntList ws xs'
      rw [ub01_prodTerms_sum_eq_dotIntList ws xs']

/-- UB01 (Reversal Invariance): Exact integer dot products are bit-identical under
    forward and reversed accumulation orders for equal-length weight/activation vectors. -/
theorem ub01_dotIntList_reverse_invariance (ws xs : List Int) (hlen : ws.length = xs.length) :
    CanonicalDotDeterminismSpec (dotIntList ws xs) (dotIntList ws.reverse xs.reverse) :=
  (ubDotIntList_rev ws xs hlen).symm

/-- UB01 (`ConstellationCore.LinAlg` Bridge): Exact finite-dimension `dotInt` commutativity,
    additivity, scaling, and `matMul` row scaling for deterministic integer GEMM layers. -/
theorem ub01_dotInt_fin_comm_and_linearity {m k n : Nat} (c : Int)
    (u v w : Fin k → Int) (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    dotInt u v = dotInt v u ∧
    dotInt (vecAdd u v) w = dotInt u w + dotInt v w ∧
    dotInt (vecScale c u) v = c * dotInt u v ∧
    (∀ i j, matMul (fun r t => c * A r t) B i j = c * matMul A B i j) :=
  ⟨dotInt_comm u v, dotInt_add_left u v w, dotInt_scale_left c u v, matMul_scale_left c A B⟩

private theorem ubInt_fdiv_eq_ediv_of_pos (a : Int) :
    ∀ (q : Int), (0 : Int) < q → Int.fdiv a q = Int.ediv a q
  | Int.ofNat 0, hq => False.elim (Int.lt_irrefl 0 hq)
  | Int.ofNat (k + 1), _ => by
    cases a with
    | ofNat m =>
      cases m with
      | zero =>
        show (0 : Int) = Int.ofNat (0 / (k + 1))
        rw [Nat.zero_div]
        rfl
      | succ m' => rfl
    | negSucc m => rfl
  | Int.negSucc k, hq =>
    False.elim (Int.lt_irrefl 0 (Int.lt_trans hq (Int.negSucc_lt_zero k)))

/-- UB02: Exact integer fixed-point quantization scaling invariance under both floor
    (`Int.fdiv`) and Euclidean (`Int.ediv`) division, plus `fdiv = ediv` for `scaleQ >= 1`. -/
theorem ub02_fixed_point_quant_scale_invariance (acc1 acc2 scaleQ : Int) :
    CanonicalQuantScaleSpec acc1 acc2 scaleQ := by
  intro hq heq
  rw [heq]
  exact ⟨rfl, rfl, ubInt_fdiv_eq_ediv_of_pos acc2 scaleQ hq⟩

/-- UB02 (End-to-End Layer + `RatQ` Bridge): Equal-leaf heterogeneous reduction trees yield
    bit-identical floor/Euclidean quantized integer outputs (`fdiv = ediv`) and equivalent
    `ConstellationCore.RatQ` exact rational quotients for every `scaleQ > 0`. -/
theorem ub02_quant_layer_tree_determinism (tA tB : RedTree) (scaleQ : Int)
    (hq : (0 : Int) < scaleQ) (hflat : tA.flatten = tB.flatten) :
    quantFloor tA.eval scaleQ = quantFloor tB.eval scaleQ ∧
    quantEdiv tA.eval scaleQ = quantEdiv tB.eval scaleQ ∧
    quantFloor tA.eval scaleQ = quantEdiv tA.eval scaleQ ∧
    RatQ.eqv (RatQ.ofIntDen tA.eval scaleQ hq) (RatQ.ofIntDen tB.eval scaleQ hq) := by
  have heq : tA.eval = tB.eval := ub01_heterogeneous_tree_invariance tA tB hflat
  have hsc := ub02_fixed_point_quant_scale_invariance tA.eval tB.eval scaleQ hq heq
  exact ⟨hsc.1, hsc.2.1, hsc.2.2, ubRatQ_ofIntDen_eqv_of_eq tA.eval tB.eval scaleQ hq heq⟩

/-- UB02 (Forward vs. Reversed Linear Layer): Canonical and reversed integer linear layers
    agree bit-for-bit on every equal-length weight/activation pair. -/
theorem ub02_canonical_vs_reversed_layer_eq (ws xs : List Int) (scaleQ : Int)
    (hlen : ws.length = xs.length) :
    canonicalIntLayer ws xs scaleQ = reversedIntLayer ws xs scaleQ := by
  unfold canonicalIntLayer reversedIntLayer quantFloor
  rw [ubDotIntList_rev ws xs hlen]

/-- W2 Separation Witness (`verify_unisonbft_z3.py`): Exact integer dot product yields
    `1000 == 1000` across both reduction orders while drifted FP replicas diverge (`1000 != 1001`). -/
theorem p1_w2_exact_int_vs_fp_drift :
    CanonicalDotDeterminismSpec w2AccA w2AccB ∧
    w2AccA = 1000 ∧
    w2AccB = 1000 ∧
    w2FpA = 1000 ∧
    w2FpB = 1001 ∧
    w2FpA ≠ w2FpB :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

end UnisonBftCert.Proofs
