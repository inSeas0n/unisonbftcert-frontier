/-
  Negative Control 04 (P3 / UB06): Two disjoint sub-quorums (`|qA| = |qB| = 2 < 2f + 1` in
  `n = 4, f = 1`) falsely claimed to intersect in >= `f + 1 = 2` nodes. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

private def subQ1 : Fin 4 → Bool :=
  fun i => decide (i.val < 2)

private def subQ2 : Fin 4 → Bool :=
  fun i => decide (2 ≤ i.val)

theorem neg_04_p3_subquorum_intersection_claimed_ge_f_plus_1 :
    1 + 1 ≤ quorumIntersectionCount subQ1 subQ2 := by
  unfold quorumIntersectionCount quorumIntersectionSet
  decide
