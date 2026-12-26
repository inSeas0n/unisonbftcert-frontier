/-
  Negative Control 03 (P2 / UB05): Excess Byzantine faults (`|B| = 2 > f = 1` in `n = 4`)
  falsely claimed to preserve >= `2f + 1 = 3` honest providers. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

private def excessByz4 : Fin 4 → Bool :=
  fun i => decide (i.val < 2)

theorem neg_03_p2_liveness_breach_excess_byzantine :
    2 * 1 + 1 ≤ totalHonestNodes excessByz4 := by
  unfold totalHonestNodes
  decide
