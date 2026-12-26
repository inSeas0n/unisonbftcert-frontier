/-
  Negative Control 06 (P4 / UB08): Highest-ID tie-break index `2` on tied integer logits
  `[50, 10, 50]` falsely claimed to equal canonical lowest-ID `argmaxLR`. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_06_p4_argmax_highest_id_tie_claimed_canonical :
    (argmaxLR 50 [10, 50]).1 = 2 := by
  decide
