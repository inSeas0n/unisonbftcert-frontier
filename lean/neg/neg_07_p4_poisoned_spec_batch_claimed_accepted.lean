/-
  Negative Control 07 (P4 / RT4): Single-token poisoned speculative batch `[7, 99, 12]`
  against canonical `[7, 8, 12]` falsely claimed accepted by `verifySpecBatch`. MUST fail.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_07_p4_poisoned_spec_batch_claimed_accepted :
    verifySpecBatch [7, 99, 12] [7, 8, 12] = true := by
  decide
