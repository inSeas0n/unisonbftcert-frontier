/-
  Negative Control 02 (P2 / W1): Sub-threshold `|C| = f = 2` all-Byzantine certificate
  (`w1SubCert`) falsely claimed to contain >= 1 honest signer. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_02_p2_w1_subthreshold_f_claimed_honest :
    1 ≤ honestSignersInCert w1Byz w1SubCert := by
  unfold honestSignersInCert
  decide
