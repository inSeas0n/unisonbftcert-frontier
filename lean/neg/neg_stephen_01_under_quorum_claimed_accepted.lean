/-
  Negative Control Stephen-01 (Under-Quorum View-Change Merge): Claims Byzantine `n = 4, f = 1`
  view-change nullification with `q = 2 < 2f + 1 = 3` is accepted. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_stephen_01_under_quorum_claimed_accepted :
    (stephenTransition stephenM01State stephenM01Action).accepted = true := by
  decide
