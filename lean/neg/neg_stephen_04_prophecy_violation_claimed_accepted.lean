/-
  Negative Control Stephen-04 (Cross-View Prophecy Violation): Claims view-change nullification
  can discard a slot whose cross-view prophecy is `WillCommit 77`. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_stephen_04_prophecy_violation_claimed_accepted :
    (stephenTransition stephenM04State stephenM04Action).accepted = true := by
  decide
