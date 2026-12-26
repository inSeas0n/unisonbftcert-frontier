/-
  Negative Control 08 (P5 / UB10): Zero integer margin (`sBest = 42, sRunner = 42`)
  falsely claimed drift-flip-free (`integerArgmaxFlip 42 42 = false`). MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_08_p5_zero_margin_claimed_strict_drift_free :
    integerArgmaxFlip 42 42 = false := by
  decide
