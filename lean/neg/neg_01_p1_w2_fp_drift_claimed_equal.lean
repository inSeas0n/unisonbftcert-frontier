/-
  Negative Control 01 (P1 / W2): Drifted FP replica scores (`w2FpA = 1000`, `w2FpB = 1001`)
  falsely claimed to satisfy `CanonicalDotDeterminismSpec`. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_01_p1_w2_fp_drift_claimed_equal :
    CanonicalDotDeterminismSpec w2FpA w2FpB := by
  unfold CanonicalDotDeterminismSpec
  decide
