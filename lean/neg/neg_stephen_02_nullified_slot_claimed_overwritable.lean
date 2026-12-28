/-
  Negative Control Stephen-02 (Nullified Slot Overwrite): Claims a `Nullified 1` slot can be
  retroactively overwritten by `quorumCommit` in view 2. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_stephen_02_nullified_slot_claimed_overwritable :
    (stephenTransition stephenM02State stephenM02Action).accepted = true := by
  decide
