/-
  Negative Control 05 (P3 / W3): Conflicting `2f + 1` checkpoint quorums (`w3Quorum1`, `w3Quorum2`)
  on tokens `7 != 99` falsely claimed not to trigger `isSlashableEquivocator` on node 0. MUST fail.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_05_p3_w3_conflicting_checkpoints_claimed_no_equivocator :
    isSlashableEquivocator w3Quorum1 w3Quorum2 7 99 ⟨0, by decide⟩ = false := by
  decide
