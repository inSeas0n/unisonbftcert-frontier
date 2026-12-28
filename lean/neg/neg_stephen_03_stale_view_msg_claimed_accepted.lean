/-
  Negative Control Stephen-03 (Stale-View Sequencer Message): Claims a stale sequencer message
  from view `0 < currentView = 2` is accepted. MUST fail with rc = 1.
-/
import UnisonBftCert

open UnisonBftCert.Spec

theorem neg_stephen_03_stale_view_msg_claimed_accepted :
    (stephenTransition stephenM03State stephenM03Action).accepted = true := by
  decide
