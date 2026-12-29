/-
  EmitStephenVectors — Deterministic Pure-Init Lean 4.37.0 Golden-Vector Generator (`arXiv:2611.23811`)
  Emits 64 balanced exact Stephen cross-view prophecy vectors (32 accept + 32 reject across 8 families):
    1. fast_path_seq_tentative        (8 accept: SwitchBFT & Corfu/NOPaxos normal sequencer ordering)
    2. fast_path_quorum_commit        (8 accept: fast-path Byzantine & crash quorum commits + idempotence)
    3. view_change_gap_nullification  (8 accept: dropped sequencer gap nullification across view change)
    4. cross_view_recovery_agreement  (8 accept: cross-view recovery commit honoring prophecy map)
    5. reject_under_quorum            (8 reject: Byzantine q < 2f+1, Crash q < f+1, bad cluster -> m01)
    6. reject_nullified_overwrite     (8 reject: attempts to overwrite Nullified slots -> m02)
    7. reject_stale_view_non_monotone (8 reject: stale/future sequencer views & view rollback -> m03)
    8. reject_prophecy_or_conflict    (8 reject: cross-view prophecy violation & commit conflict -> m04)

  CLI: `lake exe emit_golden_vectors --stephen --stdout` or writes `../artifacts/stephen_prophecy_golden_vectors.json`.
-/
import UnisonBftCert

namespace UnisonBftCert.EmitStephenVectors

open ConstellationCore.WireJson
open UnisonBftCert.Spec

private def spPad3 (n : Nat) : String :=
  if n < 10 then "00" ++ toString n
  else if n < 100 then "0" ++ toString n
  else toString n

private def spFmtSlot (st : SlotState) : String :=
  jObj [
    jField "state" (jNat st.tag),
    jField "view" (jNat st.viewOf),
    jField "payload" (jNat st.payloadOf)
  ]

private def spFmtProphecy (po : ProphecyOutcome) : String :=
  jObj [
    jField "kind" (jNat po.tag),
    jField "payload" (jNat po.payloadOf)
  ]

private def spActionKind : StephenAction → Nat
  | .seqTentative _ => 0
  | .quorumCommit _ _ => 1
  | .viewChangeNullify _ _ _ => 2
  | .viewChangeRecoverCommit _ _ _ _ => 3

private def spActionView : StephenAction → Nat
  | .seqTentative m => m.view
  | .quorumCommit m _ => m.view
  | .viewChangeNullify v _ _ => v
  | .viewChangeRecoverCommit v _ _ _ => v

private def spActionSlot : StephenAction → Nat
  | .seqTentative m => m.slot
  | .quorumCommit m _ => m.slot
  | .viewChangeNullify _ s _ => s
  | .viewChangeRecoverCommit _ s _ _ => s

private def spActionPayload : StephenAction → Nat
  | .seqTentative m => m.payload
  | .quorumCommit m _ => m.payload
  | .viewChangeNullify _ _ _ => 0
  | .viewChangeRecoverCommit _ _ p _ => p

private def spActionQSize : StephenAction → Nat
  | .seqTentative _ => 0
  | .quorumCommit _ q => q
  | .viewChangeNullify _ _ q => q
  | .viewChangeRecoverCommit _ _ _ q => q

private def spActionQuorumOk (st : StephenState) (act : StephenAction) : Bool :=
  match act with
  | .seqTentative _ => true
  | .quorumCommit _ q => stephenQuorumOk st.mode st.n st.f q
  | .viewChangeNullify _ _ q => stephenQuorumOk st.mode st.n st.f q
  | .viewChangeRecoverCommit _ _ _ q => stephenQuorumOk st.mode st.n st.f q

private def spFmtAction (act : StephenAction) : String :=
  jObj [
    jField "kind" (jNat (spActionKind act)),
    jField "view" (jNat (spActionView act)),
    jField "slot" (jNat (spActionSlot act)),
    jField "payload" (jNat (spActionPayload act)),
    jField "q_size" (jNat (spActionQSize act))
  ]

private def spVecRow (idx : Nat) (family : String) (st : StephenState) (act : StephenAction) : String :=
  let res := stephenTransition st act
  let nxt := res.nextState
  let inp := jObj [
    jField "mode" (jNat st.mode.toNat),
    jField "n" (jNat st.n),
    jField "f" (jNat st.f),
    jField "current_view" (jNat st.currentView),
    jField "log" (jArr (st.log.map spFmtSlot)),
    jField "prophecy" (jArr (st.prophecy.map spFmtProphecy)),
    jField "action" (spFmtAction act)
  ]
  let exp := jObj [
    jField "accepted" (jBool res.accepted),
    jField "reason_code" (jNat res.reasonCode),
    jField "next_view" (jNat nxt.currentView),
    jField "next_log" (jArr (nxt.log.map spFmtSlot)),
    jField "next_prophecy" (jArr (nxt.prophecy.map spFmtProphecy)),
    jField "committed_prefix_len" (jNat (committedPrefixLen nxt.log)),
    jField "prophecy_consistent" (jBool (prophecyConsistentBool nxt.log nxt.prophecy)),
    jField "quorum_ok" (jBool (spActionQuorumOk st act))
  ]
  "  " ++ jObj [
    jField "id" (jStr ("sp_" ++ spPad3 idx)),
    jField "family" (jStr family),
    jField "input" inp,
    jField "expected" exp
  ]

private def mkSt (mode : FaultModel) (n f v : Nat) (log : ReplicaLog) (pm : ProphecyMap) : StephenState :=
  { mode := mode, n := n, f := f, currentView := v, log := log, prophecy := pm }

private def u4 : ProphecyMap := [.Undecided, .Undecided, .Undecided, .Undecided]
private def e4 : ReplicaLog := [.Empty, .Empty, .Empty, .Empty]

/-! ### Family 1: Fast-Path Sequencer Tentative (8 Accept) -/
private def spFam1 : List (StephenState × StephenAction) := [
  (mkSt .Byzantine 4 1 1 e4 u4, .seqTentative ⟨1, 0, 42⟩),
  (mkSt .Byzantine 4 1 1 [.Committed 1 10, .Empty, .Empty, .Empty] [.WillCommit 10, .Undecided, .Undecided, .Undecided], .seqTentative ⟨1, 1, 20⟩),
  (mkSt .Byzantine 7 2 3 [.Committed 1 10, .Nullified 2, .Empty, .Empty] [.WillCommit 10, .WillNullify, .Undecided, .Undecided], .seqTentative ⟨3, 2, 300⟩),
  (mkSt .Byzantine 10 3 5 [.Committed 1 7, .Committed 2 8, .Committed 3 9, .Empty] [.WillCommit 7, .WillCommit 8, .WillCommit 9, .Undecided], .seqTentative ⟨5, 3, 999⟩),
  (mkSt .Crash 3 1 1 e4 u4, .seqTentative ⟨1, 0, 101⟩),
  (mkSt .Crash 5 2 2 [.Tentative 2 11, .Empty, .Empty, .Empty] [.Undecided, .WillCommit 22, .Undecided, .Undecided], .seqTentative ⟨2, 1, 22⟩),
  (mkSt .Crash 7 3 4 [.Nullified 1, .Nullified 2, .Empty, .Empty] [.WillNullify, .WillNullify, .Undecided, .Undecided], .seqTentative ⟨4, 2, 777⟩),
  (mkSt .Crash 3 1 0 e4 [.WillNullify, .Undecided, .Undecided, .Undecided], .seqTentative ⟨0, 0, 5⟩)
]

/-! ### Family 2: Fast-Path Quorum Commit (8 Accept) -/
private def spFam2 : List (StephenState × StephenAction) := [
  (mkSt .Byzantine 4 1 1 [.Tentative 1 42, .Empty, .Empty, .Empty] u4, .quorumCommit ⟨1, 0, 42⟩ 3),
  (mkSt .Byzantine 4 1 1 e4 [.WillCommit 88, .Undecided, .Undecided, .Undecided], .quorumCommit ⟨1, 0, 88⟩ 4),
  (mkSt .Byzantine 7 2 2 [.Committed 1 10, .Tentative 2 25, .Empty, .Empty] [.WillCommit 10, .Undecided, .Undecided, .Undecided], .quorumCommit ⟨2, 1, 25⟩ 5),
  (mkSt .Byzantine 10 3 4 [.Committed 1 1, .Committed 2 2, .Tentative 4 3, .Empty] [.WillCommit 1, .WillCommit 2, .WillCommit 3, .Undecided], .quorumCommit ⟨4, 2, 3⟩ 7),
  (mkSt .Byzantine 4 1 2 [.Committed 1 42, .Empty, .Empty, .Empty] [.WillCommit 42, .Undecided, .Undecided, .Undecided], .quorumCommit ⟨2, 0, 42⟩ 3),
  (mkSt .Crash 3 1 1 [.Tentative 1 108, .Empty, .Empty, .Empty] u4, .quorumCommit ⟨1, 0, 108⟩ 2),
  (mkSt .Crash 5 2 3 [.Committed 1 11, .Empty, .Empty, .Empty] [.WillCommit 11, .WillCommit 22, .Undecided, .Undecided], .quorumCommit ⟨3, 1, 22⟩ 3),
  (mkSt .Crash 7 3 6 [.Committed 2 9, .Committed 3 8, .Committed 4 7, .Tentative 6 6] [.WillCommit 9, .WillCommit 8, .WillCommit 7, .Undecided], .quorumCommit ⟨6, 3, 6⟩ 4)
]

/-! ### Family 3: View-Change Gap Nullification (8 Accept) -/
private def spFam3 : List (StephenState × StephenAction) := [
  (mkSt .Byzantine 4 1 1 [.Committed 1 42, .Empty, .Empty, .Empty] [.WillCommit 42, .Undecided, .Undecided, .Undecided], .viewChangeNullify 2 1 3),
  (mkSt .Byzantine 4 1 1 [.Committed 1 42, .Tentative 1 99, .Empty, .Empty] [.WillCommit 42, .Undecided, .Undecided, .Undecided], .viewChangeNullify 2 1 4),
  (mkSt .Byzantine 7 2 2 [.Committed 1 5, .Nullified 2, .Empty, .Empty] [.WillCommit 5, .WillNullify, .Undecided, .Undecided], .viewChangeNullify 3 1 5),
  (mkSt .Byzantine 10 3 3 [.Empty, .Tentative 3 15, .Empty, .Empty] [.WillNullify, .Undecided, .Undecided, .Undecided], .viewChangeNullify 4 0 8),
  (mkSt .Crash 3 1 1 [.Committed 1 10, .Empty, .Empty, .Empty] [.WillCommit 10, .Undecided, .Undecided, .Undecided], .viewChangeNullify 2 1 2),
  (mkSt .Crash 5 2 2 [.Tentative 2 55, .Empty, .Empty, .Empty] [.WillNullify, .Undecided, .Undecided, .Undecided], .viewChangeNullify 5 0 3),
  (mkSt .Crash 7 3 4 [.Committed 1 1, .Committed 2 2, .Tentative 4 3, .Empty] [.WillCommit 1, .WillCommit 2, .Undecided, .Undecided], .viewChangeNullify 5 2 5),
  (mkSt .Crash 3 1 0 [.Nullified 0, .Empty, .Empty, .Empty] [.WillNullify, .Undecided, .Undecided, .Undecided], .viewChangeNullify 1 0 3)
]

/-! ### Family 4: Cross-View Recovery Agreement (8 Accept) -/
private def spFam4 : List (StephenState × StephenAction) := [
  (mkSt .Byzantine 4 1 2 [.Committed 1 42, .Nullified 2, .Empty, .Empty] [.WillCommit 42, .WillNullify, .Undecided, .Undecided], .viewChangeRecoverCommit 3 2 77 3),
  (mkSt .Byzantine 4 1 1 [.Tentative 1 50, .Empty, .Empty, .Empty] [.WillCommit 50, .Undecided, .Undecided, .Undecided], .viewChangeRecoverCommit 2 0 50 3),
  (mkSt .Byzantine 7 2 2 [.Committed 1 12, .Empty, .Empty, .Empty] [.WillCommit 12, .WillCommit 34, .Undecided, .Undecided], .viewChangeRecoverCommit 3 1 34 6),
  (mkSt .Byzantine 10 3 4 [.Committed 2 90, .Empty, .Empty, .Empty] [.WillCommit 90, .Undecided, .Undecided, .Undecided], .viewChangeRecoverCommit 7 0 90 7),
  (mkSt .Crash 3 1 1 [.Tentative 1 64, .Empty, .Empty, .Empty] [.WillCommit 64, .Undecided, .Undecided, .Undecided], .viewChangeRecoverCommit 2 0 64 2),
  (mkSt .Crash 5 2 2 [.Committed 1 7, .Empty, .Empty, .Empty] [.WillCommit 7, .WillCommit 8, .Undecided, .Undecided], .viewChangeRecoverCommit 4 1 8 3),
  (mkSt .Crash 7 3 3 [.Committed 1 1, .Nullified 2, .Tentative 3 9, .Empty] [.WillCommit 1, .WillNullify, .WillCommit 9, .Undecided], .viewChangeRecoverCommit 5 2 9 4),
  (mkSt .Crash 3 1 5 [.Committed 1 10, .Committed 2 20, .Committed 3 30, .Empty] [.WillCommit 10, .WillCommit 20, .WillCommit 30, .WillCommit 40], .viewChangeRecoverCommit 6 3 40 3)
]

/-! ### Family 5: Under-Quorum Rejections (8 Reject — Catches Mutant m01) -/
private def spFam5 : List (StephenState × StephenAction) := [
  (stephenM01State, stephenM01Action),
  (mkSt .Byzantine 4 1 1 e4 u4, .quorumCommit ⟨1, 0, 42⟩ 2),
  (mkSt .Byzantine 7 2 2 e4 u4, .viewChangeNullify 3 0 4),
  (mkSt .Byzantine 10 3 2 e4 u4, .viewChangeRecoverCommit 3 0 19 6),
  (mkSt .Byzantine 4 1 1 e4 u4, .viewChangeNullify 2 0 5),
  (mkSt .Crash 3 1 1 e4 u4, .viewChangeNullify 2 0 1),
  (mkSt .Crash 5 2 1 e4 u4, .quorumCommit ⟨1, 0, 55⟩ 2),
  (mkSt .Crash 4 2 1 e4 u4, .viewChangeRecoverCommit 2 0 99 3)
]

/-! ### Family 6: Nullified Slot Overwrite Rejections (8 Reject — Catches Mutant m02) -/
private def spFam6 : List (StephenState × StephenAction) := [
  (stephenM02State, stephenM02Action),
  (mkSt .Byzantine 4 1 2 [.Nullified 1, .Empty, .Empty, .Empty] [.WillNullify, .Undecided, .Undecided, .Undecided], .seqTentative ⟨2, 0, 11⟩),
  (mkSt .Byzantine 4 1 2 [.Nullified 1, .Empty, .Empty, .Empty] [.WillNullify, .Undecided, .Undecided, .Undecided], .viewChangeRecoverCommit 3 0 11 3),
  (mkSt .Byzantine 7 2 3 [.Committed 1 5, .Nullified 2, .Empty, .Empty] [.WillCommit 5, .WillNullify, .Undecided, .Undecided], .quorumCommit ⟨3, 1, 88⟩ 5),
  (mkSt .Crash 3 1 2 [.Nullified 1, .Empty, .Empty, .Empty] [.WillNullify, .Undecided, .Undecided, .Undecided], .quorumCommit ⟨2, 0, 77⟩ 2),
  (mkSt .Crash 5 2 3 [.Committed 1 1, .Committed 2 2, .Nullified 3, .Empty] [.WillCommit 1, .WillCommit 2, .WillNullify, .Undecided], .viewChangeRecoverCommit 4 2 33 3),
  (mkSt .Crash 7 3 4 [.Empty, .Empty, .Empty, .Nullified 2] [.Undecided, .Undecided, .Undecided, .WillNullify], .seqTentative ⟨4, 3, 999⟩),
  (mkSt .Byzantine 10 3 5 [.Nullified 1, .Nullified 2, .Nullified 3, .Empty] [.WillNullify, .WillNullify, .WillNullify, .Undecided], .quorumCommit ⟨5, 2, 123⟩ 7)
]

/-! ### Family 7: Stale-View Sequencer & Non-Monotone View Rejections (8 Reject — Catches Mutant m03) -/
private def spFam7 : List (StephenState × StephenAction) := [
  (stephenM03State, stephenM03Action),
  (mkSt .Byzantine 4 1 3 e4 u4, .quorumCommit ⟨1, 0, 42⟩ 3),
  (mkSt .Byzantine 7 2 4 e4 u4, .seqTentative ⟨3, 1, 77⟩),
  (mkSt .Crash 3 1 2 e4 u4, .quorumCommit ⟨0, 0, 15⟩ 2),
  (mkSt .Crash 5 2 5 e4 u4, .seqTentative ⟨6, 0, 99⟩),
  (mkSt .Byzantine 4 1 2 e4 u4, .viewChangeNullify 2 0 3),
  (mkSt .Byzantine 4 1 3 e4 u4, .viewChangeNullify 1 0 3),
  (mkSt .Crash 3 1 4 e4 u4, .viewChangeRecoverCommit 4 0 55 2)
]

/-! ### Family 8: Cross-View Prophecy Violation & Commit Conflict Rejections (8 Reject — Catches Mutant m04) -/
private def spFam8 : List (StephenState × StephenAction) := [
  (stephenM04State, stephenM04Action),
  (mkSt .Byzantine 4 1 1 [.Empty, .Empty, .Empty, .Empty] [.WillCommit 42, .Undecided, .Undecided, .Undecided], .viewChangeNullify 2 0 3),
  (mkSt .Byzantine 4 1 1 [.Tentative 1 42, .Empty, .Empty, .Empty] [.WillCommit 99, .Undecided, .Undecided, .Undecided], .quorumCommit ⟨1, 0, 42⟩ 3),
  (mkSt .Byzantine 7 2 2 [.Empty, .Empty, .Empty, .Empty] [.WillNullify, .Undecided, .Undecided, .Undecided], .quorumCommit ⟨2, 0, 10⟩ 5),
  (mkSt .Crash 3 1 1 [.Tentative 1 8, .Empty, .Empty, .Empty] [.WillNullify, .Undecided, .Undecided, .Undecided], .viewChangeRecoverCommit 2 0 8 2),
  (mkSt .Crash 5 2 2 [.Empty, .Empty, .Empty, .Empty] [.WillCommit 100, .Undecided, .Undecided, .Undecided], .viewChangeRecoverCommit 3 0 200 3),
  (mkSt .Byzantine 4 1 1 [.Committed 1 42, .Empty, .Empty, .Empty] [.WillCommit 42, .Undecided, .Undecided, .Undecided], .quorumCommit ⟨1, 0, 99⟩ 3),
  (mkSt .Crash 3 1 1 [.Committed 1 42, .Empty, .Empty, .Empty] [.WillCommit 42, .Undecided, .Undecided, .Undecided], .viewChangeNullify 2 0 2)
]

private def emitFamily (offset : Nat) (family : String) (cases : List (StephenState × StephenAction)) : List String :=
  (List.range cases.length).zip cases |>.map fun (i, (st, act)) =>
    spVecRow (offset + i + 1) family st act

private def allStephenVectors : List String :=
  emitFamily 0 "fast_path_seq_tentative" spFam1 ++
  emitFamily 8 "fast_path_quorum_commit" spFam2 ++
  emitFamily 16 "view_change_gap_nullification" spFam3 ++
  emitFamily 24 "cross_view_recovery_agreement" spFam4 ++
  emitFamily 32 "reject_under_quorum" spFam5 ++
  emitFamily 40 "reject_nullified_overwrite" spFam6 ++
  emitFamily 48 "reject_stale_view_non_monotone" spFam7 ++
  emitFamily 56 "reject_prophecy_or_conflict" spFam8

private def renderStephenJson : String :=
  "{\n" ++
  "  \"schema_version\": \"unisonbftcert.stephen_prophecy_golden_vectors.v1\",\n" ++
  "  \"paper_ref\": \"arXiv:2611.23811\",\n" ++
  "  \"source\": \"lean/EmitStephenVectors.lean\",\n" ++
  "  \"total_vectors\": " ++ toString allStephenVectors.length ++ ",\n" ++
  "  \"accept_vectors\": 32,\n" ++
  "  \"reject_vectors\": 32,\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" allStephenVectors ++ "\n" ++
  "  ]\n" ++
  "}\n"

def emitMain (args : List String) : IO Unit := do
  let toStdout := args.any (fun a => a == "--stdout")
  if toStdout then
    IO.print renderStephenJson
  else
    IO.FS.writeFile "../artifacts/stephen_prophecy_golden_vectors.json" renderStephenJson
    IO.println ("Wrote ../artifacts/stephen_prophecy_golden_vectors.json (" ++ toString allStephenVectors.length ++ " vectors)")

end UnisonBftCert.EmitStephenVectors
