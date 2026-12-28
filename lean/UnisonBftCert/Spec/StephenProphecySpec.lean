/-
  UnisonBftCert.Spec.StephenProphecySpec — Sequencer-Aided Coordination (SAC) Cross-View Prophecy Spec
  Formalizes `arXiv:2611.23811` ("Stephen: Verifying Sequencer-Aided Coordination Systems with
  Cross-View Prophecy" — Corfu, NOPaxos, LazyLog, SwitchBFT).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  All statement-level types, predicates, transition functions, and concrete witnesses live strictly
  inside Tier-1 `Spec/` so Palomar Kernel #6 (`#trusted_closure`) reports 0 smuggled constants.
-/
import Vendor.ConstellationCoreSingle

namespace UnisonBftCert.Spec

open ConstellationCore.Protocol

/-! ### 1. Core Sequencer-Aided Coordination (SAC) Types -/

/-- Monotonic view number across sequencer epochs / view changes. -/
abbrev ViewId := Nat

/-- Deterministic log slot assigned by the non-durable sequencer. -/
abbrev SlotId := Nat

/-- Deterministic request payload identifier. -/
abbrev PayloadId := Nat

/-- Replication fault model: Byzantine (`SwitchBFT`: `n = 3f + 1, q >= 2f + 1`) or
    Crash-fault (`Corfu` / `NOPaxos`: `n = 2f + 1, q >= f + 1`). -/
inductive FaultModel where
  | Byzantine
  | Crash
  deriving DecidableEq, Repr

/-- Canonical numeric encoding of `FaultModel` (`0 = Byzantine`, `1 = Crash`). -/
def FaultModel.toNat : FaultModel → Nat
  | .Byzantine => 0
  | .Crash => 1

/-- Non-durable sequencer message tagging a request payload with `(view, slot)`. -/
structure SeqMsg where
  view : ViewId
  slot : SlotId
  payload : PayloadId
  deriving DecidableEq, Repr

/-- Replica log slot lifecycle in a sequencer-aided coordination system. -/
inductive SlotState where
  | Empty
  | Tentative (view : ViewId) (payload : PayloadId)
  | Committed (view : ViewId) (payload : PayloadId)
  | Nullified (view : ViewId)
  deriving DecidableEq, Repr

/-- Canonical tag encoding of `SlotState` (`0=Empty, 1=Tentative, 2=Committed, 3=Nullified`). -/
def SlotState.tag : SlotState → Nat
  | .Empty => 0
  | .Tentative _ _ => 1
  | .Committed _ _ => 2
  | .Nullified _ => 3

/-- View number attached to a `SlotState` (`0` for `Empty`). -/
def SlotState.viewOf : SlotState → ViewId
  | .Empty => 0
  | .Tentative v _ => v
  | .Committed v _ => v
  | .Nullified v => v

/-- Payload identifier attached to a `SlotState` (`0` for `Empty`/`Nullified`). -/
def SlotState.payloadOf : SlotState → PayloadId
  | .Empty => 0
  | .Tentative _ p => p
  | .Committed _ p => p
  | .Nullified _ => 0

/-- Bounded replica log indexed by `SlotId`. -/
abbrev ReplicaLog := List SlotState

/-- Constructive 0-indexed slot lookup (`Empty` if out of bounds). -/
def logGet : ReplicaLog → SlotId → SlotState
  | [], _ => .Empty
  | x :: _, 0 => x
  | _ :: xs, s + 1 => logGet xs s

/-- Constructive 0-indexed slot update (no-op if out of bounds). -/
def logSet : ReplicaLog → SlotId → SlotState → ReplicaLog
  | [], _, _ => []
  | _ :: xs, 0, st => st :: xs
  | x :: xs, s + 1, st => x :: logSet xs s st

/-- Length of the contiguous `Committed` prefix starting at slot `0`. -/
def committedPrefixLen : ReplicaLog → Nat
  | [] => 0
  | st :: xs =>
      match st with
      | .Committed _ _ => 1 + committedPrefixLen xs
      | .Empty => 0
      | .Tentative _ _ => 0
      | .Nullified _ => 0

/-! ### 2. Cross-View Prophecy Oracle (`ProphecyMap`) -/

/-- Cross-view prophecy outcome tracking a sequencer-ordered slot across view changes
    until it is either permanently committed with `payload` or permanently nullified. -/
inductive ProphecyOutcome where
  | Undecided
  | WillCommit (payload : PayloadId)
  | WillNullify
  deriving DecidableEq, Repr

/-- Canonical tag encoding of `ProphecyOutcome` (`0=Undecided, 1=WillCommit, 2=WillNullify`). -/
def ProphecyOutcome.tag : ProphecyOutcome → Nat
  | .Undecided => 0
  | .WillCommit _ => 1
  | .WillNullify => 2

/-- Payload attached to `WillCommit` (`0` otherwise). -/
def ProphecyOutcome.payloadOf : ProphecyOutcome → PayloadId
  | .WillCommit p => p
  | _ => 0

/-- Per-slot cross-view future-commit prophecy oracle map. -/
abbrev ProphecyMap := List ProphecyOutcome

/-- Cross-view prophecy peek at `slot` (`Undecided` if out of bounds). -/
def prophecyPeek : ProphecyMap → SlotId → ProphecyOutcome
  | [], _ => .Undecided
  | x :: _, 0 => x
  | _ :: xs, s + 1 => prophecyPeek xs s

/-- Resolve or preserve a cross-view prophecy entry at `slot`. -/
def prophecySet : ProphecyMap → SlotId → ProphecyOutcome → ProphecyMap
  | [], _, _ => []
  | _ :: xs, 0, o => o :: xs
  | x :: xs, s + 1, o => x :: prophecySet xs s o

/-- Decidable check that the cross-view prophecy oracle allows committing `payload` at `slot`. -/
def prophecyAllowsCommit (pm : ProphecyMap) (slot : SlotId) (payload : PayloadId) : Bool :=
  match prophecyPeek pm slot with
  | .WillCommit p => decide (p = payload)
  | .WillNullify => false
  | .Undecided => true

/-- Decidable check that the cross-view prophecy oracle allows nullifying `slot` during view change. -/
def prophecyAllowsNullify (pm : ProphecyMap) (slot : SlotId) : Bool :=
  match prophecyPeek pm slot with
  | .WillCommit _ => false
  | .WillNullify => true
  | .Undecided => true

/-- Normative per-slot consistency between durable replica state and cross-view prophecy. -/
def slotProphecyConsistent (st : SlotState) (po : ProphecyOutcome) : Prop :=
  match st with
  | .Committed _ p => po = .WillCommit p
  | .Nullified _ => po = .WillNullify
  | .Empty => True
  | .Tentative _ _ => True

/-- Decidable boolean mirror of `slotProphecyConsistent`. -/
def slotProphecyConsistentBool (st : SlotState) (po : ProphecyOutcome) : Bool :=
  match st with
  | .Committed _ p => decide (po = .WillCommit p)
  | .Nullified _ => decide (po = .WillNullify)
  | .Empty => true
  | .Tentative _ _ => true

/-- Decidable check that every slot in `log` agrees with `pm`. -/
def prophecyConsistentBool : ReplicaLog → ProphecyMap → Bool
  | [], _ => true
  | st :: sts, [] => slotProphecyConsistentBool st .Undecided && prophecyConsistentBool sts []
  | st :: sts, po :: pos => slotProphecyConsistentBool st po && prophecyConsistentBool sts pos

/-! ### 3. Quorum Intersection Predicates (SwitchBFT Byzantine & Corfu/NOPaxos Crash) -/

/-- SwitchBFT Byzantine quorum predicate: `n = 3f + 1`, `2f + 1 <= q <= n`. -/
def byzQuorumOk (n f q : Nat) : Bool :=
  decide (n = 3 * f + 1) && decide (2 * f + 1 ≤ q) && decide (q ≤ n)

/-- Corfu/NOPaxos crash-fault quorum predicate: `n = 2f + 1`, `f + 1 <= q <= n`. -/
def crashQuorumOk (n f q : Nat) : Bool :=
  decide (n = 2 * f + 1) && decide (f + 1 ≤ q) && decide (q ≤ n)

/-- Fault-model-dispatched quorum admissibility predicate. -/
def stephenQuorumOk (mode : FaultModel) (n f q : Nat) : Bool :=
  match mode with
  | .Byzantine => byzQuorumOk n f q
  | .Crash => crashQuorumOk n f q

/-! ### 4. Replica State, Actions, Reason Codes & Transition System -/

/-- Canonical reason codes emitted by `stephenTransition` (bit-identical across Lean, C11, Python). -/
def stephenReasonOk : Nat := 0
def stephenReasonUnderQuorum : Nat := 1
def stephenReasonStaleView : Nat := 2
def stephenReasonNullifiedIrreversible : Nat := 3
def stephenReasonCommitConflict : Nat := 4
def stephenReasonProphecyViolation : Nat := 5
def stephenReasonInvalidSlot : Nat := 6
def stephenReasonNonMonotoneView : Nat := 7
def stephenReasonSlotNotEmpty : Nat := 8

/-- Complete replica coordination state equipped with its cross-view prophecy map. -/
structure StephenState where
  mode : FaultModel
  n : Nat
  f : Nat
  currentView : ViewId
  log : ReplicaLog
  prophecy : ProphecyMap
  deriving DecidableEq, Repr

/-- Sequencer-aided coordination protocol actions across normal fast-path and view change. -/
inductive StephenAction where
  | seqTentative (msg : SeqMsg)
  | quorumCommit (msg : SeqMsg) (qSize : Nat)
  | viewChangeNullify (nextView : ViewId) (slot : SlotId) (qSize : Nat)
  | viewChangeRecoverCommit (nextView : ViewId) (slot : SlotId) (payload : PayloadId) (qSize : Nat)
  deriving DecidableEq, Repr

/-- Deterministic transition outcome returned by `stephenTransition`. -/
structure StephenOutcome where
  accepted : Bool
  reasonCode : Nat
  nextState : StephenState
  deriving DecidableEq, Repr

/-- Helper constructing a fail-closed rejected outcome preserving `st` verbatim. -/
def stephenReject (st : StephenState) (code : Nat) : StephenOutcome :=
  { accepted := false, reasonCode := code, nextState := st }

/-- Helper constructing an accepted outcome advancing to `st'`. -/
def stephenAccept (st' : StephenState) : StephenOutcome :=
  { accepted := true, reasonCode := stephenReasonOk, nextState := st' }

/-- Normative executable transition function for Stephen sequencer-aided coordination
    with view-change slot-nullification merge and cross-view prophecy peek. -/
def stephenTransition (st : StephenState) (act : StephenAction) : StephenOutcome :=
  match act with
  | .seqTentative msg =>
      if !(decide (msg.slot < st.log.length) && decide (msg.slot < st.prophecy.length)) then
        stephenReject st stephenReasonInvalidSlot
      else if !decide (msg.view = st.currentView) then
        stephenReject st stephenReasonStaleView
      else
        match logGet st.log msg.slot with
        | .Empty =>
            stephenAccept { st with log := logSet st.log msg.slot (.Tentative msg.view msg.payload) }
        | .Nullified _ =>
            stephenReject st stephenReasonNullifiedIrreversible
        | .Committed _ _ =>
            stephenReject st stephenReasonCommitConflict
        | .Tentative _ _ =>
            stephenReject st stephenReasonSlotNotEmpty
  | .quorumCommit msg qSize =>
      if !(decide (msg.slot < st.log.length) && decide (msg.slot < st.prophecy.length)) then
        stephenReject st stephenReasonInvalidSlot
      else if !decide (msg.view = st.currentView) then
        stephenReject st stephenReasonStaleView
      else if !stephenQuorumOk st.mode st.n st.f qSize then
        stephenReject st stephenReasonUnderQuorum
      else
        match logGet st.log msg.slot with
        | .Nullified _ =>
            stephenReject st stephenReasonNullifiedIrreversible
        | .Committed v p =>
            if !decide (p = msg.payload) then
              stephenReject st stephenReasonCommitConflict
            else if !prophecyAllowsCommit st.prophecy msg.slot msg.payload then
              stephenReject st stephenReasonProphecyViolation
            else
              stephenAccept {
                st with
                log := logSet st.log msg.slot (.Committed v p)
                prophecy := prophecySet st.prophecy msg.slot (.WillCommit p)
              }
        | .Empty | .Tentative _ _ =>
            if !prophecyAllowsCommit st.prophecy msg.slot msg.payload then
              stephenReject st stephenReasonProphecyViolation
            else
              stephenAccept {
                st with
                log := logSet st.log msg.slot (.Committed st.currentView msg.payload)
                prophecy := prophecySet st.prophecy msg.slot (.WillCommit msg.payload)
              }
  | .viewChangeNullify nextView slot qSize =>
      if !(decide (slot < st.log.length) && decide (slot < st.prophecy.length)) then
        stephenReject st stephenReasonInvalidSlot
      else if !decide (st.currentView < nextView) then
        stephenReject st stephenReasonNonMonotoneView
      else if !stephenQuorumOk st.mode st.n st.f qSize then
        stephenReject st stephenReasonUnderQuorum
      else
        match logGet st.log slot with
        | .Committed _ _ =>
            stephenReject st stephenReasonCommitConflict
        | .Nullified v =>
            if !prophecyAllowsNullify st.prophecy slot then
              stephenReject st stephenReasonProphecyViolation
            else
              stephenAccept {
                st with
                currentView := nextView
                log := logSet st.log slot (.Nullified v)
                prophecy := prophecySet st.prophecy slot .WillNullify
              }
        | .Empty | .Tentative _ _ =>
            if !prophecyAllowsNullify st.prophecy slot then
              stephenReject st stephenReasonProphecyViolation
            else
              stephenAccept {
                st with
                currentView := nextView
                log := logSet st.log slot (.Nullified nextView)
                prophecy := prophecySet st.prophecy slot .WillNullify
              }
  | .viewChangeRecoverCommit nextView slot payload qSize =>
      if !(decide (slot < st.log.length) && decide (slot < st.prophecy.length)) then
        stephenReject st stephenReasonInvalidSlot
      else if !decide (st.currentView < nextView) then
        stephenReject st stephenReasonNonMonotoneView
      else if !stephenQuorumOk st.mode st.n st.f qSize then
        stephenReject st stephenReasonUnderQuorum
      else
        match logGet st.log slot with
        | .Nullified _ =>
            stephenReject st stephenReasonNullifiedIrreversible
        | .Committed v p =>
            if !decide (p = payload) then
              stephenReject st stephenReasonCommitConflict
            else if !prophecyAllowsCommit st.prophecy slot payload then
              stephenReject st stephenReasonProphecyViolation
            else
              stephenAccept {
                st with
                currentView := nextView
                log := logSet st.log slot (.Committed v p)
                prophecy := prophecySet st.prophecy slot (.WillCommit p)
              }
        | .Empty | .Tentative _ _ =>
            if !prophecyAllowsCommit st.prophecy slot payload then
              stephenReject st stephenReasonProphecyViolation
            else
              stephenAccept {
                st with
                currentView := nextView
                log := logSet st.log slot (.Committed nextView payload)
                prophecy := prophecySet st.prophecy slot (.WillCommit payload)
              }

/-! ### 5. Inductive Invariants & Multi-Step Reachability -/

/-- State-wide cross-view prophecy invariant: every committed or nullified slot in `st.log`
    matches the resolved future outcome in `st.prophecy`. -/
def StephenProphecyInv (st : StephenState) : Prop :=
  ∀ s : SlotId, slotProphecyConsistent (logGet st.log s) (prophecyPeek st.prophecy s)

/-- Single-step relation induced by `stephenTransition`. -/
def StephenStep (s1 s2 : StephenState) : Prop :=
  ∃ act : StephenAction, (stephenTransition s1 act).nextState = s2

/-- Reflexive-transitive reachability across arbitrary view transitions and actions. -/
inductive StephenReachable : StephenState → StephenState → Prop where
  | refl (s : StephenState) : StephenReachable s s
  | step {s1 s2 s3 : StephenState} :
      StephenStep s1 s2 → StephenReachable s2 s3 → StephenReachable s1 s3

/-- Cross-view prophecy agreement specification across two logs bound to a common `ProphecyMap`. -/
def CrossViewProphecyOracleSpec (log1 log2 : ReplicaLog) (pm : ProphecyMap) : Prop :=
  (∀ s, slotProphecyConsistent (logGet log1 s) (prophecyPeek pm s)) →
  (∀ s, slotProphecyConsistent (logGet log2 s) (prophecyPeek pm s)) →
  ∀ (slot : SlotId) (v1 v2 : ViewId) (p1 p2 : PayloadId),
    logGet log1 slot = .Committed v1 p1 →
    logGet log2 slot = .Committed v2 p2 →
    p1 = p2

/-! ### 6. Concrete Non-Vacuity & BugInjection Mutant Witnesses (`m01`–`m04`) -/

/-- Concrete SwitchBFT (`n = 4, f = 1`) initial state for non-vacuity verification. -/
def stephenInitByzState : StephenState :=
  { mode := .Byzantine
    n := 4
    f := 1
    currentView := 1
    log := [.Empty, .Empty, .Empty, .Empty]
    prophecy := [.Undecided, .Undecided, .Undecided, .Undecided] }

/-- Concrete Corfu/NOPaxos (`n = 3, f = 1`) initial state for non-vacuity verification. -/
def stephenInitCrashState : StephenState :=
  { mode := .Crash
    n := 3
    f := 1
    currentView := 1
    log := [.Empty, .Empty, .Empty, .Empty]
    prophecy := [.Undecided, .Undecided, .Undecided, .Undecided] }

/-- Multi-step concrete SwitchBFT trace: tentative -> commit slot 0 -> view-change nullify slot 1
    -> cross-view recovery commit slot 2. -/
def stephenNonVacStep1 : StephenOutcome :=
  stephenTransition stephenInitByzState (.seqTentative ⟨1, 0, 42⟩)

def stephenNonVacStep2 : StephenOutcome :=
  stephenTransition stephenNonVacStep1.nextState (.quorumCommit ⟨1, 0, 42⟩ 3)

def stephenNonVacStep3 : StephenOutcome :=
  stephenTransition stephenNonVacStep2.nextState (.viewChangeNullify 2 1 3)

def stephenNonVacStep4 : StephenOutcome :=
  stephenTransition stephenNonVacStep3.nextState (.viewChangeRecoverCommit 3 2 77 3)

/-- Concrete Corfu/NOPaxos crash-mode step committing slot 0 with `q = 2 = f + 1`. -/
def stephenNonVacCrashStep : StephenOutcome :=
  stephenTransition stephenInitCrashState (.quorumCommit ⟨1, 0, 108⟩ 2)

/-- Mutant `m01` witness: under-quorum (`q = 2 < 2f + 1 = 3` in `n = 4, f = 1`) view-change merge. -/
def stephenM01State : StephenState := stephenInitByzState
def stephenM01Action : StephenAction := .viewChangeNullify 2 1 2

/-- Mutant `m01` buggy quorum check (`q >= f + 1` instead of `2f + 1` in Byzantine mode). -/
def stephenM01BuggyQuorumOk (n f q : Nat) : Bool :=
  decide (n = 3 * f + 1) && decide (f + 1 ≤ q) && decide (q ≤ n)

/-- Mutant `m02` witness: slot 1 is already `Nullified 1`, attacker tries to commit payload `99`. -/
def stephenM02State : StephenState :=
  { mode := .Byzantine
    n := 4
    f := 1
    currentView := 2
    log := [.Committed 1 42, .Nullified 1, .Empty, .Empty]
    prophecy := [.WillCommit 42, .WillNullify, .Undecided, .Undecided] }

def stephenM02Action : StephenAction := .quorumCommit ⟨2, 1, 99⟩ 3

/-- Mutant `m02` buggy state produced by overwriting a `Nullified` slot with `Committed`. -/
def stephenM02BuggyLog : ReplicaLog :=
  logSet stephenM02State.log 1 (.Committed 2 99)

/-- Mutant `m03` witness: stale sequencer message from view `0 < currentView = 2`. -/
def stephenM03State : StephenState :=
  { mode := .Byzantine
    n := 4
    f := 1
    currentView := 2
    log := [.Empty, .Empty, .Empty, .Empty]
    prophecy := [.Undecided, .Undecided, .Undecided, .Undecided] }

def stephenM03Action : StephenAction := .seqTentative ⟨0, 0, 55⟩

/-- Mutant `m03` buggy view check (`msg.view <= currentView` instead of `=`). -/
def stephenM03BuggyViewOk (msgView curView : ViewId) : Bool :=
  decide (msgView ≤ curView)

/-- Mutant `m04` witness: slot 0 is `Tentative 1 77` with cross-view prophecy `WillCommit 77`;
    view-change nullification attempts to drop the committed request. -/
def stephenM04State : StephenState :=
  { mode := .Crash
    n := 3
    f := 1
    currentView := 1
    log := [.Tentative 1 77, .Empty, .Empty, .Empty]
    prophecy := [.WillCommit 77, .Undecided, .Undecided, .Undecided] }

def stephenM04Action : StephenAction := .viewChangeNullify 2 0 2

/-- Mutant `m04` buggy state produced by skipping the cross-view prophecy check during view change. -/
def stephenM04BuggyLog : ReplicaLog :=
  logSet stephenM04State.log 0 (.Nullified 2)

end UnisonBftCert.Spec
