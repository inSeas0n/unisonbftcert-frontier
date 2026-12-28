/-
  UnisonBftCert.Proofs.StephenProphecyProofs — Machine-Checked Cross-View Prophecy Proofs
  Formalizes `arXiv:2611.23811` (*Stephen: Verifying Sequencer-Aided Coordination Systems with
  Cross-View Prophecy* — Corfu, NOPaxos, LazyLog, SwitchBFT).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Axiom ceiling: strictly <= {propext}. Zero statement constants smuggled outside Tier-1 `Spec/`.
-/
import UnisonBftCert.Spec.StephenProphecySpec
import UnisonBftCert.Core

namespace UnisonBftCert.Proofs

open ConstellationCore.Protocol
open ConstellationCore.CertComb
open UnisonBftCert.Core
open UnisonBftCert.Spec

/-! ### Private Constructive List, Prophecy & Unified Step Lemmas (Proof-Body Only) -/

private theorem logGet_logSet_self :
    ∀ (log : ReplicaLog) (s : SlotId) (st : SlotState),
      s < log.length → logGet (logSet log s st) s = st
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, s + 1, st, h => logGet_logSet_self xs s st (Nat.lt_of_succ_lt_succ h)

private theorem logGet_logSet_ne :
    ∀ (log : ReplicaLog) (s t : SlotId) (st : SlotState),
      s ≠ t → logGet (logSet log s st) t = logGet log t
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => False.elim (hne rfl)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, s + 1, t + 1, st, hne =>
      logGet_logSet_ne xs s t st (fun h => hne (congrArg Nat.succ h))

private theorem prophecyPeek_prophecySet_self :
    ∀ (pm : ProphecyMap) (s : SlotId) (o : ProphecyOutcome),
      s < pm.length → prophecyPeek (prophecySet pm s o) s = o
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, s + 1, o, h => prophecyPeek_prophecySet_self xs s o (Nat.lt_of_succ_lt_succ h)

private theorem prophecyPeek_prophecySet_ne :
    ∀ (pm : ProphecyMap) (s t : SlotId) (o : ProphecyOutcome),
      s ≠ t → prophecyPeek (prophecySet pm s o) t = prophecyPeek pm t
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => False.elim (hne rfl)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, s + 1, t + 1, o, hne =>
      prophecyPeek_prophecySet_ne xs s t o (fun h => hne (congrArg Nat.succ h))

private theorem committedPrefixLen_mono_of_preserved :
    ∀ (log1 log2 : ReplicaLog),
      (∀ (s : SlotId) (v : ViewId) (p : PayloadId),
        logGet log1 s = .Committed v p → ∃ v', logGet log2 s = .Committed v' p) →
      committedPrefixLen log1 ≤ committedPrefixLen log2
  | [], _, _ => Nat.zero_le _
  | st :: xs, log2, hpres => by
      cases st with
      | Empty => exact Nat.zero_le _
      | Tentative _ _ => exact Nat.zero_le _
      | Nullified _ => exact Nat.zero_le _
      | Committed v p =>
          cases log2 with
          | nil =>
              match hpres 0 v p rfl with
              | ⟨_, hnil⟩ => exact False.elim (SlotState.noConfusion hnil)
          | cons y ys =>
              match hpres 0 v p rfl with
              | ⟨v', hy⟩ =>
                  have hy' : y = .Committed v' p := hy
                  rw [hy']
                  show 1 + committedPrefixLen xs ≤ 1 + committedPrefixLen ys
                  exact Nat.add_le_add_left
                    (committedPrefixLen_mono_of_preserved xs ys (fun s w q hs => hpres (s + 1) w q hs)) 1

/-- Bundle of all 6 per-step preservation invariants for any outcome `res` from state `st`. -/
private def StepInvariants (st : StephenState) (res : StephenOutcome) : Prop :=
  st.currentView ≤ res.nextState.currentView ∧
  (res.accepted = false → res.nextState = st) ∧
  (∀ s v0, logGet st.log s = .Nullified v0 → logGet res.nextState.log s = .Nullified v0) ∧
  (∀ s v0 p0, logGet st.log s = .Committed v0 p0 → ∃ v1, logGet res.nextState.log s = .Committed v1 p0) ∧
  (∀ s p, prophecyPeek st.prophecy s = .WillCommit p →
    prophecyPeek res.nextState.prophecy s = .WillCommit p) ∧
  (StephenProphecyInv st → StephenProphecyInv res.nextState)

private theorem stepInvariants_reject (st : StephenState) (code : Nat) :
    StepInvariants st (stephenReject st code) :=
  ⟨Nat.le_refl _,
   fun _ => rfl,
   fun _ _ h => h,
   fun _ v0 _ h => ⟨v0, h⟩,
   fun _ _ h => h,
   fun h => h⟩

private theorem stepInvariants_accept_tentative (st : StephenState) (msg : SeqMsg)
    (hlogLt : msg.slot < st.log.length) (hempty : logGet st.log msg.slot = .Empty) :
    StepInvariants st (stephenAccept { st with log := logSet st.log msg.slot (.Tentative msg.view msg.payload) }) := by
  refine ⟨Nat.le_refl _, fun h => False.elim (Bool.noConfusion h), ?_, ?_, fun _ _ h => h, ?_⟩
  · intro s v0 hnull
    have hne : msg.slot ≠ s := fun heq => by
      rw [heq, hnull] at hempty; exact SlotState.noConfusion hempty
    show logGet (logSet st.log msg.slot (.Tentative msg.view msg.payload)) s = .Nullified v0
    rw [logGet_logSet_ne _ _ _ _ hne, hnull]
  · intro s v0 p0 hcomm
    have hne : msg.slot ≠ s := fun heq => by
      rw [heq, hcomm] at hempty; exact SlotState.noConfusion hempty
    refine ⟨v0, ?_⟩
    show logGet (logSet st.log msg.slot (.Tentative msg.view msg.payload)) s = .Committed v0 p0
    rw [logGet_logSet_ne _ _ _ _ hne, hcomm]
  · intro hinv s
    cases heq : decide (msg.slot = s) with
    | true =>
        have hEq : msg.slot = s := of_decide_eq_true heq
        subst hEq
        show slotProphecyConsistent (logGet (logSet st.log msg.slot (.Tentative msg.view msg.payload)) msg.slot)
          (prophecyPeek st.prophecy msg.slot)
        rw [logGet_logSet_self _ _ _ hlogLt]
        exact trivial
    | false =>
        have hne : msg.slot ≠ s := of_decide_eq_false heq
        show slotProphecyConsistent (logGet (logSet st.log msg.slot (.Tentative msg.view msg.payload)) s)
          (prophecyPeek st.prophecy s)
        rw [logGet_logSet_ne _ _ _ _ hne]
        exact hinv s

private theorem stepInvariants_accept_commit (st : StephenState)
    (nextView : ViewId) (slot : SlotId) (commitView : ViewId) (payload : PayloadId)
    (hview : st.currentView ≤ nextView)
    (hlogLt : slot < st.log.length) (hpmLt : slot < st.prophecy.length)
    (hnotNull : ∀ v0, logGet st.log slot ≠ .Nullified v0)
    (hcommMatch : ∀ v0 p0, logGet st.log slot = .Committed v0 p0 → p0 = payload)
    (hallow : prophecyAllowsCommit st.prophecy slot payload = true) :
    StepInvariants st (stephenAccept {
      st with
      currentView := nextView
      log := logSet st.log slot (.Committed commitView payload)
      prophecy := prophecySet st.prophecy slot (.WillCommit payload)
    }) := by
  refine ⟨hview, fun h => False.elim (Bool.noConfusion h), ?_, ?_, ?_, ?_⟩
  · intro s v0 hnull
    have hne : slot ≠ s := fun heq => by
      rw [heq] at hnotNull; exact hnotNull v0 hnull
    show logGet (logSet st.log slot (.Committed commitView payload)) s = .Nullified v0
    rw [logGet_logSet_ne _ _ _ _ hne, hnull]
  · intro s v0 p0 hcomm
    cases heq : decide (slot = s) with
    | true =>
        have hEq : slot = s := of_decide_eq_true heq
        subst hEq
        have hp : p0 = payload := hcommMatch v0 p0 hcomm
        refine ⟨commitView, ?_⟩
        show logGet (logSet st.log slot (.Committed commitView payload)) slot = .Committed commitView p0
        rw [logGet_logSet_self _ _ _ hlogLt, hp]
    | false =>
        have hne : slot ≠ s := of_decide_eq_false heq
        refine ⟨v0, ?_⟩
        show logGet (logSet st.log slot (.Committed commitView payload)) s = .Committed v0 p0
        rw [logGet_logSet_ne _ _ _ _ hne, hcomm]
  · intro s p hpm
    cases heq : decide (slot = s) with
    | true =>
        have hEq : slot = s := of_decide_eq_true heq
        subst hEq
        unfold prophecyAllowsCommit at hallow
        rw [hpm] at hallow
        have hp : p = payload := of_decide_eq_true hallow
        show prophecyPeek (prophecySet st.prophecy slot (.WillCommit payload)) slot = .WillCommit p
        rw [prophecyPeek_prophecySet_self _ _ _ hpmLt, hp]
    | false =>
        have hne : slot ≠ s := of_decide_eq_false heq
        show prophecyPeek (prophecySet st.prophecy slot (.WillCommit payload)) s = .WillCommit p
        rw [prophecyPeek_prophecySet_ne _ _ _ _ hne, hpm]
  · intro hinv s
    cases heq : decide (slot = s) with
    | true =>
        have hEq : slot = s := of_decide_eq_true heq
        subst hEq
        show slotProphecyConsistent
          (logGet (logSet st.log slot (.Committed commitView payload)) slot)
          (prophecyPeek (prophecySet st.prophecy slot (.WillCommit payload)) slot)
        rw [logGet_logSet_self _ _ _ hlogLt, prophecyPeek_prophecySet_self _ _ _ hpmLt]
        rfl
    | false =>
        have hne : slot ≠ s := of_decide_eq_false heq
        show slotProphecyConsistent
          (logGet (logSet st.log slot (.Committed commitView payload)) s)
          (prophecyPeek (prophecySet st.prophecy slot (.WillCommit payload)) s)
        rw [logGet_logSet_ne _ _ _ _ hne, prophecyPeek_prophecySet_ne _ _ _ _ hne]
        exact hinv s

private theorem stepInvariants_accept_nullify (st : StephenState)
    (nextView : ViewId) (slot : SlotId) (nullView : ViewId)
    (hview : st.currentView ≤ nextView)
    (hlogLt : slot < st.log.length) (hpmLt : slot < st.prophecy.length)
    (hnotComm : ∀ v0 p0, logGet st.log slot ≠ .Committed v0 p0)
    (hnullMatch : ∀ v0, logGet st.log slot = .Nullified v0 → nullView = v0)
    (hallow : prophecyAllowsNullify st.prophecy slot = true) :
    StepInvariants st (stephenAccept {
      st with
      currentView := nextView
      log := logSet st.log slot (.Nullified nullView)
      prophecy := prophecySet st.prophecy slot .WillNullify
    }) := by
  refine ⟨hview, fun h => False.elim (Bool.noConfusion h), ?_, ?_, ?_, ?_⟩
  · intro s v0 hnull
    cases heq : decide (slot = s) with
    | true =>
        have hEq : slot = s := of_decide_eq_true heq
        subst hEq
        have hv : nullView = v0 := hnullMatch v0 hnull
        show logGet (logSet st.log slot (.Nullified nullView)) slot = .Nullified v0
        rw [logGet_logSet_self _ _ _ hlogLt, hv]
    | false =>
        have hne : slot ≠ s := of_decide_eq_false heq
        show logGet (logSet st.log slot (.Nullified nullView)) s = .Nullified v0
        rw [logGet_logSet_ne _ _ _ _ hne, hnull]
  · intro s v0 p0 hcomm
    have hne : slot ≠ s := fun heq => by
      rw [heq] at hnotComm; exact hnotComm v0 p0 hcomm
    refine ⟨v0, ?_⟩
    show logGet (logSet st.log slot (.Nullified nullView)) s = .Committed v0 p0
    rw [logGet_logSet_ne _ _ _ _ hne, hcomm]
  · intro s p hpm
    cases heq : decide (slot = s) with
    | true =>
        have hEq : slot = s := of_decide_eq_true heq
        subst hEq
        unfold prophecyAllowsNullify at hallow
        rw [hpm] at hallow
        exact False.elim (Bool.noConfusion hallow)
    | false =>
        have hne : slot ≠ s := of_decide_eq_false heq
        show prophecyPeek (prophecySet st.prophecy slot .WillNullify) s = .WillCommit p
        rw [prophecyPeek_prophecySet_ne _ _ _ _ hne, hpm]
  · intro hinv s
    cases heq : decide (slot = s) with
    | true =>
        have hEq : slot = s := of_decide_eq_true heq
        subst hEq
        show slotProphecyConsistent
          (logGet (logSet st.log slot (.Nullified nullView)) slot)
          (prophecyPeek (prophecySet st.prophecy slot .WillNullify) slot)
        rw [logGet_logSet_self _ _ _ hlogLt, prophecyPeek_prophecySet_self _ _ _ hpmLt]
        rfl
    | false =>
        have hne : slot ≠ s := of_decide_eq_false heq
        show slotProphecyConsistent
          (logGet (logSet st.log slot (.Nullified nullView)) s)
          (prophecyPeek (prophecySet st.prophecy slot .WillNullify) s)
        rw [logGet_logSet_ne _ _ _ _ hne, prophecyPeek_prophecySet_ne _ _ _ _ hne]
        exact hinv s

private theorem stephen_step_all_invariants (st : StephenState) (act : StephenAction) :
    StepInvariants st (stephenTransition st act) := by
  cases act with
  | seqTentative msg =>
      dsimp only [stephenTransition]
      cases h1 : decide (msg.slot < st.log.length) with
      | false =>
          simp only [Bool.false_and, Bool.not_false, ↓reduceIte]
          exact stepInvariants_reject st _
      | true =>
          cases h2 : decide (msg.slot < st.prophecy.length) with
          | false =>
              simp only [Bool.and_false, Bool.not_false, ↓reduceIte]
              exact stepInvariants_reject st _
          | true =>
              simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hv : decide (msg.view = st.currentView) with
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact stepInvariants_reject st _
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hslot : logGet st.log msg.slot with
                  | Empty => exact stepInvariants_accept_tentative st msg (of_decide_eq_true h1) hslot
                  | Nullified _ => exact stepInvariants_reject st _
                  | Committed _ _ => exact stepInvariants_reject st _
                  | Tentative _ _ => exact stepInvariants_reject st _
  | quorumCommit msg qSize =>
      dsimp only [stephenTransition]
      cases h1 : decide (msg.slot < st.log.length) with
      | false =>
          simp only [Bool.false_and, Bool.not_false, ↓reduceIte]
          exact stepInvariants_reject st _
      | true =>
          cases h2 : decide (msg.slot < st.prophecy.length) with
          | false =>
              simp only [Bool.and_false, Bool.not_false, ↓reduceIte]
              exact stepInvariants_reject st _
          | true =>
              simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hv : decide (msg.view = st.currentView) with
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact stepInvariants_reject st _
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hq : stephenQuorumOk st.mode st.n st.f qSize with
                  | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      exact stepInvariants_reject st _
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases hslot : logGet st.log msg.slot with
                      | Nullified _ => exact stepInvariants_reject st _
                      | Committed v p =>
                          cases hp : decide (p = msg.payload) with
                          | false =>
                              simp only [hp, Bool.not_false, ↓reduceIte]
                              exact stepInvariants_reject st _
                          | true =>
                              simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              cases ha : prophecyAllowsCommit st.prophecy msg.slot msg.payload with
                              | false =>
                                  simp only [Bool.not_false, ↓reduceIte]
                                  exact stepInvariants_reject st _
                              | true =>
                                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  have hpEq : p = msg.payload := of_decide_eq_true hp
                                  have ha' : prophecyAllowsCommit st.prophecy msg.slot p = true := by
                                    rw [hpEq]; exact ha
                                  exact stepInvariants_accept_commit st st.currentView msg.slot v p
                                    (Nat.le_refl _) (of_decide_eq_true h1) (of_decide_eq_true h2)
                                    (fun _ hn => by rw [hslot] at hn; exact SlotState.noConfusion hn)
                                    (fun _ _ hc => by rw [hslot] at hc; exact (SlotState.Committed.inj hc).2.symm)
                                    ha'
                      | Empty | Tentative _ _ =>
                          cases ha : prophecyAllowsCommit st.prophecy msg.slot msg.payload with
                          | false =>
                              simp only [Bool.not_false, ↓reduceIte]
                              exact stepInvariants_reject st _
                          | true =>
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              exact stepInvariants_accept_commit st st.currentView msg.slot st.currentView msg.payload
                                (Nat.le_refl _) (of_decide_eq_true h1) (of_decide_eq_true h2)
                                (fun _ hn => by rw [hslot] at hn; exact SlotState.noConfusion hn)
                                (fun _ _ hc => by rw [hslot] at hc; exact False.elim (SlotState.noConfusion hc))
                                ha
  | viewChangeNullify nextView slot qSize =>
      dsimp only [stephenTransition]
      cases h1 : decide (slot < st.log.length) with
      | false =>
          simp only [Bool.false_and, Bool.not_false, ↓reduceIte]
          exact stepInvariants_reject st _
      | true =>
          cases h2 : decide (slot < st.prophecy.length) with
          | false =>
              simp only [Bool.and_false, Bool.not_false, ↓reduceIte]
              exact stepInvariants_reject st _
          | true =>
              simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hv : decide (st.currentView < nextView) with
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact stepInvariants_reject st _
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hcv : st.currentView ≤ nextView := Nat.le_of_lt (of_decide_eq_true hv)
                  cases hq : stephenQuorumOk st.mode st.n st.f qSize with
                  | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      exact stepInvariants_reject st _
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases hslot : logGet st.log slot with
                      | Committed _ _ => exact stepInvariants_reject st _
                      | Nullified v =>
                          cases ha : prophecyAllowsNullify st.prophecy slot with
                          | false =>
                              simp only [Bool.not_false, ↓reduceIte]
                              exact stepInvariants_reject st _
                          | true =>
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              exact stepInvariants_accept_nullify st nextView slot v hcv
                                (of_decide_eq_true h1) (of_decide_eq_true h2)
                                (fun _ _ hc => by rw [hslot] at hc; exact SlotState.noConfusion hc)
                                (fun _ hn => by rw [hslot] at hn; exact SlotState.Nullified.inj hn)
                                ha
                      | Empty | Tentative _ _ =>
                          cases ha : prophecyAllowsNullify st.prophecy slot with
                          | false =>
                              simp only [Bool.not_false, ↓reduceIte]
                              exact stepInvariants_reject st _
                          | true =>
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              exact stepInvariants_accept_nullify st nextView slot nextView hcv
                                (of_decide_eq_true h1) (of_decide_eq_true h2)
                                (fun _ _ hc => by rw [hslot] at hc; exact SlotState.noConfusion hc)
                                (fun _ hn => by rw [hslot] at hn; exact False.elim (SlotState.noConfusion hn))
                                ha
  | viewChangeRecoverCommit nextView slot payload qSize =>
      dsimp only [stephenTransition]
      cases h1 : decide (slot < st.log.length) with
      | false =>
          simp only [Bool.false_and, Bool.not_false, ↓reduceIte]
          exact stepInvariants_reject st _
      | true =>
          cases h2 : decide (slot < st.prophecy.length) with
          | false =>
              simp only [Bool.and_false, Bool.not_false, ↓reduceIte]
              exact stepInvariants_reject st _
          | true =>
              simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hv : decide (st.currentView < nextView) with
              | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact stepInvariants_reject st _
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hcv : st.currentView ≤ nextView := Nat.le_of_lt (of_decide_eq_true hv)
                  cases hq : stephenQuorumOk st.mode st.n st.f qSize with
                  | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      exact stepInvariants_reject st _
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases hslot : logGet st.log slot with
                      | Nullified _ => exact stepInvariants_reject st _
                      | Committed v p =>
                          cases hp : decide (p = payload) with
                          | false =>
                              simp only [hp, Bool.not_false, ↓reduceIte]
                              exact stepInvariants_reject st _
                          | true =>
                              simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              cases ha : prophecyAllowsCommit st.prophecy slot payload with
                              | false =>
                                  simp only [Bool.not_false, ↓reduceIte]
                                  exact stepInvariants_reject st _
                              | true =>
                                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  have hpEq : p = payload := of_decide_eq_true hp
                                  have ha' : prophecyAllowsCommit st.prophecy slot p = true := by
                                    rw [hpEq]; exact ha
                                  exact stepInvariants_accept_commit st nextView slot v p hcv
                                    (of_decide_eq_true h1) (of_decide_eq_true h2)
                                    (fun _ hn => by rw [hslot] at hn; exact SlotState.noConfusion hn)
                                    (fun _ _ hc => by rw [hslot] at hc; exact (SlotState.Committed.inj hc).2.symm)
                                    ha'
                      | Empty | Tentative _ _ =>
                          cases ha : prophecyAllowsCommit st.prophecy slot payload with
                          | false =>
                              simp only [Bool.not_false, ↓reduceIte]
                              exact stepInvariants_reject st _
                          | true =>
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              exact stepInvariants_accept_commit st nextView slot nextView payload hcv
                                (of_decide_eq_true h1) (of_decide_eq_true h2)
                                (fun _ hn => by rw [hslot] at hn; exact SlotState.noConfusion hn)
                                (fun _ _ hc => by rw [hslot] at hc; exact False.elim (SlotState.noConfusion hc))
                                ha

private theorem stephen_prophecy_lock_willCommit_reachable {s0 s1 : StephenState}
    (hr : StephenReachable s0 s1) (slot : SlotId) (p : PayloadId)
    (hpm : prophecyPeek s0.prophecy slot = .WillCommit p) :
    prophecyPeek s1.prophecy slot = .WillCommit p := by
  induction hr with
  | refl _ => exact hpm
  | step hst _ ih =>
      cases hst with
      | intro act hEq =>
          subst hEq
          exact ih ((stephen_step_all_invariants _ act).2.2.2.2.1 slot p hpm)

/-! ### 1. Exact Arithmetic & Bitset Quorum Intersection (`T1`–`T3`) -/

/-- **Flagship Theorem 1 (`stephen_honest_quorum_overlap`)**: Exact arithmetic quorum overlap
    guaranteeing `>= 1` honest witness bridges consecutive views for both Byzantine (`SwitchBFT`:
    `2 * q > n + f`, `q1 + q2 > n + f`, `f + 1 <= q1 + q2 - n`) and Crash (`Corfu`/`NOPaxos`:
    `2 * q > n`, `q1 + q2 > n`, `1 <= q1 + q2 - n`). -/
theorem stephen_honest_quorum_overlap (n f q1 q2 : Nat) :
    (byzQuorumOk n f q1 = true → byzQuorumOk n f q2 = true →
      n + f < 2 * q1 ∧ n + f < q1 + q2 ∧ f + 1 ≤ q1 + q2 - n) ∧
    (crashQuorumOk n f q1 = true → crashQuorumOk n f q2 = true →
      n < 2 * q1 ∧ n < q1 + q2 ∧ 1 ≤ q1 + q2 - n) := by
  constructor
  · intro h1 h2
    unfold byzQuorumOk at h1 h2
    have hn : n = 3 * f + 1 := of_decide_eq_true (bool_and_left (bool_and_left h1))
    have hq1 : 2 * f + 1 ≤ q1 := of_decide_eq_true (bool_and_right (bool_and_left h1))
    have hq2 : 2 * f + 1 ≤ q2 := of_decide_eq_true (bool_and_right (bool_and_left h2))
    have h4 : 3 * f + f = 2 * f + 2 * f := by
      have h31 : 3 * f + f = 4 * f := by rw [← Nat.succ_mul 3 f]
      have h22 : 2 * f + 2 * f = 4 * f := by rw [← Nat.add_mul 2 2 f]
      exact Eq.trans h31 h22.symm
    have heqSum : n + (f + 1) = (2 * f + 1) + (2 * f + 1) := by
      rw [hn, Nat.add_assoc (3 * f) 1 (f + 1), Nat.add_left_comm 1 f 1,
          ← Nat.add_assoc (3 * f) f (1 + 1), h4,
          Nat.add_assoc (2 * f) (2 * f) (1 + 1), Nat.add_left_comm (2 * f) 1 1,
          ← Nat.add_assoc (2 * f) 1 (2 * f + 1)]
    have hq1q2 : n + (f + 1) ≤ q1 + q2 := by
      rw [heqSum]
      exact Nat.add_le_add hq1 hq2
    have h2q1 : n + (f + 1) ≤ 2 * q1 := by
      have h2eq : 2 * q1 = q1 + q1 := by rw [Nat.succ_mul 1 q1, Nat.one_mul]
      rw [h2eq, heqSum]
      exact Nat.add_le_add hq1 hq1
    have hlt2q1 : n + f < 2 * q1 := by
      rw [← Nat.add_assoc n f 1] at h2q1
      exact Nat.lt_of_succ_le h2q1
    have hltSum : n + f < q1 + q2 := by
      rw [← Nat.add_assoc n f 1] at hq1q2
      exact Nat.lt_of_succ_le hq1q2
    have hsub : f + 1 ≤ q1 + q2 - n := by
      rw [Nat.add_comm n (f + 1)] at hq1q2
      exact Nat.le_sub_of_add_le hq1q2
    exact ⟨hlt2q1, hltSum, hsub⟩
  · intro h1 h2
    unfold crashQuorumOk at h1 h2
    have hn : n = 2 * f + 1 := of_decide_eq_true (bool_and_left (bool_and_left h1))
    have hq1 : f + 1 ≤ q1 := of_decide_eq_true (bool_and_right (bool_and_left h1))
    have hq2 : f + 1 ≤ q2 := of_decide_eq_true (bool_and_right (bool_and_left h2))
    have h2f : 2 * f = f + f := by rw [Nat.succ_mul 1 f, Nat.one_mul]
    have heqSum : n + 1 = (f + 1) + (f + 1) := by
      rw [hn, h2f, Nat.add_assoc (f + f) 1 1, Nat.add_assoc f f (1 + 1),
          Nat.add_left_comm f 1 1, ← Nat.add_assoc f 1 (f + 1)]
    have hq1q2 : n + 1 ≤ q1 + q2 := by
      rw [heqSum]
      exact Nat.add_le_add hq1 hq2
    have h2q1 : n + 1 ≤ 2 * q1 := by
      have h2eq : 2 * q1 = q1 + q1 := by rw [Nat.succ_mul 1 q1, Nat.one_mul]
      rw [h2eq, heqSum]
      exact Nat.add_le_add hq1 hq1
    have hsub : 1 ≤ q1 + q2 - n := by
      rw [Nat.add_comm n 1] at hq1q2
      exact Nat.le_sub_of_add_le hq1q2
    exact ⟨Nat.lt_of_succ_le h2q1, Nat.lt_of_succ_le hq1q2, hsub⟩

/-- **Flagship Theorem 2 (`stephen_byz_quorum_honest_witness`)**: Bitset SwitchBFT quorum overlap:
    any two Byzantine quorums (`|q1|, |q2| >= 2f + 1`) over `n = 3f + 1` with `|byz| <= f`
    share at least one honest replica witnessing the view transition. -/
theorem stephen_byz_quorum_honest_witness {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool)
    (hn : n = 3 * f + 1) (hbyz : countFin byz ≤ f)
    (hq1 : 2 * f + 1 ≤ countFin q1) (hq2 : 2 * f + 1 ≤ countFin q2) :
    ∃ v : Fin n, q1 v = true ∧ q2 v = true ∧ byz v = false := by
  have hsum : (2 * f + 1) + (2 * f + 1) ≤ countFin q1 + countFin q2 := Nat.add_le_add hq1 hq2
  have hlow : countFin q1 + countFin q2 ≤ n + countFin (fun i => q1 i && q2 i) :=
    ubCountFin_inter_lower q1 q2
  have h4 : 3 * f + f = 2 * f + 2 * f := by
    have h31 : 3 * f + f = 4 * f := by rw [← Nat.succ_mul 3 f]
    have h22 : 2 * f + 2 * f = 4 * f := by rw [← Nat.add_mul 2 2 f]
    exact Eq.trans h31 h22.symm
  have harith : (3 * f + 1) + (f + 1) = (2 * f + 1) + (2 * f + 1) := by
    rw [Nat.add_assoc (3 * f) 1 (f + 1), Nat.add_left_comm 1 f 1,
        ← Nat.add_assoc (3 * f) f (1 + 1), h4,
        Nat.add_assoc (2 * f) (2 * f) (1 + 1), Nat.add_left_comm (2 * f) 1 1,
        ← Nat.add_assoc (2 * f) 1 (2 * f + 1)]
  have hle : (3 * f + 1) + (f + 1) ≤ (3 * f + 1) + countFin (fun i => q1 i && q2 i) := by
    rw [harith, ← hn]
    exact Nat.le_trans hsum hlow
  have hinter : f + 1 ≤ countFin (fun i => q1 i && q2 i) := Nat.le_of_add_le_add_left hle
  match ubExists_honest_in_set (fun i => q1 i && q2 i) byz hbyz hinter with
  | ⟨v, hv12, hvb⟩ => exact ⟨v, bool_and_left hv12, bool_and_right hv12, hvb⟩

/-- **Flagship Theorem 3 (`stephen_crash_quorum_overlap_witness`)**: Bitset Corfu/NOPaxos
    crash-fault quorum overlap: any two quorums (`|q1|, |q2| >= f + 1`) over `n = 2f + 1`
    share at least one overlapping witness replica across consecutive views. -/
theorem stephen_crash_quorum_overlap_witness {n : Nat} (f : Nat) (q1 q2 : Fin n → Bool)
    (hn : n = 2 * f + 1)
    (hq1 : f + 1 ≤ countFin q1) (hq2 : f + 1 ≤ countFin q2) :
    ∃ v : Fin n, q1 v = true ∧ q2 v = true := by
  have hsum : (f + 1) + (f + 1) ≤ countFin q1 + countFin q2 := Nat.add_le_add hq1 hq2
  have hlow : countFin q1 + countFin q2 ≤ n + countFin (fun i => q1 i && q2 i) :=
    ubCountFin_inter_lower q1 q2
  have h2f : 2 * f = f + f := by rw [Nat.succ_mul 1 f, Nat.one_mul]
  have harith : (2 * f + 1) + 1 = (f + 1) + (f + 1) := by
    rw [h2f, Nat.add_assoc (f + f) 1 1, Nat.add_assoc f f (1 + 1),
        Nat.add_left_comm f 1 1, ← Nat.add_assoc f 1 (f + 1)]
  have hle : (2 * f + 1) + 1 ≤ (2 * f + 1) + countFin (fun i => q1 i && q2 i) := by
    rw [harith, ← hn]
    exact Nat.le_trans hsum hlow
  have hinter : 1 ≤ countFin (fun i => q1 i && q2 i) := Nat.le_of_add_le_add_left hle
  have hpos : 0 < countFin (fun i => q1 i && q2 i) := Nat.lt_of_lt_of_le Nat.zero_lt_one hinter
  match exists_of_countFin_pos (fun i => q1 i && q2 i) hpos with
  | ⟨v, hv⟩ => exact ⟨v, bool_and_left hv, bool_and_right hv⟩

/-! ### 2. Transition Safety, Stale-View Rejection & Nullification Irreversibility (`T4`–`T9`) -/

/-- **Flagship Theorem 4 (`stephen_view_monotone`)**: Every transition preserves or strictly
    advances `currentView` (zero view rollback). -/
theorem stephen_view_monotone (st : StephenState) (act : StephenAction) :
    st.currentView ≤ (stephenTransition st act).nextState.currentView :=
  (stephen_step_all_invariants st act).1

/-- **Flagship Theorem 5 (`stephen_rejected_preserves_state`)**: Every rejected action leaves
    the replica state bit-for-bit unchanged (fail-closed immutability). -/
theorem stephen_rejected_preserves_state (st : StephenState) (act : StephenAction)
    (hrej : (stephenTransition st act).accepted = false) :
    (stephenTransition st act).nextState = st :=
  (stephen_step_all_invariants st act).2.1 hrej

/-- **Flagship Theorem 6 (`stephen_stale_view_sequencer_msg_rejected`)**: Sequencer messages
    carrying a stale view `msg.view < st.currentView` are strictly rejected on both fast-path
    `seqTentative` and `quorumCommit`, leaving log and prophecy completely unmutated. -/
theorem stephen_stale_view_sequencer_msg_rejected (st : StephenState) (msg : SeqMsg) (qSize : Nat)
    (hstale : msg.view < st.currentView) :
    (stephenTransition st (.seqTentative msg)).accepted = false ∧
    (stephenTransition st (.seqTentative msg)).nextState = st ∧
    (stephenTransition st (.quorumCommit msg qSize)).accepted = false ∧
    (stephenTransition st (.quorumCommit msg qSize)).nextState = st := by
  have hne : msg.view ≠ st.currentView := Nat.ne_of_lt hstale
  have hdec : decide (msg.view = st.currentView) = false := decide_eq_false hne
  have ht : (stephenTransition st (.seqTentative msg)).accepted = false := by
    dsimp only [stephenTransition]
    cases decide (msg.slot < st.log.length) <;>
      cases decide (msg.slot < st.prophecy.length) <;>
      simp [hdec, stephenReject]
  have hc : (stephenTransition st (.quorumCommit msg qSize)).accepted = false := by
    dsimp only [stephenTransition]
    cases decide (msg.slot < st.log.length) <;>
      cases decide (msg.slot < st.prophecy.length) <;>
      simp [hdec, stephenReject]
  exact ⟨ht, stephen_rejected_preserves_state st (.seqTentative msg) ht,
         hc, stephen_rejected_preserves_state st (.quorumCommit msg qSize) hc⟩

/-- **Flagship Theorem 7 (`stephen_nullified_slot_irreversible`)**: Once a quorum nullifies a
    dropped sequencer slot `s` during view change (`Nullified v0`), no subsequent action in any
    view can retroactively commit or overwrite `s`. -/
theorem stephen_nullified_slot_irreversible (st : StephenState) (act : StephenAction)
    (s : SlotId) (v0 : ViewId) (hnull : logGet st.log s = .Nullified v0) :
    logGet (stephenTransition st act).nextState.log s = .Nullified v0 :=
  (stephen_step_all_invariants st act).2.2.1 s v0 hnull

/-- **Flagship Theorem 8 (`stephen_nullified_slot_irreversible_reachable`)**: Multi-step
    inductive irreversibility: once `s0.log[slot] = Nullified v0`, NO reachable later view `s1`
    can ever retroactively commit any payload at `slot`. -/
theorem stephen_nullified_slot_irreversible_reachable {s0 s1 : StephenState}
    (hr : StephenReachable s0 s1) (slot : SlotId) (v0 : ViewId)
    (hnull : logGet s0.log slot = .Nullified v0) :
    logGet s1.log slot = .Nullified v0 ∧
    ∀ (v : ViewId) (p : PayloadId), logGet s1.log slot ≠ .Committed v p := by
  have hkeep : logGet s1.log slot = .Nullified v0 := by
    induction hr with
    | refl _ => exact hnull
    | step hst _ ih =>
        cases hst with
        | intro act hEq =>
            subst hEq
            exact ih (stephen_nullified_slot_irreversible _ act slot v0 hnull)
  exact ⟨hkeep, fun _ _ hc => by rw [hkeep] at hc; exact SlotState.noConfusion hc⟩

/-- **Flagship Theorem 9 (`stephen_committed_slot_immutable`)**: Single-step immutability of
    every committed slot payload across arbitrary fast-path or view-change actions. -/
theorem stephen_committed_slot_immutable (st : StephenState) (act : StephenAction)
    (s : SlotId) (v0 : ViewId) (p0 : PayloadId)
    (hcomm : logGet st.log s = .Committed v0 p0) :
    ∃ v1 : ViewId, logGet (stephenTransition st act).nextState.log s = .Committed v1 p0 :=
  (stephen_step_all_invariants st act).2.2.2.1 s v0 p0 hcomm

/-! ### 3. Linearizable Prefix Monotonicity & Cross-View Prophecy Agreement (`T10`–`T15`) -/

/-- **Flagship Theorem 10 (`stephen_linearizable_prefix_monotone`)**: Across arbitrary multi-step
    view transitions (`StephenReachable s0 s1`), `currentView` never rolls back, every committed
    slot in `s0` remains committed with identical payload in `s1`, and the contiguous committed
    linearizable prefix length grows monotonically (`committedPrefixLen s0.log <= committedPrefixLen s1.log`). -/
theorem stephen_linearizable_prefix_monotone {s0 s1 : StephenState}
    (hr : StephenReachable s0 s1) :
    s0.currentView ≤ s1.currentView ∧
    (∀ (slot : SlotId) (v0 : ViewId) (p : PayloadId),
      logGet s0.log slot = .Committed v0 p → ∃ v1 : ViewId, logGet s1.log slot = .Committed v1 p) ∧
    committedPrefixLen s0.log ≤ committedPrefixLen s1.log := by
  have hcore :
      s0.currentView ≤ s1.currentView ∧
      (∀ (slot : SlotId) (v0 : ViewId) (p : PayloadId),
        logGet s0.log slot = .Committed v0 p → ∃ v1 : ViewId, logGet s1.log slot = .Committed v1 p) := by
    induction hr with
    | refl _ => exact ⟨Nat.le_refl _, fun _ v0 _ hc => ⟨v0, hc⟩⟩
    | step hst _ ih =>
        cases hst with
        | intro act hEq =>
            subst hEq
            refine ⟨Nat.le_trans (stephen_view_monotone _ act) ih.1, ?_⟩
            intro slot v0 p hc
            match stephen_committed_slot_immutable _ act slot v0 p hc with
            | ⟨vm, hcm⟩ => exact ih.2 slot vm p hcm
  exact ⟨hcore.1, hcore.2, committedPrefixLen_mono_of_preserved s0.log s1.log hcore.2⟩

/-- **Flagship Theorem 11 (`stephen_prophecy_consistency_preserved`)**: `StephenProphecyInv` is
    an inductive invariant preserved across arbitrary multi-step view transitions. -/
theorem stephen_prophecy_consistency_preserved {s0 s1 : StephenState}
    (hinv : StephenProphecyInv s0) (hr : StephenReachable s0 s1) :
    StephenProphecyInv s1 := by
  induction hr with
  | refl _ => exact hinv
  | step hst _ ih =>
      cases hst with
      | intro act hEq =>
          subst hEq
          exact ih ((stephen_step_all_invariants _ act).2.2.2.2.2 hinv)

/-- **Flagship Theorem 12 (`stephen_cross_view_prophecy_agreement`)**: Core Stephen theorem
    (`arXiv:2611.23811`): (1) Along any multi-view execution starting from a prophecy-consistent
    state `s0`, no two committed entries at the same `slot` across views `s1 ->* s2` can carry
    conflicting payloads (`p1 = p2`, `s1.currentView <= s2.currentView`); and (2) any two
    replicas consistent with a shared cross-view `ProphecyMap` satisfy `CrossViewProphecyOracleSpec`. -/
theorem stephen_cross_view_prophecy_agreement
    {s0 s1 s2 : StephenState}
    (hinv0 : StephenProphecyInv s0)
    (hr01 : StephenReachable s0 s1) (hr12 : StephenReachable s1 s2)
    (slot : SlotId) (v1 v2 : ViewId) (p1 p2 : PayloadId)
    (hc1 : logGet s1.log slot = .Committed v1 p1)
    (hc2 : logGet s2.log slot = .Committed v2 p2) :
    p1 = p2 ∧ s1.currentView ≤ s2.currentView ∧
    (∀ (logA logB : ReplicaLog) (pm : ProphecyMap), CrossViewProphecyOracleSpec logA logB pm) := by
  have hinv1 : StephenProphecyInv s1 := stephen_prophecy_consistency_preserved hinv0 hr01
  have hinv2 : StephenProphecyInv s2 := stephen_prophecy_consistency_preserved hinv1 hr12
  have hpm1 : prophecyPeek s1.prophecy slot = .WillCommit p1 := by
    have h := hinv1 slot
    unfold slotProphecyConsistent at h
    rw [hc1] at h
    exact h
  have hpm2a : prophecyPeek s2.prophecy slot = .WillCommit p1 :=
    stephen_prophecy_lock_willCommit_reachable hr12 slot p1 hpm1
  have hpm2b : prophecyPeek s2.prophecy slot = .WillCommit p2 := by
    have h := hinv2 slot
    unfold slotProphecyConsistent at h
    rw [hc2] at h
    exact h
  have hpEq : p1 = p2 := ProphecyOutcome.WillCommit.inj (Eq.trans hpm2a.symm hpm2b)
  have hvMono : s1.currentView ≤ s2.currentView :=
    (stephen_linearizable_prefix_monotone hr12).1
  refine ⟨hpEq, hvMono, ?_⟩
  intro logA logB pm hA hB s va vb pa pb hca hcb
  have hpa : prophecyPeek pm s = .WillCommit pa := by
    have ha := hA s
    unfold slotProphecyConsistent at ha
    rw [hca] at ha
    exact ha
  have hpb : prophecyPeek pm s = .WillCommit pb := by
    have hb := hB s
    unfold slotProphecyConsistent at hb
    rw [hcb] at hb
    exact hb
  exact ProphecyOutcome.WillCommit.inj (Eq.trans hpa.symm hpb)

/-- **Flagship Theorem 13 (`stephen_prophecy_rules_out_nullify_after_commit`)**: Whenever the
    cross-view prophecy peeks `WillCommit p` at `slot`, no reachable view-change merge can ever
    discard/nullify `slot` (eliminating the committed-request loss bug discovered by Stephen). -/
theorem stephen_prophecy_rules_out_nullify_after_commit {s0 s1 : StephenState}
    (hinv0 : StephenProphecyInv s0) (hr : StephenReachable s0 s1)
    (slot : SlotId) (p : PayloadId)
    (hpm : prophecyPeek s0.prophecy slot = .WillCommit p) :
    ∀ v : ViewId, logGet s1.log slot ≠ .Nullified v := by
  intro v hnull
  have hinv1 : StephenProphecyInv s1 := stephen_prophecy_consistency_preserved hinv0 hr
  have h1 : prophecyPeek s1.prophecy slot = .WillNullify := by
    have h := hinv1 slot
    unfold slotProphecyConsistent at h
    rw [hnull] at h
    exact h
  have h2 : prophecyPeek s1.prophecy slot = .WillCommit p :=
    stephen_prophecy_lock_willCommit_reachable hr slot p hpm
  rw [h2] at h1
  exact ProphecyOutcome.noConfusion h1

/-- **Flagship Theorem 14 (`stephen_under_quorum_rejected`)**: Whenever `stephenQuorumOk` fails,
    `quorumCommit`, `viewChangeNullify`, and `viewChangeRecoverCommit` all reject fail-closed. -/
theorem stephen_under_quorum_rejected (st : StephenState) (msg : SeqMsg)
    (nextView : ViewId) (slot : SlotId) (payload qSize : Nat)
    (hbad : stephenQuorumOk st.mode st.n st.f qSize = false) :
    (stephenTransition st (.quorumCommit msg qSize)).accepted = false ∧
    (stephenTransition st (.viewChangeNullify nextView slot qSize)).accepted = false ∧
    (stephenTransition st (.viewChangeRecoverCommit nextView slot payload qSize)).accepted = false := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [stephenTransition]
    cases decide (msg.slot < st.log.length) <;>
      cases decide (msg.slot < st.prophecy.length) <;>
      cases decide (msg.view = st.currentView) <;>
      simp [hbad, stephenReject]
  · dsimp only [stephenTransition]
    cases decide (slot < st.log.length) <;>
      cases decide (slot < st.prophecy.length) <;>
      cases decide (st.currentView < nextView) <;>
      simp [hbad, stephenReject]
  · dsimp only [stephenTransition]
    cases decide (slot < st.log.length) <;>
      cases decide (slot < st.prophecy.length) <;>
      cases decide (st.currentView < nextView) <;>
      simp [hbad, stephenReject]

/-- **Flagship Theorem 15 (`stephen_prophecy_violation_rejected`)**: Attempting to commit against
    a conflicting prophecy (`prophecyAllowsCommit = false`) or nullify a slot prophesied to
    commit (`prophecyAllowsNullify = false`) is always rejected fail-closed. -/
theorem stephen_prophecy_violation_rejected (st : StephenState) (msg : SeqMsg)
    (nextView : ViewId) (slot : SlotId) (qSize : Nat) :
    (prophecyAllowsCommit st.prophecy msg.slot msg.payload = false →
      (stephenTransition st (.quorumCommit msg qSize)).accepted = false) ∧
    (prophecyAllowsNullify st.prophecy slot = false →
      (stephenTransition st (.viewChangeNullify nextView slot qSize)).accepted = false) := by
  constructor
  · intro hbad
    dsimp only [stephenTransition]
    cases decide (msg.slot < st.log.length) <;>
      cases decide (msg.slot < st.prophecy.length) <;>
      cases decide (msg.view = st.currentView) <;>
      cases stephenQuorumOk st.mode st.n st.f qSize <;>
      simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, stephenReject]
    cases logGet st.log msg.slot with
    | Nullified _ => rfl
    | Committed _ p =>
        cases hp : decide (p = msg.payload) <;> simp only [hp, hbad, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
    | Empty | Tentative _ _ => simp [hbad]
  · intro hbad
    dsimp only [stephenTransition]
    cases decide (slot < st.log.length) <;>
      cases decide (slot < st.prophecy.length) <;>
      cases decide (st.currentView < nextView) <;>
      cases stephenQuorumOk st.mode st.n st.f qSize <;>
      simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, stephenReject]
    cases logGet st.log slot with
    | Committed _ _ => rfl
    | Nullified _ | Empty | Tentative _ _ => simp [hbad]

/-! ### 4. Zero-Axiom Non-Vacuity Inhabitant & 4 BugInjection Mutant Disproofs (`T16`–`T20`) -/

/-- **Flagship Theorem 16 (`stephen_nonvacuity_inhabitant`, `[]` zero axioms)**: Constructs a
    complete concrete SwitchBFT (`n=4, f=1`) multi-view lifecycle (tentative -> commit slot 0 ->
    view-change gap nullification slot 1 -> cross-view recovery commit slot 2) plus a Corfu/NOPaxos
    (`n=3, f=1`) crash-mode commit, proving non-vacuity of every transition branch and invariant. -/
theorem stephen_nonvacuity_inhabitant :
    stephenNonVacStep1.accepted = true ∧
    stephenNonVacStep2.accepted = true ∧
    stephenNonVacStep3.accepted = true ∧
    stephenNonVacStep4.accepted = true ∧
    stephenNonVacCrashStep.accepted = true ∧
    logGet stephenNonVacStep4.nextState.log 0 = .Committed 1 42 ∧
    logGet stephenNonVacStep4.nextState.log 1 = .Nullified 2 ∧
    logGet stephenNonVacStep4.nextState.log 2 = .Committed 3 77 ∧
    stephenNonVacStep4.nextState.currentView = 3 ∧
    committedPrefixLen stephenNonVacStep4.nextState.log = 1 ∧
    prophecyConsistentBool stephenNonVacStep4.nextState.log stephenNonVacStep4.nextState.prophecy = true ∧
    prophecyConsistentBool stephenNonVacCrashStep.nextState.log stephenNonVacCrashStep.nextState.prophecy = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Flagship Theorem 17 (`stephen_mutant_m01_under_quorum_disproof`, `[]` zero axioms)**:
    Mutant `m01` accepts an under-quorum (`q = 2 < 2f + 1 = 3` in `n = 4, f = 1`) view-change
    merge violating `2 * q > n + f`, whereas `stephenTransition` rejects with `UNDER_QUORUM (1)`. -/
theorem stephen_mutant_m01_under_quorum_disproof :
    stephenM01BuggyQuorumOk 4 1 2 = true ∧
    byzQuorumOk 4 1 2 = false ∧
    ¬ (4 + 1 < 2 * 2) ∧
    (stephenTransition stephenM01State stephenM01Action).accepted = false ∧
    (stephenTransition stephenM01State stephenM01Action).reasonCode = stephenReasonUnderQuorum :=
  ⟨rfl, rfl, by decide, rfl, rfl⟩

/-- **Flagship Theorem 18 (`stephen_mutant_m02_overwrite_nullified_disproof`, `[]` zero axioms)**:
    Mutant `m02` overwrites a `Nullified 1` slot with `Committed 2 99` breaking nullification
    irreversibility and prophecy consistency, whereas `stephenTransition` rejects with
    `NULLIFIED_IRREVERSIBLE (3)`. -/
theorem stephen_mutant_m02_overwrite_nullified_disproof :
    logGet stephenM02State.log 1 = .Nullified 1 ∧
    logGet stephenM02BuggyLog 1 = .Committed 2 99 ∧
    prophecyConsistentBool stephenM02BuggyLog stephenM02State.prophecy = false ∧
    (stephenTransition stephenM02State stephenM02Action).accepted = false ∧
    (stephenTransition stephenM02State stephenM02Action).reasonCode = stephenReasonNullifiedIrreversible :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Flagship Theorem 19 (`stephen_mutant_m03_stale_view_disproof`, `[]` zero axioms)**:
    Mutant `m03` accepts a stale-view sequencer message (`view = 0 < currentView = 2`), whereas
    `stephenTransition` rejects with `STALE_OR_MISMATCH_VIEW (2)` leaving the log untouched. -/
theorem stephen_mutant_m03_stale_view_disproof :
    stephenM03BuggyViewOk 0 2 = true ∧
    (0 < stephenM03State.currentView) ∧
    (stephenTransition stephenM03State stephenM03Action).accepted = false ∧
    (stephenTransition stephenM03State stephenM03Action).reasonCode = stephenReasonStaleView ∧
    (stephenTransition stephenM03State stephenM03Action).nextState = stephenM03State :=
  ⟨rfl, by decide, rfl, rfl, rfl⟩

/-- **Flagship Theorem 20 (`stephen_mutant_m04_skip_prophecy_disproof`, `[]` zero axioms)**:
    Mutant `m04` skips the cross-view prophecy peek during view change and nullifies a slot
    prophesied to `WillCommit 77` (losing a committed request), whereas `stephenTransition`
    rejects with `PROPHECY_VIOLATION (5)`. -/
theorem stephen_mutant_m04_skip_prophecy_disproof :
    prophecyPeek stephenM04State.prophecy 0 = .WillCommit 77 ∧
    prophecyAllowsNullify stephenM04State.prophecy 0 = false ∧
    logGet stephenM04BuggyLog 0 = .Nullified 2 ∧
    prophecyConsistentBool stephenM04BuggyLog stephenM04State.prophecy = false ∧
    (stephenTransition stephenM04State stephenM04Action).accepted = false ∧
    (stephenTransition stephenM04State stephenM04Action).reasonCode = stephenReasonProphecyViolation :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end UnisonBftCert.Proofs
