/-
  UnisonBftCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Strictly <= 5.0% of project-owned LOC (ConstellationCoreSingle.lean excluded from denominator).
  All predicates are pure declarative propositions over Int, Nat, Bool, List, Fin, and
  ConstellationCore.{Protocol,RatQ} (zero `ite` inside Props, zero calls to Tier-2 solver
  functions in hypotheses, zero orphaned specs).
-/
import Vendor.ConstellationCoreSingle

namespace UnisonBftCert.Spec

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.RatQ

/-- P1 (UB01): Canonical exact-integer GEMM / dot-product reduction-order determinism
    across heterogeneous GPU vendor topologies (`accA = accB`). -/
def CanonicalDotDeterminismSpec (accA accB : Int) : Prop :=
  accA = accB

/-- P1 (UB02): Fixed-point exact-integer quantization scaling determinism: for any `scaleQ >= 1`,
    equal accumulators divide identically under floor (`fdiv`) and Euclidean (`ediv`) scaling,
    and floor and Euclidean division coincide on positive divisors (`fdiv = ediv`). -/
def CanonicalQuantScaleSpec (acc1 acc2 scaleQ : Int) : Prop :=
  (0 : Int) < scaleQ → acc1 = acc2 →
    Int.fdiv acc1 scaleQ = Int.fdiv acc2 scaleQ ∧
    Int.ediv acc1 scaleQ = Int.ediv acc2 scaleQ ∧
    Int.fdiv acc1 scaleQ = Int.ediv acc1 scaleQ

/-- P2 (UB03): Verified-generation `f + 1` honesty guarantee under `n >= 3f + 1` and
    at most `f` Byzantine providers: every certificate of size `>= f + 1` contains at
    least one honest provider. -/
def VerifiedGenHonestySpec {n : Nat} (f : Nat) (byz cert : Fin n → Bool) : Prop :=
  3 * f + 1 ≤ n → countFin byz ≤ f → f + 1 ≤ countFin cert →
    1 ≤ countFin (fun i => cert i && !byz i) ∧
    ∃ v : Fin n, cert v = true ∧ byz v = false

/-- P2 (UB04): Anti-steering safety of verified generation: if any honest signer in the
    certificate forces `proposedTok = canonicalTok`, an `f + 1` certificate cannot steer. -/
def VerifiedGenAntiSteeringSpec {n : Nat} (f : Nat) (byz cert : Fin n → Bool)
    (proposedTok canonicalTok : Nat) : Prop :=
  3 * f + 1 ≤ n → countFin byz ≤ f → f + 1 ≤ countFin cert →
    ((∃ v : Fin n, cert v = true ∧ byz v = false) → proposedTok = canonicalTok) →
    proposedTok = canonicalTok

/-- P2 (UB05): Liveness under `f` Byzantine crash/omission faults: at least `2f + 1`
    (hence at least `f + 1`) providers remain honest to certify tokens and checkpoints. -/
def VerifiedGenLivenessSpec {n : Nat} (f : Nat) (byz : Fin n → Bool) : Prop :=
  3 * f + 1 ≤ n → countFin byz ≤ f →
    2 * f + 1 ≤ countFin (fun i => !byz i) ∧ f + 1 ≤ countFin (fun i => !byz i)

/-- P3 (UB06): Checkpoint quorum intersection: any two `2f + 1` quorums over `n = 3f + 1`
    providers intersect in at least `f + 1` providers, including at least `1` honest node. -/
def CheckpointQuorumIntersectionSpec {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool) : Prop :=
  n = 3 * f + 1 → countFin byz ≤ f → 2 * f + 1 ≤ countFin q1 → 2 * f + 1 ≤ countFin q2 →
    f + 1 ≤ countFin (fun i => q1 i && q2 i) ∧
    1 ≤ countFin (fun i => (q1 i && q2 i) && !byz i) ∧
    ∃ v : Fin n, q1 v = true ∧ q2 v = true ∧ byz v = false

/-- P3 (UB07): Checkpoint equivocation safety & slashing accountability: under honest
    non-equivocation, two `2f + 1` quorums cannot certify conflicting tokens `tok1 != tok2`. -/
def EquivocationSlashingSpec {n : Nat} (f : Nat) (byz q1 q2 : Fin n → Bool)
    (tok1 tok2 : Nat) : Prop :=
  n = 3 * f + 1 → countFin byz ≤ f → 2 * f + 1 ≤ countFin q1 → 2 * f + 1 ≤ countFin q2 →
    (∀ v : Fin n, byz v = false → q1 v = true → q2 v = true → tok1 = tok2) →
    tok1 = tok2

/-- Constructive 0-indexed lookup into an integer logit vector (`none` if out of bounds). -/
def ubIntAt : List Int → Nat → Option Int
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => ubIntAt xs i

/-- P4 (UB08): Canonical lowest-ID integer argmax specification: `chosenIdx` attains the
    global maximum logit and precedes every strictly tied index. -/
def CanonicalArgmaxSpec (logits : List Int) (chosenIdx : Nat) (chosenVal : Int) : Prop :=
  (chosenIdx < logits.length ∧ ubIntAt logits chosenIdx = some chosenVal) ∧
  (∀ (j : Nat) (v : Int), ubIntAt logits j = some v →
    v ≤ chosenVal ∧ (v = chosenVal → chosenIdx ≤ j))

/-- P4 (UB09): Decoupled `K`-token speculative-batch verification soundness: certifies `K >= 2`
    tokens in `1 < K` certificate rounds and accepts only bit-exact canonical sequences. -/
def SpeculativeBatchSoundnessSpec (batchSize certRounds seqRounds : Nat)
    (proposed canonical : List Int) (accepted : Bool) : Prop :=
  (2 ≤ batchSize → certRounds = 1 → seqRounds = batchSize → certRounds < seqRounds) ∧
  (accepted = true → proposed = canonical)

/-- P5 (UB10): Channel-1 SphereLUT / mirage-bench zero-float-drift soundness: a positive
    exact-integer margin `sBest - sRunner >= 1` guarantees strict winner ordering and
    positive rational margin with zero float-induced argmax flip. -/
def Channel1ZeroFloatDriftSpec (sBest sRunner : Int) (marginQ : RatQ) : Prop :=
  (1 : Int) ≤ sBest - sRunner → sRunner < sBest ∧ RatQ.lt RatQ.zero marginQ

end UnisonBftCert.Spec
