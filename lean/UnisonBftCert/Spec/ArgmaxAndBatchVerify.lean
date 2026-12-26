/-
  UnisonBftCert.Spec.ArgmaxAndBatchVerify — Pillar P4 Tier-2 Model (`UB08`, `UB09`, `RT4`)
  Models canonical lowest-ID integer argmax via BOTH left-to-right and right-to-left scans
  over arbitrary logit lists (plus 3-logit `UB08`), and decoupled `K`-token speculative-batch
  verification using `ConstellationCore.CertComb.checkAllZip`.
-/
import Vendor.ConstellationCoreSingle
import UnisonBftCert.Spec.SecuritySpec
import UnisonBftCert.Core

namespace UnisonBftCert.Spec

open ConstellationCore.CertComb

/-- Exact 3-logit left-to-right lowest-ID argmax (`UB08` in `verify_unisonbft_z3.py`). -/
def pickLR3 (l0 l1 l2 : Int) : Nat :=
  match decide (l1 ≤ l0) with
  | true =>
    match decide (l2 ≤ l0) with
    | true => 0
    | false => 2
  | false =>
    match decide (l2 ≤ l1) with
    | true => 1
    | false => 2

/-- Exact 3-logit right-to-left lowest-ID argmax (`UB08` in `verify_unisonbft_z3.py`). -/
def pickRL3 (l0 l1 l2 : Int) : Nat :=
  match decide (l1 < l2) with
  | true =>
    match decide (l0 < l2) with
    | true => 2
    | false => 0
  | false =>
    match decide (l0 < l1) with
    | true => 1
    | false => 0

/-- Selected logit value for 3-logit argmax index. -/
def valPick3 (l0 l1 l2 : Int) (idx : Nat) : Int :=
  match idx with
  | 0 => l0
  | 1 => l1
  | _ + 2 => l2

/-- Left-to-right lowest-ID argmax accumulator over arbitrary integer logit tail.
    Strict `>` update ensures ties always retain the strictly smaller index. -/
def argmaxLRAux (bestIdx : Nat) (bestVal : Int) (curIdx : Nat) : List Int → Nat × Int
  | [] => (bestIdx, bestVal)
  | v :: vs =>
    match decide (bestVal < v) with
    | true => argmaxLRAux curIdx v (curIdx + 1) vs
    | false => argmaxLRAux bestIdx bestVal (curIdx + 1) vs

/-- Canonical left-to-right lowest-ID integer argmax for non-empty logit list `x :: xs`. -/
def argmaxLR (x : Int) (xs : List Int) : Nat × Int :=
  argmaxLRAux 0 x 1 xs

/-- Right-to-left lowest-ID argmax over arbitrary non-empty logit list `x :: xs` shifted by `base`.
    Non-strict `<=` when comparing head `x` against tail optimum keeps lower index `base` on ties. -/
def argmaxRLFrom (base : Nat) (x : Int) : List Int → Nat × Int
  | [] => (base, x)
  | y :: ys =>
    let tailBest := argmaxRLFrom (base + 1) y ys
    match decide (tailBest.2 ≤ x) with
    | true => (base, x)
    | false => tailBest

/-- Canonical right-to-left lowest-ID integer argmax for non-empty logit list `x :: xs`. -/
def argmaxRL (x : Int) (xs : List Int) : Nat × Int :=
  argmaxRLFrom 0 x xs

/-- Decoupled `K`-token speculative-batch exact verifier (`ConstellationCore.CertComb.checkAllZip`).
    Accepts iff lengths match and every token index `k ∈ [0, K)` matches canonical exact inference. -/
def verifySpecBatch (proposed canonical : List Int) : Bool :=
  checkAllZip (fun a b => decide (a = b)) proposed canonical

/-- Certificate round count for decoupled `K`-token verified generation (`1` round per batch). -/
def specBatchCertRounds : Nat := 1

/-- Sequential per-token consensus round count (`K` rounds for `K` tokens). -/
def seqTokenRounds (batchSize : Nat) : Nat := batchSize

end UnisonBftCert.Spec
