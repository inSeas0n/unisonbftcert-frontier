/-
  UnisonBftCert.Spec.CheckpointEquivocation — Pillar P3 Tier-2 Model (`UB06`, `UB07`, `W3`)
  Models `2f + 1` checkpoint quorums over `n = 3f + 1` providers, Byzantine double-signer
  equivocation slashing, `ConstellationCore.Consensus` election-safety & commit-monotonicity
  bridges, and `ConstellationCore.CryptoPrim` SHA-256 checkpoint digest binding.
-/
import Vendor.ConstellationCoreSingle
import UnisonBftCert.Spec.SecuritySpec
import UnisonBftCert.Core

namespace UnisonBftCert.Spec

open ConstellationCore
open ConstellationCore.Protocol
open ConstellationCore.Consensus
open ConstellationCore.CryptoPrim
open ConstellationCore.WireJson

/-- Decidable `2f + 1` checkpoint quorum predicate over `Fin n → Bool`. -/
def checkpointQuorumAccept {n : Nat} (f : Nat) (q : Fin n → Bool) : Bool :=
  decide (2 * f + 1 ≤ countFin q)

/-- Intersection bitset of two checkpoint quorums `q1` and `q2` (double-signers if conflicting). -/
def quorumIntersectionSet {n : Nat} (q1 q2 : Fin n → Bool) : Fin n → Bool :=
  fun i => q1 i && q2 i

/-- Count of providers appearing in both checkpoint quorums `q1` and `q2`. -/
def quorumIntersectionCount {n : Nat} (q1 q2 : Fin n → Bool) : Nat :=
  countFin (quorumIntersectionSet q1 q2)

/-- Decidable slashing witness: node `v` signed both conflicting checkpoint quorums
    for `tok1 != tok2`. -/
def isSlashableEquivocator {n : Nat} (q1 q2 : Fin n → Bool) (tok1 tok2 : Nat) (v : Fin n) : Bool :=
  q1 v && q2 v && decide (tok1 ≠ tok2)

/-- Canonical big-endian wire encoding of a Unison checkpoint record `(epoch, stepIdx, tokId)`
    using `ConstellationCore.WireJson.writeBE32`. -/
def checkpointWireBytes (epoch stepIdx tokId : Nat) : List Nat :=
  writeBE32 epoch ++ writeBE32 stepIdx ++ writeBE32 tokId

/-- Canonical SHA-256 digest of a Unison checkpoint record (`ConstellationCore.CryptoPrim`). -/
def checkpointDigest (epoch stepIdx tokId : Nat) : Digest256 :=
  sha256Bytes (checkpointWireBytes epoch stepIdx tokId)

/-- Operational Unison checkpoint chain state for `ConstellationCore.Protocol.TransSys`
    and `ConstellationCore.Consensus.commit_mono_no_rollback`. -/
structure CheckpointChainState where
  epoch : Nat
  commitStep : Nat
  lastTok : Nat
  deriving DecidableEq, Repr

/-- Operational single-step transition advancing a certified checkpoint chain monotonically
    (never embeds safety conclusions as step preconditions). -/
inductive CheckpointStep : CheckpointChainState → CheckpointChainState → Prop where
  | advance (s : CheckpointChainState) (nextTok : Nat) :
      CheckpointStep s ⟨s.epoch + 1, s.commitStep + 1, nextTok⟩
  | batchAdvance (s : CheckpointChainState) (k nextTok : Nat) (hk : 1 ≤ k) :
      CheckpointStep s ⟨s.epoch + 1, s.commitStep + k, nextTok⟩

/-- Transition system for Unison checkpoint chains (`ConstellationCore.Protocol.TransSys`). -/
def checkpointTransSys : TransSys CheckpointChainState :=
  { init := fun s => s.epoch = 0 ∧ s.commitStep = 0
    step := CheckpointStep }

/-- Concrete `W3` witness (`verify_unisonbft_z3.py`): `n = 4, f = 1`, `q1 = {0,1,2}`,
    `q2 = {0,1,3}` (`|q1| = |q2| = 3 = 2f + 1`), intersection `{0,1}` has size `2 >= f + 1`. -/
def w3Byz : Fin 4 → Bool :=
  fun i => decide (i.val = 0)

def w3Quorum1 : Fin 4 → Bool :=
  fun i => decide (i.val = 0) || decide (i.val = 1) || decide (i.val = 2)

def w3Quorum2 : Fin 4 → Bool :=
  fun i => decide (i.val = 0) || decide (i.val = 1) || decide (i.val = 3)

end UnisonBftCert.Spec
