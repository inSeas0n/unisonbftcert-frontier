/-
  UnisonBftCert.Spec.VerifiedGenQuorum — Pillar P2 Tier-2 Model (`UB03`, `UB04`, `UB05`, `W1`)
  Models `n >= 3f + 1` heterogeneous inference providers with at most `f` Byzantine nodes,
  `f + 1` verified-generation certificates, anti-steering enforcement, and crash/omission liveness.
-/
import Vendor.ConstellationCoreSingle
import UnisonBftCert.Spec.SecuritySpec
import UnisonBftCert.Core

namespace UnisonBftCert.Spec

open ConstellationCore.Protocol

/-- Cluster BFT configuration parameters `(n, f)` with standard `n >= 3f + 1` admissibility. -/
structure BftCluster where
  n : Nat
  f : Nat
  deriving DecidableEq, Repr

/-- Decidable check that a cluster satisfies the BFT threshold `3f + 1 <= n`. -/
def bftClusterValid (c : BftCluster) : Bool :=
  decide (3 * c.f + 1 ≤ c.n)

/-- Decidable verified-generation certificate acceptance (`|C| >= f + 1` and `|C| <= n`). -/
def verifiedGenCertAccept {n : Nat} (f : Nat) (cert : Fin n → Bool) : Bool :=
  decide (f + 1 ≤ countFin cert)

/-- Decidable cardinality-level verified-generation certificate check (`UB03`). -/
def verifiedGenCardAccept (n f certSz : Nat) : Bool :=
  decide (3 * f + 1 ≤ n) && decide (f + 1 ≤ certSz) && decide (certSz ≤ n)

/-- Count of honest providers (`!byz`) inside a certificate bitset `cert`. -/
def honestSignersInCert {n : Nat} (byz cert : Fin n → Bool) : Nat :=
  countFin (fun i => cert i && !byz i)

/-- Count of all honest providers (`!byz`) in an `n`-node cluster. -/
def totalHonestNodes {n : Nat} (byz : Fin n → Bool) : Nat :=
  countFin (fun i => !byz i)

/-- Concrete `W1` witness (`verify_unisonbft_z3.py`): `n = 7, f = 2`, `2` Byzantine nodes
    at indices `0, 1`, sub-threshold certificate `|C| = f = 2` (all-Byzantine) steering
    token `99 != 7`. -/
def w1Cluster : BftCluster := ⟨7, 2⟩

def w1Byz : Fin 7 → Bool :=
  fun i => decide (i.val < 2)

def w1SubCert : Fin 7 → Bool :=
  fun i => decide (i.val < 2)

def w1ValidCert : Fin 7 → Bool :=
  fun i => decide (i.val < 3)

def w1ProposedSteered : Nat := 99
def w1CanonicalTok : Nat := 7

end UnisonBftCert.Spec
