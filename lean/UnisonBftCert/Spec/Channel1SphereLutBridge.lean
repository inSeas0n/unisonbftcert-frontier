/-
  UnisonBftCert.Spec.Channel1SphereLutBridge — Pillar P5 Tier-2 Model (`UB10`)
  Connects Unison exact-integer BFT verification to Connectome Channel-1 integer lattice
  inference (`SphereLUT` / `lattice_llm_frontier`) and `mirage-bench` zero-float-drift audits
  using `ConstellationCore.{RatQ,LinAlg,CryptoPrim,Protocol}`.
-/
import Vendor.ConstellationCoreSingle
import UnisonBftCert.Spec.SecuritySpec
import UnisonBftCert.Core
import UnisonBftCert.Spec.CanonicalIntLayer
import UnisonBftCert.Spec.VerifiedGenQuorum

namespace UnisonBftCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.Protocol
open ConstellationCore.CryptoPrim

/-- Exact rational integer-logit margin `(sBest - sRunner) / scaleQ` for `scaleQ >= 1`. -/
def exactMarginRatQ (sBest sRunner : Int) (scaleQ : Nat) (hq : 0 < scaleQ) : RatQ :=
  RatQ.mkQ (sBest - sRunner) scaleQ hq

/-- Boolean float-flip detector on exact integer scores: `true` iff runner ties or exceeds best. -/
def integerArgmaxFlip (sBest sRunner : Int) : Bool :=
  decide (sBest ≤ sRunner)

/-- Exact zero-drift SphereLUT dense-vs-packed weight parity check. -/
def sphereLutPackedExactMatch (wDense wPacked : List Int) : Bool :=
  ConstellationCore.CertComb.checkAllZip (fun a b => decide (a = b)) wDense wPacked

/-- Channel-1 Connectome Unison audit gate combining:
    1. Valid `n >= 3f + 1` cluster with `f + 1` verification quorum,
    2. Exact `0`-drift SphereLUT integer weights (`wDense == wPacked`),
    3. Strictly positive integer logit margin (`sBest - sRunner >= 1`). -/
def channel1AuditGate {n : Nat} (f : Nat) (cert : Fin n → Bool)
    (wDense wPacked : List Int) (sBest sRunner : Int) : Bool :=
  decide (3 * f + 1 ≤ n) &&
  decide (f + 1 ≤ countFin cert) &&
  sphereLutPackedExactMatch wDense wPacked &&
  decide ((1 : Int) ≤ sBest - sRunner)

/-- Concrete zero-drift Channel-1 SphereLUT witness parameters. -/
def ch1WitnessBest : Int := 1024
def ch1WitnessRunner : Int := 992
def ch1WitnessScaleQ : Nat := 128

end UnisonBftCert.Spec
