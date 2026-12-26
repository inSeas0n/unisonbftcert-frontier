/-
  UnisonBftCert.Spec.CanonicalIntLayer — Pillar P1 Tier-2 Model (`UB01`, `UB02`, `W2`)
  Models heterogeneous GPU vendor reduction trees (NVIDIA warp-tree, AMD wavefront-tree,
  TPU systolic chain, reversed reduction) over exact integers (`ConstellationCore.LinAlg`)
  and exact fixed-point quantization scaling (`y = floor((sum w_j x_j) / Q)`).
-/
import Vendor.ConstellationCoreSingle
import UnisonBftCert.Spec.SecuritySpec
import UnisonBftCert.Core

namespace UnisonBftCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-- Arbitrary binary reduction tree modeling vendor-specific parallel GEMM / dot-product
    summation topologies across heterogeneous GPU architectures. -/
inductive RedTree where
  | leaf (v : Int)
  | node (left right : RedTree)
  deriving DecidableEq, Repr

/-- Exact integer evaluation of a binary reduction tree. -/
def RedTree.eval : RedTree → Int
  | .leaf v => v
  | .node l r => l.eval + r.eval

/-- In-order leaf sequence of a binary reduction tree. -/
def RedTree.flatten : RedTree → List Int
  | .leaf v => [v]
  | .node l r => l.flatten ++ r.flatten

/-- Left-associated linear reduction tree (e.g., systolic left-to-right accumulation). -/
def leftTreeFrom : Int → List Int → RedTree
  | acc, [] => .leaf acc
  | acc, x :: xs => leftTreeFrom_aux (.leaf acc) (x :: xs)
where
  leftTreeFrom_aux : RedTree → List Int → RedTree
    | t, [] => t
    | t, y :: ys => leftTreeFrom_aux (.node t (.leaf y)) ys

/-- Right-associated linear reduction tree (e.g., right-to-left warp reduction). -/
def rightTreeFrom : List Int → RedTree
  | [] => .leaf 0
  | [x] => .leaf x
  | x :: xs => .node (.leaf x) (rightTreeFrom xs)

/-- Exact pairwise product list for integer linear layer `w · x`. -/
def prodTermsList : List Int → List Int → List Int
  | [], _ => []
  | w :: ws, xs =>
    match xs with
    | [] => []
    | x :: xs' => (w * x) :: prodTermsList ws xs'

/-- Canonical exact-integer fixed-point floor quantization `floor(acc / Q)` for `Q >= 1`. -/
def quantFloor (acc scaleQ : Int) : Int :=
  Int.fdiv acc scaleQ

/-- Canonical exact-integer Euclidean quantization `ediv(acc, Q)` for `Q >= 1`. -/
def quantEdiv (acc scaleQ : Int) : Int :=
  Int.ediv acc scaleQ

/-- Canonical exact-integer linear layer output: floor-scaled exact dot product. -/
def canonicalIntLayer (ws xs : List Int) (scaleQ : Int) : Int :=
  quantFloor (dotIntList ws xs) scaleQ

/-- Reverse-accumulated exact-integer linear layer output (heterogeneous vendor order). -/
def reversedIntLayer (ws xs : List Int) (scaleQ : Int) : Int :=
  quantFloor (dotIntList ws.reverse xs.reverse) scaleQ

/-- Exact 3-term vendor A tree `((w1*x1) + (w2*x2)) + (w3*x3)` (`UB01`). -/
def dot3VendorA (w1 w2 w3 x1 x2 x3 : Int) : Int :=
  ((w1 * x1) + (w2 * x2)) + (w3 * x3)

/-- Exact 3-term vendor B tree `(w3*x3) + ((w2*x2) + (w1*x1))` (`UB01`). -/
def dot3VendorB (w1 w2 w3 x1 x2 x3 : Int) : Int :=
  (w3 * x3) + ((w2 * x2) + (w1 * x1))

/-- Concrete `W2` witness constants (`verify_unisonbft_z3.py`):
    exact int `10*100 + 0 + 0 = 1000` on both trees vs. drifted FP replica `1000 != 1001`. -/
def w2AccA : Int := dot3VendorA 10 0 0 100 0 0
def w2AccB : Int := dot3VendorB 10 0 0 100 0 0
def w2FpA : Int := 1000
def w2FpB : Int := 1001

end UnisonBftCert.Spec
