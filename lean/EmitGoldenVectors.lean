/-
  EmitGoldenVectors — Deterministic Pure-Init Lean 4.37.0 Golden-Vector Generator (`arXiv:2612.08359`)
  Emits 128 balanced exact-integer / exact-rational golden vectors across 8 families (16 each) using
  `ConstellationCore.{RatQ,LinAlg,CryptoPrim,WireJson}`:
    1. p1_canonical_dot_and_quant       (16 vectors: W2 + arbitrary dot/quant floor & ediv parity)
    2. p2_verified_gen_quorum           (16 vectors: W1 sub-threshold reject + f+1 accept clusters)
    3. p2_anti_steering_and_liveness    (16 vectors: anti-steering & crash/omission liveness checks)
    4. p3_checkpoint_quorum_intersection(16 vectors: W3 + larger clusters + sub-quorum rejects)
    5. p3_equivocation_slashing_digest  (16 vectors: double-signer slashing + live SHA-256 parity)
    6. p4_canonical_lowest_id_argmax    (16 vectors: ties, negatives, LR == RL reduction invariance)
    7. p4_speculative_batch_verify      (16 vectors: K-token batches + RT4 single-token poisoning)
    8. p5_channel1_spherelut_bridge     (16 vectors: SphereLUT 0-drift weights + integer margins)

  CLI: `lake exe emit_golden_vectors --stdout`, `lake exe emit_golden_vectors --stephen --stdout`,
  or `lake env lean --run EmitGoldenVectors.lean --stdout`.
-/
import UnisonBftCert
import EmitStephenVectors

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CryptoPrim
open ConstellationCore.WireJson
open UnisonBftCert.Spec

/-! ### 1. Canonical JSON Formatting Helpers (`ConstellationCore.WireJson`) -/

private def ubFmtRat (n : Int) (d : Nat) : String :=
  let r := RatQ.reduce (RatQ.mkNorm n d)
  jArr [jInt r.num, jNat r.den]

private def ubFmtIntList (xs : List Int) : String :=
  jArr (xs.map jInt)

private def ubFmtNatList (xs : List Nat) : String :=
  jArr (xs.map jNat)

private def ubFmtBoolList (bs : List Bool) : String :=
  jArr (bs.map jBool)

private def ubPad3 (n : Nat) : String :=
  if n < 10 then "00" ++ toString n
  else if n < 100 then "0" ++ toString n
  else toString n

private def ubVecObj (idx : Nat) (family inputJson expectedJson : String) : String :=
  "  " ++ jObj [
    jField "id" (jStr ("ub_" ++ ubPad3 idx)),
    jField "family" (jStr family),
    jField "input" inputJson,
    jField "expected" expectedJson
  ]

private def ubCountTrue : List Bool → Nat
  | [] => 0
  | true :: xs => 1 + ubCountTrue xs
  | false :: xs => ubCountTrue xs

private def ubZipAnd : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a && b) :: ubZipAnd as bs

private def ubZipAndNot : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a && !b) :: ubZipAndNot as bs

private def ubSlashIndicesAux (idx : Nat) : List Bool → List Bool → List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    if a && b then idx :: ubSlashIndicesAux (idx + 1) as bs
    else ubSlashIndicesAux (idx + 1) as bs

private def ubFirstMismatchAux (idx : Nat) : List Int → List Int → Int
  | [], [] => -1
  | [], _ :: _ => (idx : Int)
  | _ :: _, [] => (idx : Int)
  | a :: as, b :: bs =>
    if decide (a = b) then ubFirstMismatchAux (idx + 1) as bs
    else (idx : Int)

private def ubSecondBestAux (skipIdx curIdx : Nat) (hasVal : Bool) (best : Int) : List Int → Option Int
  | [] => if hasVal then some best else none
  | v :: vs =>
    if curIdx = skipIdx then
      ubSecondBestAux skipIdx (curIdx + 1) hasVal best vs
    else if !hasVal || decide (best < v) then
      ubSecondBestAux skipIdx (curIdx + 1) true v vs
    else
      ubSecondBestAux skipIdx (curIdx + 1) hasVal best vs

/-! ### 2. Family 1 (`p1_canonical_dot_and_quant`, 16 Vectors) -/

private def fam1Cases : List (List Int × List Int × Int) := [
  -- 0: Exact W2 witness (10*100 = 1000)
  ([10, 0, 0], [100, 0, 0], 1),
  ([10, 0, 0], [100, 0, 0], 8),
  ([127, -128, 64], [32, -16, 8], 16),
  ([127, -128, 64], [32, -16, 8], 128),
  ([-7, 13, -5, 19], [11, -3, 17, -2], 4),
  ([-7, 13, -5, 19], [11, -3, 17, -2], 7),
  ([1, 2, 3, 4, 5, 6], [6, 5, 4, 3, 2, 1], 10),
  ([1, -1, 1, -1, 1, -1], [100, 100, 100, 100, 100, 100], 16),
  ([-128, -128, -128, -128], [127, 127, 127, 127], 256),
  ([127, 127, 127, 127], [127, 127, 127, 127], 127),
  ([42, -17, 88, -33, 55, -21, 9, -4], [3, 7, -2, 5, -11, 13, -17, 19], 32),
  ([42, -17, 88, -33, 55, -21, 9, -4], [3, 7, -2, 5, -11, 13, -17, 19], 64),
  ([-1, -1, -1], [1, 1, 1], 2),
  ([-5, 2, -3], [3, 1, 2], 5),
  ([1000, -999, 500, -499], [1, 1, 1, 1], 2),
  ([64, 32, 16, 8, 4, 2, 1], [1, 2, 4, 8, 16, 32, 64], 128)
]

private def emitFam1 : List String :=
  (List.range fam1Cases.length).zip fam1Cases |>.map fun (i, (ws, xs, q)) =>
    let dFwd := dotIntList ws xs
    let dRev := dotIntList ws.reverse xs.reverse
    let qFloor := quantFloor dFwd q
    let qEdiv := quantEdiv dFwd q
    let qNat := q.toNat
    let inp := jObj [
      jField "ws" (ubFmtIntList ws),
      jField "xs" (ubFmtIntList xs),
      jField "scale_q" (jInt q)
    ]
    let exp := jObj [
      jField "dot_forward" (jInt dFwd),
      jField "dot_reversed" (jInt dRev),
      jField "dot_match" (jBool (decide (dFwd = dRev))),
      jField "quant_floor" (jInt qFloor),
      jField "quant_ediv" (jInt qEdiv),
      jField "exact_rat" (ubFmtRat dFwd qNat)
    ]
    ubVecObj (i + 1) "p1_canonical_dot_and_quant" inp exp

/-! ### 3. Family 2 (`p2_verified_gen_quorum`, 16 Vectors) -/

private def fam2Cases : List (Nat × Nat × List Bool × List Bool) := [
  -- 0: Exact W1 sub-threshold (n=7, f=2, |B|=2, |C|=2 -> reject, 0 honest)
  (7, 2, [true, true, false, false, false, false, false],
         [true, true, false, false, false, false, false]),
  -- 1: Exact W1 repaired (n=7, f=2, |B|=2, |C|=3=f+1 -> accept, 1 honest)
  (7, 2, [true, true, false, false, false, false, false],
         [true, true, true, false, false, false, false]),
  -- 2..7: Valid n=4 (f=1) clusters
  (4, 1, [true, false, false, false], [true, true, false, false]),
  (4, 1, [true, false, false, false], [false, true, true, false]),
  (4, 1, [true, false, false, false], [true, false, false, false]),
  (4, 1, [false, false, false, true], [true, true, true, true]),
  (4, 1, [false, true, false, false], [false, true, false, false]),
  (4, 1, [false, false, false, false], [true, true, false, false]),
  -- 8..11: Valid n=10 (f=3) & n=13 (f=4) clusters
  (10, 3, [true, true, true, false, false, false, false, false, false, false],
          [true, true, true, true, false, false, false, false, false, false]),
  (10, 3, [true, true, true, false, false, false, false, false, false, false],
          [true, true, true, false, false, false, false, false, false, false]),
  (13, 4, [true, true, true, true, false, false, false, false, false, false, false, false, false],
          [true, true, true, true, true, false, false, false, false, false, false, false, false]),
  (13, 4, [true, true, true, true, false, false, false, false, false, false, false, false, false],
          [false, false, false, false, true, true, true, true, true, false, false, false, false]),
  -- 12..15: Invalid clusters (n < 3f+1) or excess Byzantine (|B| > f)
  (3, 1, [true, false, false], [true, true, false]),
  (6, 2, [true, true, false, false, false, false], [true, true, true, false, false, false]),
  (4, 1, [true, true, false, false], [true, true, false, false]),
  (7, 2, [true, true, true, false, false, false, false], [true, true, true, false, false, false, false])
]

private def emitFam2 : List String :=
  (List.range fam2Cases.length).zip fam2Cases |>.map fun (i, (n, f, byz, cert)) =>
    let clusterOk := decide (3 * f + 1 ≤ n)
    let byzCnt := ubCountTrue byz
    let certCnt := ubCountTrue cert
    let honInCert := ubCountTrue (ubZipAndNot cert byz)
    let certAcc := clusterOk && decide (f + 1 ≤ certCnt) && decide (certCnt ≤ n)
    let faultOk := decide (byzCnt ≤ f)
    let honGuar := clusterOk && faultOk && certAcc && decide (1 ≤ honInCert)
    let inp := jObj [
      jField "n" (jNat n),
      jField "f" (jNat f),
      jField "byz_mask" (ubFmtBoolList byz),
      jField "cert_mask" (ubFmtBoolList cert)
    ]
    let exp := jObj [
      jField "cluster_valid" (jBool clusterOk),
      jField "fault_bound_ok" (jBool faultOk),
      jField "byz_count" (jNat byzCnt),
      jField "cert_count" (jNat certCnt),
      jField "honest_in_cert" (jNat honInCert),
      jField "cert_accepted" (jBool certAcc),
      jField "honesty_guaranteed" (jBool honGuar)
    ]
    ubVecObj (i + 17) "p2_verified_gen_quorum" inp exp

/-! ### 4. Family 3 (`p2_anti_steering_and_liveness`, 16 Vectors) -/

private def fam3Cases : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  -- (n, f, B, certSz, proposedTok, canonicalTok)
  (7, 2, 2, 2, 99, 7),    -- 0: W1 sub-threshold steering attempt (cert rejected)
  (7, 2, 2, 3, 7, 7),     -- 1: W1 valid f+1 cert on canonical token
  (7, 2, 2, 3, 99, 7),    -- 2: Anti-steering blocks mismatched token under f+1
  (4, 1, 1, 2, 42, 42),
  (4, 1, 1, 2, 43, 42),
  (4, 1, 0, 2, 11, 11),
  (4, 1, 2, 2, 99, 11),   -- 6: Excess faults B=2 > f=1
  (1, 0, 0, 1, 5, 5),     -- 7: f=0 base case
  (10, 3, 3, 4, 128, 128),
  (10, 3, 3, 3, 999, 128),
  (10, 3, 2, 7, 128, 128),
  (13, 4, 4, 5, 314, 314),
  (13, 4, 4, 4, 271, 314),
  (16, 5, 5, 6, 1024, 1024),
  (16, 5, 6, 6, 2048, 1024),
  (8, 2, 2, 3, 77, 77)    -- 15: n > 3f+1 slack cluster
]

private def emitFam3 : List String :=
  (List.range fam3Cases.length).zip fam3Cases |>.map fun (i, (n, f, bCnt, certSz, pTok, cTok)) =>
    let clusterOk := decide (3 * f + 1 ≤ n)
    let faultOk := decide (bCnt ≤ f) && decide (bCnt ≤ n)
    let honTotal := n - bCnt
    let live2f1 := clusterOk && faultOk && decide (2 * f + 1 ≤ honTotal)
    let liveF1 := clusterOk && faultOk && decide (f + 1 ≤ honTotal)
    let certAcc := verifiedGenCardAccept n f certSz
    let tokMatches := decide (pTok = cTok)
    let validOutput := certAcc && faultOk && tokMatches
    let inp := jObj [
      jField "n" (jNat n),
      jField "f" (jNat f),
      jField "byz_count" (jNat bCnt),
      jField "cert_count" (jNat certSz),
      jField "proposed_tok" (jNat pTok),
      jField "canonical_tok" (jNat cTok)
    ]
    let exp := jObj [
      jField "cluster_valid" (jBool clusterOk),
      jField "fault_bound_ok" (jBool faultOk),
      jField "honest_total" (jNat honTotal),
      jField "liveness_2f1_ok" (jBool live2f1),
      jField "liveness_f1_ok" (jBool liveF1),
      jField "cert_accept" (jBool certAcc),
      jField "valid_canonical_cert" (jBool validOutput)
    ]
    ubVecObj (i + 33) "p2_anti_steering_and_liveness" inp exp

/-! ### 5. Family 4 (`p3_checkpoint_quorum_intersection`, 16 Vectors) -/

private def fam4Cases : List (Nat × Nat × List Bool × List Bool × List Bool) := [
  -- 0: Exact W3 witness (n=4, f=1, q1={0,1,2}, q2={0,1,3} => inter=2, honest=1)
  (4, 1, [true, false, false, false],
         [true, true, true, false],
         [true, true, false, true]),
  (4, 1, [true, false, false, false],
         [true, true, true, false],
         [false, true, true, true]),
  (4, 1, [false, false, false, true],
         [true, true, true, false],
         [true, false, true, true]),
  (4, 1, [false, false, false, false],
         [true, true, true, true],
         [true, true, true, false]),
  -- 4..7: n=7, f=2 valid 2f+1=5 quorums
  (7, 2, [true, true, false, false, false, false, false],
         [true, true, true, true, true, false, false],
         [true, true, true, false, false, true, true]),
  (7, 2, [true, true, false, false, false, false, false],
         [true, true, true, true, true, false, false],
         [false, false, true, true, true, true, true]),
  (7, 2, [false, false, false, false, false, true, true],
         [true, true, true, true, true, false, false],
         [true, true, true, false, false, true, true]),
  (7, 2, [true, false, true, false, false, false, false],
         [true, true, true, true, true, true, false],
         [false, true, true, true, true, true, true]),
  -- 8..11: n=10 (f=3, 2f+1=7) and n=13 (f=4, 2f+1=9) valid quorums
  (10, 3, [true, true, true, false, false, false, false, false, false, false],
          [true, true, true, true, true, true, true, false, false, false],
          [true, true, true, true, false, false, false, true, true, true]),
  (10, 3, [true, true, true, false, false, false, false, false, false, false],
          [false, false, false, true, true, true, true, true, true, true],
          [true, true, true, true, true, true, true, false, false, false]),
  (13, 4, [true, true, true, true, false, false, false, false, false, false, false, false, false],
          [true, true, true, true, true, true, true, true, true, false, false, false, false],
          [true, true, true, true, true, false, false, false, false, true, true, true, true]),
  (1, 0, [false], [true], [true]),
  -- 12..15: Sub-quorum failure controls (|q1| or |q2| < 2f+1)
  (4, 1, [true, false, false, false],
         [true, true, false, false],
         [false, false, true, true]),
  (4, 1, [true, false, false, false],
         [true, true, false, false],
         [true, false, true, false]),
  (7, 2, [true, true, false, false, false, false, false],
         [true, true, true, true, false, false, false],
         [true, true, false, false, true, true, false]),
  (10, 3, [true, true, true, false, false, false, false, false, false, false],
          [true, true, true, true, true, true, false, false, false, false],
          [true, true, true, false, false, false, true, true, true, false])
]

private def emitFam4 : List String :=
  (List.range fam4Cases.length).zip fam4Cases |>.map fun (i, (n, f, byz, q1, q2)) =>
    let q1Ok := decide (n = 3 * f + 1) && decide (2 * f + 1 ≤ ubCountTrue q1)
    let q2Ok := decide (n = 3 * f + 1) && decide (2 * f + 1 ≤ ubCountTrue q2)
    let interMask := ubZipAnd q1 q2
    let interCnt := ubCountTrue interMask
    let honInter := ubCountTrue (ubZipAndNot interMask byz)
    let inp := jObj [
      jField "n" (jNat n),
      jField "f" (jNat f),
      jField "byz_mask" (ubFmtBoolList byz),
      jField "q1_mask" (ubFmtBoolList q1),
      jField "q2_mask" (ubFmtBoolList q2)
    ]
    let exp := jObj [
      jField "q1_valid" (jBool q1Ok),
      jField "q2_valid" (jBool q2Ok),
      jField "inter_count" (jNat interCnt),
      jField "honest_in_inter" (jNat honInter),
      jField "inter_ge_f_plus_1" (jBool (decide (f + 1 ≤ interCnt))),
      jField "honest_inter_ge_1" (jBool (decide (1 ≤ honInter)))
    ]
    ubVecObj (i + 49) "p3_checkpoint_quorum_intersection" inp exp

/-! ### 6. Family 5 (`p3_equivocation_slashing_digest`, 16 Vectors) -/

private def fam5Cases : List (Nat × Nat × Nat × Nat × List Bool × List Bool) := [
  -- (epoch, step_idx, tok1, tok2, q1_mask, q2_mask)
  (0, 0, 7, 99, [true, true, true, false], [true, true, false, true]),
  (1, 0, 7, 7, [true, true, true, false], [true, true, false, true]),
  (1, 4, 42, 43, [true, true, true, false], [false, true, true, true]),
  (2, 8, 100, 200, [true, true, true, true], [true, true, true, false]),
  (3, 16, 128, 128, [true, false, true, true], [true, true, false, true]),
  (4, 32, 0, 1, [true, true, true, true, true, false, false],
                [true, true, true, false, false, true, true]),
  (5, 64, 512, 513, [true, true, true, true, true, false, false],
                    [false, false, true, true, true, true, true]),
  (6, 100, 999, 999, [true, true, true, true, true, true, true],
                     [true, true, true, true, true, false, false]),
  (7, 127, 1024, 2048, [true, true, false, false], [false, false, true, true]),
  (8, 255, 65535, 65536, [true, true, true, false], [true, false, true, true]),
  (9, 1024, 31415, 27182, [true, true, true, true, true, true, true, false, false, false],
                          [true, true, true, true, false, false, false, true, true, true]),
  (10, 2048, 777, 777, [true, true, true, true, true, true, true, false, false, false],
                       [false, false, false, true, true, true, true, true, true, true]),
  (11, 4096, 12345, 54321, [true, false, false, true], [true, false, false, true]),
  (12, 8192, 0, 0, [true, true, true, false], [true, true, true, false]),
  (13, 9999, 8888, 8889, [false, true, true, true], [true, true, true, false]),
  (42, 1337, 2612, 8359, [true, true, true, true], [true, true, true, true])
]

private def emitFam5 : List String :=
  (List.range fam5Cases.length).zip fam5Cases |>.map fun (i, (ep, st, t1, t2, q1, q2)) =>
    let conflict := decide (t1 ≠ t2)
    let slashIdx := if conflict then ubSlashIndicesAux 0 q1 q2 else []
    let d1 := checkpointDigest ep st t1
    let d2 := checkpointDigest ep st t2
    let inp := jObj [
      jField "epoch" (jNat ep),
      jField "step_idx" (jNat st),
      jField "tok1" (jNat t1),
      jField "tok2" (jNat t2),
      jField "q1_mask" (ubFmtBoolList q1),
      jField "q2_mask" (ubFmtBoolList q2)
    ]
    let exp := jObj [
      jField "conflict" (jBool conflict),
      jField "slashable_indices" (ubFmtNatList slashIdx),
      jField "slashable_count" (jNat slashIdx.length),
      jField "digest_tok1_hex" (jStr (digestToHex d1)),
      jField "digest_tok2_hex" (jStr (digestToHex d2)),
      jField "digests_equal" (jBool (digestEq d1 d2))
    ]
    ubVecObj (i + 65) "p3_equivocation_slashing_digest" inp exp

/-! ### 7. Family 6 (`p4_canonical_lowest_id_argmax`, 16 Vectors) -/

private def fam6Cases : List (Int × List Int) := [
  (50, [10, 50]),                        -- 0: tie between idx 0 and idx 2 -> 0
  (10, [50, 50]),                        -- 1: tie between idx 1 and idx 2 -> 1
  (10, [20, 30]),                        -- 2: strictly ascending -> 2
  (30, [20, 10]),                        -- 3: strictly descending -> 0
  (-100, [-50, -50, -75]),               -- 4: all-negative tie -> 1
  (-10, [-20, -30, -40]),                -- 5: all-negative descending -> 0
  (0, [0, 0, 0, 0]),                     -- 6: all-zero tie -> 0
  (1000, [1000, 999]),                   -- 7: W2 exact tie -> 0
  (1000, [1001, 999]),                   -- 8: W2 FP-drift flip -> 1
  (-9999, [-9999, -9998, -9998, -10000]),-- 9: negative tie at idx 2,3 -> 2
  (7, [8, 9, 10, 11, 12, 13, 14]),       -- 10: 8-logit ascending -> 7
  (14, [13, 12, 11, 10, 9, 8, 7]),       -- 11: 8-logit descending -> 0
  (100, [200, 300, 300, 200, 100]),      -- 12: symmetric peak tie -> 2
  (-5, [0, -1, 0, -2, 0]),               -- 13: three-way zero tie -> 1
  (1024, [992, 1023, 1024, 512]),        -- 14: SphereLUT scale tie -> 0
  (42, [])                               -- 15: singleton vocab -> 0
]

private def emitFam6 : List String :=
  (List.range fam6Cases.length).zip fam6Cases |>.map fun (i, (hd, tl)) =>
    let logits := hd :: tl
    let lr := argmaxLR hd tl
    let rl := argmaxRL hd tl
    let margin :=
      match ubSecondBestAux lr.1 0 false 0 logits with
      | some sb => lr.2 - sb
      | none => 0
    let inp := jObj [jField "logits" (ubFmtIntList logits)]
    let exp := jObj [
      jField "lr_idx" (jNat lr.1),
      jField "lr_val" (jInt lr.2),
      jField "rl_idx" (jNat rl.1),
      jField "rl_val" (jInt rl.2),
      jField "lr_eq_rl" (jBool (decide (lr = rl))),
      jField "runner_up_margin" (jInt margin)
    ]
    ubVecObj (i + 81) "p4_canonical_lowest_id_argmax" inp exp

/-! ### 8. Family 7 (`p4_speculative_batch_verify`, 16 Vectors) -/

private def fam7Cases : List (List Int × List Int) := [
  -- 0..9: Clean speculative batches (accepted, 1 < K rounds for K >= 2)
  ([7, 8], [7, 8]),
  ([7, 8, 12], [7, 8, 12]),
  ([1, 2, 3, 4], [1, 2, 3, 4]),
  ([10, 20, 30, 40, 50], [10, 20, 30, 40, 50]),
  ([0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7]),
  ([99, 98, 97, 96, 95, 94, 93, 92], [99, 98, 97, 96, 95, 94, 93, 92]),
  ([42], [42]),  -- K=1: accepted, round_reduction_ok = false
  ([5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5]),
  ([100, 200, 300, 400, 500, 600, 700, 800, 900, 1000],
   [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000]),
  ([3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8],
   [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8]),
  -- 10..15: RT4 poisoned batches (start, middle, end, negative, length mismatch)
  ([7, 99, 12], [7, 8, 12]),
  ([99, 8, 12], [7, 8, 12]),
  ([7, 8, 99], [7, 8, 12]),
  ([0, 1, 2, 3, 4, 5, 6, 999], [0, 1, 2, 3, 4, 5, 6, 7]),
  ([1, 2, 3], [1, 2, 3, 4]),
  ([1, 2, 3, 4], [1, 2, 3])
]

private def emitFam7 : List String :=
  (List.range fam7Cases.length).zip fam7Cases |>.map fun (i, (prop, canon)) =>
    let k := prop.length
    let acc := verifySpecBatch prop canon
    let redOk := decide (2 ≤ k)
    let mism := ubFirstMismatchAux 0 prop canon
    let inp := jObj [
      jField "proposed" (ubFmtIntList prop),
      jField "canonical" (ubFmtIntList canon)
    ]
    let exp := jObj [
      jField "batch_size" (jNat k),
      jField "cert_rounds" (jNat specBatchCertRounds),
      jField "seq_rounds" (jNat (seqTokenRounds k)),
      jField "round_reduction_ok" (jBool redOk),
      jField "batch_accepted" (jBool acc),
      jField "first_mismatch_idx" (jInt mism)
    ]
    ubVecObj (i + 97) "p4_speculative_batch_verify" inp exp

/-! ### 9. Family 8 (`p5_channel1_spherelut_bridge`, 16 Vectors) -/

private def fam8Cases : List (Nat × Nat × Nat × List Int × List Int × List Int × Int × Int × Nat) := [
  -- (n, f, cert_cnt, w_dense, w_packed, act, s_best, s_runner, scale_q)
  (4, 1, 2, [8, -4, 12, -6], [8, -4, 12, -6], [16, -8, 4, 2], ch1WitnessBest, ch1WitnessRunner, ch1WitnessScaleQ),
  (7, 2, 3, [127, -64, 32, -16], [127, -64, 32, -16], [2, -2, 4, -4], 512, 511, 64),
  (10, 3, 4, [1, -1, 1, -1], [1, -1, 1, -1], [10, 20, 30, 40], 100, 90, 10),
  (13, 4, 5, [64, 64, -32, -32], [64, 64, -32, -32], [1, 1, 1, 1], 256, 200, 32),
  (4, 1, 3, [3, 5, 7, 11], [3, 5, 7, 11], [13, 17, 19, 23], 1000, 999, 1000),
  (7, 2, 5, [-12, 24, -36, 48], [-12, 24, -36, 48], [5, -5, 5, -5], -10, -15, 5),
  (4, 1, 2, [0, 0, 0, 0], [0, 0, 0, 0], [1, 2, 3, 4], 1, 0, 1),
  (7, 2, 4, [15, -15, 30, -30], [15, -15, 30, -30], [4, 2, 2, 1], 750, 700, 25),
  (10, 3, 7, [9, 8, 7, 6], [9, 8, 7, 6], [6, 7, 8, 9], 2048, 2000, 16),
  (4, 1, 4, [-1, -2, -3, -4], [-1, -2, -3, -4], [-4, -3, -2, -1], 50, 49, 8),
  (16, 5, 6, [100, -50, 25, -12], [100, -50, 25, -12], [2, 4, 8, 16], 4096, 4000, 32),
  (1, 0, 1, [7, -3], [7, -3], [5, 2], 29, 28, 4),
  -- 12..15: Fail-closed negative controls (weight drift, margin=0 tie, negative margin, sub-threshold |C|=f)
  (4, 1, 2, [8, -4, 12, -6], [8, -4, 11, -6], [16, -8, 4, 2], 1024, 992, 128),
  (4, 1, 2, [8, -4, 12, -6], [8, -4, 12, -6], [16, -8, 4, 2], 42, 42, 16),
  (7, 2, 3, [8, -4, 12, -6], [8, -4, 12, -6], [16, -8, 4, 2], 1000, 1001, 16),
  (7, 2, 2, [8, -4, 12, -6], [8, -4, 12, -6], [16, -8, 4, 2], 1024, 992, 128)
]

private def emitFam8 : List String :=
  (List.range fam8Cases.length).zip fam8Cases |>.map fun (i, (n, f, cCnt, wD, wP, act, sB, sR, sQ)) =>
    let wMatch := sphereLutPackedExactMatch wD wP
    let dD := dotIntList wD act
    let dP := dotIntList wP act
    let dotZero := decide (dD = dP)
    let margin := sB - sR
    let flip := integerArgmaxFlip sB sR
    let gate := decide (3 * f + 1 ≤ n) && decide (f + 1 ≤ cCnt) && wMatch && decide ((1 : Int) ≤ margin)
    let inp := jObj [
      jField "n" (jNat n),
      jField "f" (jNat f),
      jField "cert_count" (jNat cCnt),
      jField "w_dense" (ubFmtIntList wD),
      jField "w_packed" (ubFmtIntList wP),
      jField "act" (ubFmtIntList act),
      jField "s_best" (jInt sB),
      jField "s_runner" (jInt sR),
      jField "scale_q" (jNat sQ)
    ]
    let exp := jObj [
      jField "weights_exact_match" (jBool wMatch),
      jField "dot_dense" (jInt dD),
      jField "dot_packed" (jInt dP),
      jField "dot_zero_drift" (jBool dotZero),
      jField "margin_int" (jInt margin),
      jField "margin_rat" (ubFmtRat margin sQ),
      jField "integer_flip" (jBool flip),
      jField "gate_passed" (jBool gate)
    ]
    ubVecObj (i + 113) "p5_channel1_spherelut_bridge" inp exp

/-! ### 10. Combined Deterministic JSON Payload (`128` Vectors) & CLI Entrypoint -/

private def allVectors : List String :=
  emitFam1 ++ emitFam2 ++ emitFam3 ++ emitFam4 ++ emitFam5 ++ emitFam6 ++ emitFam7 ++ emitFam8

private def renderFullJson : String :=
  "{\n" ++
  "  \"schema_version\": \"unisonbftcert.golden_vectors.v1\",\n" ++
  "  \"source\": \"lean/EmitGoldenVectors.lean\",\n" ++
  "  \"total_vectors\": " ++ toString allVectors.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" allVectors ++ "\n" ++
  "  ]\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  if args.any (fun a => a == "--stephen") then
    UnisonBftCert.EmitStephenVectors.emitMain args
  else
    let toStdout := args.any (fun a => a == "--stdout")
    if toStdout then
      IO.print renderFullJson
    else
      IO.FS.writeFile "../artifacts/golden_vectors.json" renderFullJson
      IO.println ("Wrote ../artifacts/golden_vectors.json (" ++ toString allVectors.length ++ " vectors)")
