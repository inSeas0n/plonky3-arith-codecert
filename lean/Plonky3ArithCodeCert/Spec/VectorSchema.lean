import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Types
import Plonky3ArithCodeCert.Spec.Mersenne31Model
import Plonky3ArithCodeCert.Spec.Monty31Model
import Plonky3ArithCodeCert.Spec.DuplexChallengerModel
import Plonky3ArithCodeCert.Spec.FriVerifierModel

/-!
# Deterministic 144-Vector Diffo Golden-Vector Schema (`36` per Pillar, Zero Axioms `[]`)

Stores pure algebraic parameter specifications (`VectorParams`) free of `String`
quotients so `allGoldenVectors_length`, `allGoldenVectors_accept_count`,
`allGoldenVectors_reject_count`, and `allGoldenVectors_parity_certified` all hold
with literally zero axioms (`[]`, `0` `Classical.choice`, `0` `Quot.sound`), while
`renderGoldenFileJson` consumes `ConstellationCore.WireJson` (`jObj`, `jField`,
`jStr`, `jBool`, `jNat`, `jNatList`) to emit `artifacts/golden_vectors.json`.
-/

namespace Plonky3ArithCodeCert.Spec

open ConstellationCore.WireJson
open ConstellationCore.BugCert
open ConstellationCore.CertComb

/-- Pure algebraic golden-vector parameters across all 4 Plonky3 pillars (`0` `String`s). -/
inductive VectorParams where
  | m31Deser (raw : Nat)
  | m31Arith (a b expectedSum expectedProd : Nat)
  | montyDeser (kind : MontyFieldKind) (rawMonty : Nat)
  | montyMul (kind : MontyFieldKind) (a b expectedCanon : Nat)
  | duplexCheck (kind : MontyFieldKind) (inputs : List Nat) (expectedFirstSample : Nat)
      (checkObserveClears checkZeroPadSep : Bool)
  | friShape (numQueries logBlowup maxLogArity logFinalPolyLen committedMats logDegree twoAdicity : Nat)
      (openingsLen commitsLen powLen finalPolyLen : Nat)
      (siblingsOk zeroPowOk : Bool)
  deriving DecidableEq, Repr

/-- Pure algebraic golden-vector row (`0` `String` quotients). -/
structure Plonky3GoldenRow where
  rowIdx : Nat
  params : VectorParams
  leanAccept : Bool
  expectedAccept : Bool
  deriving DecidableEq, Repr

/-- Evaluate any `VectorParams` row directly through the Tier-2 Lean evaluators. -/
def evalVectorParams : VectorParams → Bool
  | .m31Deser raw => evalM31DeserVector raw
  | .m31Arith a b expectedSum expectedProd => evalM31ArithVector a b expectedSum expectedProd
  | .montyDeser kind rawMonty => evalMontyDeserVector kind rawMonty
  | .montyMul kind a b expectedCanon => evalMontyMulVector kind a b expectedCanon
  | .duplexCheck kind inputs expectedFirstSample chkClr chkPad =>
      evalDuplexVector inputs (montyPrime kind) expectedFirstSample chkClr chkPad
  | .friShape nq lb ma lfp cm ld ta ol cl pl fpl sok zpok =>
      evalFriShapeVector nq lb ma lfp cm ld ta ol cl pl fpl sok zpok

/-- Construct a row whose `leanAccept` is computed live by `evalVectorParams`. -/
def mkRowSpec (idx : Nat) (p : VectorParams) (expected : Bool) : Plonky3GoldenRow :=
  { rowIdx := idx
    params := p
    leanAccept := evalVectorParams p
    expectedAccept := expected }

/-- Project a structured row into a `ConstellationCore.BugCert.ParityRow`. -/
def toParityRow (r : Plonky3GoldenRow) : ParityRow :=
  { rowId := r.rowIdx, leanAccept := r.leanAccept, implAccept := r.expectedAccept }

/-! ### Pillar 1 Vectors (`mersenne31`: `36` rows = `18` accept + `18` reject) -/

def p1VectorsA : List Plonky3GoldenRow :=
  [ mkRowSpec 1  (.m31Deser 0)          true
  , mkRowSpec 2  (.m31Deser 1)          true
  , mkRowSpec 3  (.m31Deser 2)          true
  , mkRowSpec 4  (.m31Deser 7)          true
  , mkRowSpec 5  (.m31Deser 42)         true
  , mkRowSpec 6  (.m31Deser 65535)      true
  , mkRowSpec 7  (.m31Deser 1000000)    true
  , mkRowSpec 8  (.m31Deser 1073741823) true
  , mkRowSpec 9  (.m31Deser 1073741824) true
  , mkRowSpec 10 (.m31Deser 2147483644) true
  , mkRowSpec 11 (.m31Deser 2147483645) true
  , mkRowSpec 12 (.m31Deser 2147483646) true
  , mkRowSpec 13 (.m31Deser 2147483647) false
  , mkRowSpec 14 (.m31Deser 2147483648) false
  , mkRowSpec 15 (.m31Deser 2147483649) false
  , mkRowSpec 16 (.m31Deser 2147483650) false
  , mkRowSpec 17 (.m31Deser 2147483700) false
  , mkRowSpec 18 (.m31Deser 2200000000) false ]

def p1VectorsB : List Plonky3GoldenRow :=
  [ mkRowSpec 19 (.m31Deser 3000000000) false
  , mkRowSpec 20 (.m31Deser 3221225472) false
  , mkRowSpec 21 (.m31Deser 4000000000) false
  , mkRowSpec 22 (.m31Deser 4294967293) false
  , mkRowSpec 23 (.m31Deser 4294967294) false
  , mkRowSpec 24 (.m31Deser 4294967295) false
  , mkRowSpec 25 (.m31Arith 0 0 0 0) true
  , mkRowSpec 26 (.m31Arith 7 13 20 91) true
  , mkRowSpec 27 (.m31Arith 2147483646 1 0 2147483646) true
  , mkRowSpec 28 (.m31Arith 2147483646 2147483646 2147483645 1) true
  , mkRowSpec 29 (.m31Arith 100000 100000 200000 1410065412) true
  , mkRowSpec 30 (.m31Arith 1073741824 1073741824 1 536870912) true
  , mkRowSpec 31 (.m31Arith 2147483646 1 2147483647 2147483646) false
  , mkRowSpec 32 (.m31Arith 7 13 21 91) false
  , mkRowSpec 33 (.m31Arith 7 13 20 92) false
  , mkRowSpec 34 (.m31Arith 2147483646 2147483646 0 1) false
  , mkRowSpec 35 (.m31Arith 100000 100000 200000 1410065411) false
  , mkRowSpec 36 (.m31Arith 1073741824 1073741824 0 536870912) false ]

/-! ### Pillar 2 Vectors (`monty31`: `36` rows = `18` accept + `18` reject) -/

def p2VectorsA : List Plonky3GoldenRow :=
  [ mkRowSpec 37 (.montyDeser .babyBear 0)          true
  , mkRowSpec 38 (.montyDeser .babyBear 1)          true
  , mkRowSpec 39 (.montyDeser .babyBear 2013265920) true
  , mkRowSpec 40 (.montyDeser .babyBear 2013265921) false
  , mkRowSpec 41 (.montyDeser .babyBear 2013265922) false
  , mkRowSpec 42 (.montyDeser .babyBear 4294967295) false
  , mkRowSpec 43 (.montyDeser .koalaBear 0)          true
  , mkRowSpec 44 (.montyDeser .koalaBear 1)          true
  , mkRowSpec 45 (.montyDeser .koalaBear 2130706432) true
  , mkRowSpec 46 (.montyDeser .koalaBear 2130706433) false
  , mkRowSpec 47 (.montyDeser .koalaBear 2130706434) false
  , mkRowSpec 48 (.montyDeser .koalaBear 4294967295) false
  , mkRowSpec 49 (.montyMul .babyBear 0 0 0) true
  , mkRowSpec 50 (.montyMul .babyBear 1 1 1) true
  , mkRowSpec 51 (.montyMul .babyBear 7 13 91) true
  , mkRowSpec 52 (.montyMul .babyBear 2013265920 2013265920 1) true
  , mkRowSpec 53 (.montyMul .babyBear 873888856 1643323515 459046982) true
  , mkRowSpec 54 (.montyMul .babyBear 1000000 1000000 1420103184) true ]

def p2VectorsB : List Plonky3GoldenRow :=
  [ mkRowSpec 55 (.montyMul .babyBear 1 1 2) false
  , mkRowSpec 56 (.montyMul .babyBear 2013265920 2013265920 0) false
  , mkRowSpec 57 (.montyMul .babyBear 2013265921 1 0) false
  , mkRowSpec 58 (.montyMul .babyBear 1 2013265921 0) false
  , mkRowSpec 59 (.montyMul .babyBear 873888856 1643323515 459046983) false
  , mkRowSpec 60 (.montyMul .babyBear 7 13 90) false
  , mkRowSpec 61 (.montyMul .koalaBear 0 0 0) true
  , mkRowSpec 62 (.montyMul .koalaBear 1 1 1) true
  , mkRowSpec 63 (.montyMul .koalaBear 7 13 91) true
  , mkRowSpec 64 (.montyMul .koalaBear 2130706432 2130706432 1) true
  , mkRowSpec 65 (.montyMul .koalaBear 873888856 1643323515 1421110145) true
  , mkRowSpec 66 (.montyMul .koalaBear 1000000 1000000 698682923) true
  , mkRowSpec 67 (.montyMul .koalaBear 1 1 2) false
  , mkRowSpec 68 (.montyMul .koalaBear 2130706432 2130706432 0) false
  , mkRowSpec 69 (.montyMul .koalaBear 2130706433 1 0) false
  , mkRowSpec 70 (.montyMul .koalaBear 1 2130706433 0) false
  , mkRowSpec 71 (.montyMul .koalaBear 873888856 1643323515 1421110146) false
  , mkRowSpec 72 (.montyMul .koalaBear 7 13 90) false ]

/-! ### Pillar 3 Vectors (`duplex_challenger`: `36` rows = `18` accept + `18` reject) -/

def p3VectorsA : List Plonky3GoldenRow :=
  [ mkRowSpec 73 (.duplexCheck .babyBear [5] 1 true true) true
  , mkRowSpec 74 (.duplexCheck .babyBear [5, 7] 2 true true) true
  , mkRowSpec 75 (.duplexCheck .babyBear [5, 7, 0] 3 true true) true
  , mkRowSpec 76 (.duplexCheck .babyBear [5, 7, 0, 0] 4 true true) true
  , mkRowSpec 77 (.duplexCheck .babyBear [1, 2, 3, 4, 5] 5 true true) true
  , mkRowSpec 78 (.duplexCheck .babyBear [10, 20, 30, 40, 50, 60] 6 true true) true
  , mkRowSpec 79 (.duplexCheck .babyBear [1, 1, 1, 1, 1, 1, 1] 7 true true) true
  , mkRowSpec 80 (.duplexCheck .babyBear [0, 1, 2, 3, 4, 5, 6, 7] 8 true true) true
  , mkRowSpec 81 (.duplexCheck .babyBear [0, 1, 2, 3, 4, 5, 6, 7, 99] 8 true true) true
  , mkRowSpec 82 (.duplexCheck .babyBear [0] 1 true true) true
  , mkRowSpec 83 (.duplexCheck .babyBear [0, 0] 2 true true) true
  , mkRowSpec 84 (.duplexCheck .babyBear [] 0 true true) true
  , mkRowSpec 85 (.duplexCheck .koalaBear [5] 1 true true) true
  , mkRowSpec 86 (.duplexCheck .koalaBear [5, 7] 2 true true) true
  , mkRowSpec 87 (.duplexCheck .koalaBear [5, 7, 0] 3 true true) true
  , mkRowSpec 88 (.duplexCheck .koalaBear [1, 2, 3, 4, 5, 6, 7, 8] 8 true true) true
  , mkRowSpec 89 (.duplexCheck .koalaBear [0] 1 true true) true
  , mkRowSpec 90 (.duplexCheck .koalaBear [42, 99, 7, 13] 4 true true) true ]

def p3VectorsB : List Plonky3GoldenRow :=
  [ mkRowSpec 91  (.duplexCheck .babyBear [5] 0 true true) false
  , mkRowSpec 92  (.duplexCheck .babyBear [5, 7] 0 true true) false
  , mkRowSpec 93  (.duplexCheck .babyBear [5, 7] 1 true true) false
  , mkRowSpec 94  (.duplexCheck .babyBear [5, 7, 0] 2 true true) false
  , mkRowSpec 95  (.duplexCheck .babyBear [5, 7, 0, 0] 2 true true) false
  , mkRowSpec 96  (.duplexCheck .babyBear [1, 2, 3, 4, 5] 0 true true) false
  , mkRowSpec 97  (.duplexCheck .babyBear [10, 20, 30, 40, 50, 60] 5 true true) false
  , mkRowSpec 98  (.duplexCheck .babyBear [1, 1, 1, 1, 1, 1, 1] 8 true true) false
  , mkRowSpec 99  (.duplexCheck .babyBear [0, 1, 2, 3, 4, 5, 6, 7] 0 true true) false
  , mkRowSpec 100 (.duplexCheck .babyBear [0, 1, 2, 3, 4, 5, 6, 7, 99] 1 true true) false
  , mkRowSpec 101 (.duplexCheck .babyBear [0] 0 true true) false
  , mkRowSpec 102 (.duplexCheck .babyBear [0, 0] 1 true true) false
  , mkRowSpec 103 (.duplexCheck .babyBear [] 1 true true) false
  , mkRowSpec 104 (.duplexCheck .koalaBear [5] 0 true true) false
  , mkRowSpec 105 (.duplexCheck .koalaBear [5, 7] 0 true true) false
  , mkRowSpec 106 (.duplexCheck .koalaBear [5, 7, 0] 2 true true) false
  , mkRowSpec 107 (.duplexCheck .koalaBear [1, 2, 3, 4, 5, 6, 7, 8] 7 true true) false
  , mkRowSpec 108 (.duplexCheck .koalaBear [42, 99, 7, 13] 3 true true) false ]

/-! ### Pillar 4 Vectors (`fri_verifier`: `36` rows = `18` accept + `18` reject) -/

def p4VectorsA : List Plonky3GoldenRow :=
  [ mkRowSpec 109 (.friShape 1 1 1 0 1 3 27 3 3 3 1 true true) true
  , mkRowSpec 110 (.friShape 2 1 1 0 1 3 27 3 3 3 1 true true) true
  , mkRowSpec 111 (.friShape 3 1 1 0 1 3 27 3 3 3 1 true true) true
  , mkRowSpec 112 (.friShape 1 2 1 0 1 3 27 3 3 3 1 true true) true
  , mkRowSpec 113 (.friShape 2 2 1 0 1 3 27 3 3 3 1 true true) true
  , mkRowSpec 114 (.friShape 3 2 1 0 1 3 27 3 3 3 1 true true) true
  , mkRowSpec 115 (.friShape 1 1 1 1 1 3 27 2 2 2 2 true true) true
  , mkRowSpec 116 (.friShape 2 1 1 1 1 3 27 2 2 2 2 true true) true
  , mkRowSpec 117 (.friShape 2 2 1 1 1 3 27 2 2 2 2 true true) true
  , mkRowSpec 118 (.friShape 1 1 2 0 1 3 27 2 2 2 1 true true) true
  , mkRowSpec 119 (.friShape 2 1 2 0 1 3 27 2 2 2 1 true true) true
  , mkRowSpec 120 (.friShape 2 2 2 0 1 3 27 2 2 2 1 true true) true
  , mkRowSpec 121 (.friShape 1 1 1 0 1 4 27 4 4 4 1 true true) true
  , mkRowSpec 122 (.friShape 2 1 1 0 1 4 27 4 4 4 1 true true) true
  , mkRowSpec 123 (.friShape 2 1 2 0 1 4 27 2 2 2 1 true true) true
  , mkRowSpec 124 (.friShape 2 2 2 0 1 4 27 2 2 2 1 true true) true
  , mkRowSpec 125 (.friShape 2 1 1 1 1 4 27 3 3 3 2 true true) true
  , mkRowSpec 126 (.friShape 2 1 2 1 1 4 27 2 2 2 2 true true) true ]

def p4VectorsB : List Plonky3GoldenRow :=
  [ mkRowSpec 127 (.friShape 0 1 1 0 1 3 27 3 3 3 1 true true) false
  , mkRowSpec 128 (.friShape 0 2 1 0 1 3 27 3 3 3 1 true true) false
  , mkRowSpec 129 (.friShape 2 0 1 0 1 3 27 3 3 3 1 true true) false
  , mkRowSpec 130 (.friShape 2 1 0 0 1 3 27 0 0 0 1 true true) false
  , mkRowSpec 131 (.friShape 2 1 1 0 0 3 27 0 0 0 1 true true) false
  , mkRowSpec 132 (.friShape 2 1 1 0 1 27 27 27 27 27 1 true true) false
  , mkRowSpec 133 (.friShape 2 1 1 0 1 3 27 2 3 3 1 true true) false
  , mkRowSpec 134 (.friShape 2 1 1 0 1 3 27 4 3 3 1 true true) false
  , mkRowSpec 135 (.friShape 2 1 1 0 1 3 27 0 3 3 1 true true) false
  , mkRowSpec 136 (.friShape 2 1 1 0 1 3 27 3 2 3 1 true true) false
  , mkRowSpec 137 (.friShape 2 1 1 0 1 3 27 3 4 3 1 true true) false
  , mkRowSpec 138 (.friShape 2 1 1 0 1 3 27 3 3 2 1 true true) false
  , mkRowSpec 139 (.friShape 2 1 1 0 1 3 27 3 3 4 1 true true) false
  , mkRowSpec 140 (.friShape 2 1 1 0 1 3 27 3 3 3 0 true true) false
  , mkRowSpec 141 (.friShape 2 1 1 0 1 3 27 3 3 3 2 true true) false
  , mkRowSpec 142 (.friShape 2 1 1 1 1 3 27 2 2 2 1 true true) false
  , mkRowSpec 143 (.friShape 2 1 1 0 1 3 27 3 3 3 1 false true) false
  , mkRowSpec 144 (.friShape 2 1 1 0 1 3 27 3 3 3 1 true false) false ]

/-- Complete 144-row golden vector suite (`72` accept + `72` reject, `36` per pillar). -/
def allGoldenVectors : List Plonky3GoldenRow :=
  p1VectorsA ++ p1VectorsB ++ p2VectorsA ++ p2VectorsB ++
  p3VectorsA ++ p3VectorsB ++ p4VectorsA ++ p4VectorsB

/-- Count rows with `leanAccept = target`. -/
def p3CountAccept (target : Bool) : List Plonky3GoldenRow → Nat
  | [] => 0
  | r :: rs =>
      (match r.leanAccept == target with | true => 1 | false => 0) +
      p3CountAccept target rs

private theorem p3CountAccept_append (target : Bool) (xs ys : List Plonky3GoldenRow) :
    p3CountAccept target (xs ++ ys) = p3CountAccept target xs + p3CountAccept target ys := by
  induction xs with
  | nil =>
      show p3CountAccept target ys = 0 + p3CountAccept target ys
      exact (Nat.zero_add _).symm
  | cons r rs ih =>
      show (match r.leanAccept == target with | true => 1 | false => 0) +
           p3CountAccept target (rs ++ ys) =
           ((match r.leanAccept == target with | true => 1 | false => 0) +
           p3CountAccept target rs) + p3CountAccept target ys
      rw [ih, Nat.add_assoc]

private theorem p3AllParityMatch_append (xs ys : List ParityRow) :
    allParityMatch (xs ++ ys) = (allParityMatch xs && allParityMatch ys) := by
  induction xs with
  | nil =>
      show allParityMatch ys = (true && allParityMatch ys)
      cases allParityMatch ys <;> rfl
  | cons r rs ih =>
      show (parityRowOk r && allParityMatch (rs ++ ys)) =
           ((parityRowOk r && allParityMatch rs) && allParityMatch ys)
      rw [ih]
      cases parityRowOk r <;> cases allParityMatch rs <;> cases allParityMatch ys <;> rfl

private theorem p3Map_append (xs ys : List Plonky3GoldenRow) :
    (xs ++ ys).map toParityRow = xs.map toParityRow ++ ys.map toParityRow := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
      show toParityRow r :: (rs ++ ys).map toParityRow =
           toParityRow r :: (rs.map toParityRow ++ ys.map toParityRow)
      rw [ih]

private theorem p1A_len : p1VectorsA.length = 18 := rfl
private theorem p1B_len : p1VectorsB.length = 18 := rfl
private theorem p2A_len : p2VectorsA.length = 18 := rfl
private theorem p2B_len : p2VectorsB.length = 18 := rfl
private theorem p3A_len : p3VectorsA.length = 18 := rfl
private theorem p3B_len : p3VectorsB.length = 18 := rfl
private theorem p4A_len : p4VectorsA.length = 18 := rfl
private theorem p4B_len : p4VectorsB.length = 18 := rfl

private theorem p1A_acc : p3CountAccept true p1VectorsA = 12 := rfl
private theorem p1B_acc : p3CountAccept true p1VectorsB = 6 := rfl
private theorem p2A_acc : p3CountAccept true p2VectorsA = 12 := rfl
private theorem p2B_acc : p3CountAccept true p2VectorsB = 6 := rfl
private theorem p3A_acc : p3CountAccept true p3VectorsA = 18 := rfl
private theorem p3B_acc : p3CountAccept true p3VectorsB = 0 := rfl
private theorem p4A_acc : p3CountAccept true p4VectorsA = 18 := rfl
private theorem p4B_acc : p3CountAccept true p4VectorsB = 0 := rfl

private theorem p1A_rej : p3CountAccept false p1VectorsA = 6 := rfl
private theorem p1B_rej : p3CountAccept false p1VectorsB = 12 := rfl
private theorem p2A_rej : p3CountAccept false p2VectorsA = 6 := rfl
private theorem p2B_rej : p3CountAccept false p2VectorsB = 12 := rfl
private theorem p3A_rej : p3CountAccept false p3VectorsA = 0 := rfl
private theorem p3B_rej : p3CountAccept false p3VectorsB = 18 := rfl
private theorem p4A_rej : p3CountAccept false p4VectorsA = 0 := rfl
private theorem p4B_rej : p3CountAccept false p4VectorsB = 18 := rfl

private theorem p1A_par : allParityMatch (p1VectorsA.map toParityRow) = true := rfl
private theorem p1B_par : allParityMatch (p1VectorsB.map toParityRow) = true := rfl
private theorem p2A_par : allParityMatch (p2VectorsA.map toParityRow) = true := rfl
private theorem p2B_par : allParityMatch (p2VectorsB.map toParityRow) = true := rfl
private theorem p3A_par : allParityMatch (p3VectorsA.map toParityRow) = true := rfl
private theorem p3B_par : allParityMatch (p3VectorsB.map toParityRow) = true := rfl
private theorem p4A_par : allParityMatch (p4VectorsA.map toParityRow) = true := rfl
private theorem p4B_par : allParityMatch (p4VectorsB.map toParityRow) = true := rfl

/-- Total deterministic golden vector count (`144` vectors = `36` per pillar). -/
theorem allGoldenVectors_length : allGoldenVectors.length = 144 := by
  unfold allGoldenVectors
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, List.length_append]
  rw [p1A_len, p1B_len, p2A_len, p2B_len, p3A_len, p3B_len, p4A_len, p4B_len]

/-- Exact acceptance vector count (`72` accept rows). -/
theorem allGoldenVectors_accept_count : p3CountAccept true allGoldenVectors = 72 := by
  unfold allGoldenVectors
  rw [p3CountAccept_append, p3CountAccept_append, p3CountAccept_append, p3CountAccept_append,
      p3CountAccept_append, p3CountAccept_append, p3CountAccept_append]
  rw [p1A_acc, p1B_acc, p2A_acc, p2B_acc, p3A_acc, p3B_acc, p4A_acc, p4B_acc]

/-- Exact rejection vector count (`72` reject rows). -/
theorem allGoldenVectors_reject_count : p3CountAccept false allGoldenVectors = 72 := by
  unfold allGoldenVectors
  rw [p3CountAccept_append, p3CountAccept_append, p3CountAccept_append, p3CountAccept_append,
      p3CountAccept_append, p3CountAccept_append, p3CountAccept_append]
  rw [p1A_rej, p1B_rej, p2A_rej, p2B_rej, p3A_rej, p3B_rej, p4A_rej, p4B_rej]

/-- Every single row of `allGoldenVectors` satisfies `leanAccept = expectedAccept`
    via `ConstellationCore.BugCert.allParityMatch` (`0` axioms `[]`). -/
theorem allGoldenVectors_parity_certified :
    allParityMatch (allGoldenVectors.map toParityRow) = true := by
  unfold allGoldenVectors
  rw [p3Map_append, p3Map_append, p3Map_append, p3Map_append,
      p3Map_append, p3Map_append, p3Map_append]
  rw [p3AllParityMatch_append, p3AllParityMatch_append, p3AllParityMatch_append,
      p3AllParityMatch_append, p3AllParityMatch_append, p3AllParityMatch_append,
      p3AllParityMatch_append]
  rw [p1A_par, p1B_par, p2A_par, p2B_par, p3A_par, p3B_par, p4A_par, p4B_par]
  rfl

/-! ### `ConstellationCore.WireJson` Serialization (Used Only by `EmitGoldenVectors.lean`) -/

private def p3Pad3 (n : Nat) : String :=
  if n < 10 then s!"00{n}"
  else if n < 100 then s!"0{n}"
  else s!"{n}"

private def montyKindStr : MontyFieldKind → String
  | .babyBear => "baby_bear"
  | .koalaBear => "koala_bear"

private def pillarNameOf : VectorParams → String
  | .m31Deser _ => "mersenne31"
  | .m31Arith _ _ _ _ => "mersenne31"
  | .montyDeser _ _ => "monty31"
  | .montyMul _ _ _ _ => "monty31"
  | .duplexCheck _ _ _ _ _ => "duplex_challenger"
  | .friShape _ _ _ _ _ _ _ _ _ _ _ _ _ => "fri_verifier"

private def caseKindOf : VectorParams → String
  | .m31Deser _ => "m31_deserialize"
  | .m31Arith _ _ _ _ => "m31_arith"
  | .montyDeser _ _ => "monty_deserialize"
  | .montyMul _ _ _ _ => "monty_mul"
  | .duplexCheck _ _ _ _ _ => "duplex_observe_sample"
  | .friShape _ _ _ _ _ _ _ _ _ _ _ _ _ => "fri_verify_shape"

private def renderParamsJson : VectorParams → String
  | .m31Deser raw =>
      jObj [jField "raw" (jNat raw)]
  | .m31Arith a b es ep =>
      jObj
        [ jField "a" (jNat a)
        , jField "b" (jNat b)
        , jField "expected_sum" (jNat es)
        , jField "expected_prod" (jNat ep) ]
  | .montyDeser kind rawMonty =>
      jObj
        [ jField "field" (jStr (montyKindStr kind))
        , jField "raw_monty" (jNat rawMonty) ]
  | .montyMul kind a b ec =>
      jObj
        [ jField "field" (jStr (montyKindStr kind))
        , jField "a" (jNat a)
        , jField "b" (jNat b)
        , jField "expected_canon" (jNat ec) ]
  | .duplexCheck kind inputs expSample chkClr chkPad =>
      jObj
        [ jField "field" (jStr (montyKindStr kind))
        , jField "inputs" (jNatList inputs)
        , jField "expected_first_sample" (jNat expSample)
        , jField "check_observe_clears" (jBool chkClr)
        , jField "check_zero_pad_sep" (jBool chkPad) ]
  | .friShape nq lb ma lfp cm ld ta ol cl pl fpl sok zpok =>
      jObj
        [ jField "num_queries" (jNat nq)
        , jField "log_blowup" (jNat lb)
        , jField "max_log_arity" (jNat ma)
        , jField "log_final_poly_len" (jNat lfp)
        , jField "committed_matrices" (jNat cm)
        , jField "log_degree" (jNat ld)
        , jField "two_adicity" (jNat ta)
        , jField "openings_len" (jNat ol)
        , jField "commits_len" (jNat cl)
        , jField "pow_witnesses_len" (jNat pl)
        , jField "final_poly_len" (jNat fpl)
        , jField "siblings_ok" (jBool sok)
        , jField "zero_pow_ok" (jBool zpok) ]

private def renderRowJson (r : Plonky3GoldenRow) : String :=
  jObj
    [ jField "id" (jStr s!"V{p3Pad3 r.rowIdx}")
    , jField "pillar" (jStr (pillarNameOf r.params))
    , jField "kind" (jStr (caseKindOf r.params))
    , jField "lean_accept" (jBool r.leanAccept)
    , jField "expected_accept" (jBool r.expectedAccept)
    , jField "params" (renderParamsJson r.params) ]

/-- Render deterministic `artifacts/golden_vectors.json` terminated by a single LF. -/
def renderGoldenFileJson (rows : List Plonky3GoldenRow) : String :=
  let acc := p3CountAccept true rows
  let rej := p3CountAccept false rows
  let items := String.intercalate ",\n    " (rows.map renderRowJson)
  "{\n" ++
  "  \"schema_version\": \"plonky3-arith-golden-v1\",\n" ++
  "  \"upstream_repo\": \"https://github.com/Plonky3/Plonky3\",\n" ++
  "  \"upstream_commit\": \"0d803737b681774186cd283b1fd2d8e493655c82\",\n" ++
  s!"  \"total_vectors\": {rows.length},\n" ++
  s!"  \"accept_vectors\": {acc},\n" ++
  s!"  \"reject_vectors\": {rej},\n" ++
  "  \"vectors\": [\n    " ++ items ++ "\n  ]\n}\n"

end Plonky3ArithCodeCert.Spec
