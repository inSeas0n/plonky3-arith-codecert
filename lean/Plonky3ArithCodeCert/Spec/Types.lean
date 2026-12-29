/-!
# Shared Types & Normative Constants for `Plonky3ArithCodeCert` (`Plonky3/Plonky3 0.8.0`)

Compact, pure-`Init` types and algebraic constants shared between Tier-1
`SecuritySpec.lean` and Tier-2 executable models. Zero implementation logic.
-/

namespace Plonky3ArithCodeCert.Spec

/-- Mersenne31 prime `P = 2^31 - 1 = 0x7fff_ffff`. -/
def MERSENNE31_P : Nat := 2147483647

/-- Montgomery radix width (`32` bits) and radix `R = 2^32`. -/
def MONTY_BITS : Nat := 32
def MONTY_R : Nat := 4294967296

/-- BabyBear (`0x7800_0001 = 2^31 - 2^27 + 1`) and `MU = P^{-1} mod 2^32`. -/
def BABYBEAR_P : Nat := 2013265921
def BABYBEAR_MU : Nat := 2281701377

/-- KoalaBear (`0x7f00_0001 = 2^31 - 2^24 + 1`) and `MU = P^{-1} mod 2^32`. -/
def KOALABEAR_P : Nat := 2130706433
def KOALABEAR_MU : Nat := 2164260865

/-- Default duplex challenger geometry (`WIDTH = 16`, `RATE = 8`). -/
def DUPLEX_WIDTH : Nat := 16
def DUPLEX_RATE : Nat := 8

/-- Supported Monty31 prime fields in Plonky3. -/
inductive MontyFieldKind where
  | babyBear
  | koalaBear
  deriving DecidableEq, Repr

/-- Output witness of canonical `Mersenne31` deserialization. -/
structure Mersenne31DeserOut where
  canonicalVal : Nat
  isZeroAlias : Bool
  deriving DecidableEq, Repr

/-- Input request for `Monty31` Montgomery reduction. -/
structure MontyReduceReq where
  kind : MontyFieldKind
  x : Nat
  deriving DecidableEq, Repr

/-- Output witness of `Monty31::monty_reduce`. -/
structure MontyReduceOut where
  prime : Nat
  reduced : Nat
  deriving DecidableEq, Repr

/-- Concrete state of `DuplexChallenger` over field residues modulo `prime`. -/
structure DuplexState where
  rate : Nat
  width : Nat
  prime : Nat
  sponge : List Nat
  inputBuf : List Nat
  outputBuf : List Nat
  deriving DecidableEq, Repr

/-- Output witness of a `DuplexChallenger` observe + absorb-tag transition. -/
structure DuplexTransitionOut where
  rate : Nat
  width : Nat
  numAbsorbed : Nat
  outputBufLenAfterObserve : Nat
  capLenTag : Nat
  deriving DecidableEq, Repr

/-- Configuration inputs to FRI verifier shape & schedule checks. -/
structure FriShapeConfig where
  numQueries : Nat
  logBlowup : Nat
  maxLogArity : Nat
  logFinalPolyLen : Nat
  committedMatrixCount : Nat
  logGlobalMaxHeight : Nat
  twoAdicity : Nat
  deriving DecidableEq, Repr

/-- Proof-supplied shape lengths validated by `verify_fri`. -/
structure FriProofShape where
  commitOpeningsLen : Nat
  commitCommitsLen : Nat
  commitPowWitnessesLen : Nat
  finalPolyLen : Nat
  allQuerySiblingLensOk : Bool
  canonicalZeroPowOk : Bool
  deriving DecidableEq, Repr

/-- Output witness of FRI shape & schedule validation. -/
structure FriVerifyOut where
  numQueries : Nat
  numRounds : Nat
  expectedFinalPolyLen : Nat
  deriving DecidableEq, Repr

end Plonky3ArithCodeCert.Spec
