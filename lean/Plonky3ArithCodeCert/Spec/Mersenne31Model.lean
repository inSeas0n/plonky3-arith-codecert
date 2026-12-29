import Plonky3ArithCodeCert.Spec.Types

/-!
# Tier-2 Executable Model: `p3-mersenne-31` (`mersenne-31/src/mersenne_31.rs`)

Pure-`Init` executable mirror of `Mersenne31::Deserialize`, `Mersenne31::new`,
`as_canonical_u32`, `from_canonical_checked`, and `reduce_64` over `F_P`
(`P = 2^31 - 1 = 2147483647`).
-/

namespace Plonky3ArithCodeCert.Spec

/-- Executable mirror of `Mersenne31::Deserialize` (`val < P` canonicality guard). -/
def evalMersenne31Deserialize (raw : Nat) : Option Mersenne31DeserOut :=
  match Nat.blt raw MERSENNE31_P with
  | true => some { canonicalVal := raw, isZeroAlias := false }
  | false => none

/-- Executable mirror of `Mersenne31::new(value: u32)`. -/
def m31New (raw : Nat) : Nat :=
  raw % MERSENNE31_P

/-- Executable mirror of `Mersenne31::as_canonical_u32` (maps `P` to `0`). -/
def m31AsCanonical (stored : Nat) : Nat :=
  match Nat.beq stored MERSENNE31_P with
  | true => 0
  | false => stored

/-- Executable mirror of `Mersenne31::from_canonical_checked(int: u32)`. -/
def m31FromCanonicalChecked (raw : Nat) : Option Nat :=
  match Nat.blt raw MERSENNE31_P with
  | true => some raw
  | false => none

/-- Executable mirror of `Mersenne31` field addition `(a + b) mod P`. -/
def m31AddCanonical (a b : Nat) : Nat :=
  (a % MERSENNE31_P + b % MERSENNE31_P) % MERSENNE31_P

/-- Executable mirror of `Mersenne31` field multiplication `(a * b) mod P`. -/
def m31MulCanonical (a b : Nat) : Nat :=
  ((a % MERSENNE31_P) * (b % MERSENNE31_P)) % MERSENNE31_P

/-- Executable mirror of `Mersenne31::reduce_64` followed by canonicalization (`[0, P)`). -/
def m31Reduce64Canonical (val : Nat) : Nat :=
  let lo := val % (MERSENNE31_P + 1)
  let hi := val / (MERSENNE31_P + 1)
  let sum1 := lo + hi
  let lo2 := sum1 % (MERSENNE31_P + 1)
  let hi2 := sum1 / (MERSENNE31_P + 1)
  let sum2 := lo2 + hi2
  let reduced := match Nat.ble MERSENNE31_P sum2 with
    | true => sum2 - MERSENNE31_P
    | false => sum2
  m31AsCanonical reduced

/-- Golden-vector evaluator for `Mersenne31` canonical deserialization (`accept` iff `raw < P`). -/
def evalM31DeserVector (raw : Nat) : Bool :=
  match evalMersenne31Deserialize raw with
  | some _ => true
  | none => false

/-- Golden-vector evaluator checking `Mersenne31` arithmetic + canonical round-trip. -/
def evalM31ArithVector (a b expectedSum expectedProd : Nat) : Bool :=
  Nat.beq (m31AddCanonical a b) expectedSum &&
  Nat.beq (m31MulCanonical a b) expectedProd &&
  Nat.blt expectedSum MERSENNE31_P &&
  Nat.blt expectedProd MERSENNE31_P

end Plonky3ArithCodeCert.Spec
