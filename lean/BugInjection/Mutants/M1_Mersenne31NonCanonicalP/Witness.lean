import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Mersenne31Model

/-!
# BugInjection Mutant M1 — Witness (`m01_mersenne31_accept_noncanonical_p.diff`)

Targets `mersenne-31/src/mersenne_31.rs::Deserialize`: relaxing `if val < P` to
`if val <= P` accepts the non-canonical zero alias `val = P = 2^31 - 1`, breaking
canonical proof-encoding uniqueness.
-/

namespace BugInjection.Mutants.M1_Mersenne31NonCanonicalP

open Plonky3ArithCodeCert.Spec

/-- Clean safety invariant: any raw input `>= MERSENNE31_P` MUST return `none`. -/
def m1CleanSafe (raw : Nat) : Bool :=
  match Nat.blt raw MERSENNE31_P, evalMersenne31Deserialize raw with
  | true, some o => Nat.blt o.canonicalVal MERSENNE31_P
  | true, none => false
  | false, none => true
  | false, some _ => false

/-- Buggy deserializer accepting `val <= P` (mirrors `patches/m01_mersenne31_accept_noncanonical_p.diff`). -/
def m1BuggyDeserialize (raw : Nat) : Option Mersenne31DeserOut :=
  match Nat.ble raw MERSENNE31_P with
  | true => some { canonicalVal := raw, isZeroAlias := Nat.beq raw MERSENNE31_P }
  | false => none

/-- Buggy safety check under `patches/m01_mersenne31_accept_noncanonical_p.diff`. -/
def m1BuggySafe (raw : Nat) : Bool :=
  match Nat.blt raw MERSENNE31_P, m1BuggyDeserialize raw with
  | true, some o => Nat.blt o.canonicalVal MERSENNE31_P
  | true, none => false
  | false, none => true
  | false, some _ => false

/-- Concrete counterexample: non-canonical zero alias `raw = P = 2147483647`. -/
def witnessM1 : Nat := MERSENNE31_P

end BugInjection.Mutants.M1_Mersenne31NonCanonicalP
