import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Monty31Model

/-!
# BugInjection Mutant M2 — Witness (`m02_monty31_drop_borrow_correction.diff`)

Targets `monty-31/src/utils.rs::monty_reduce`: dropping the conditional borrow
correction `let corr = if over { MP::PRIME } else { 0 };` (setting `corr = 0`)
returns an out-of-range underflowed `u32` (`>= P`) whenever `x < u`.
-/

namespace BugInjection.Mutants.M2_Monty31DropBorrow

open Plonky3ArithCodeCert.Spec

/-- Clean BabyBear safety check on `x`: whenever `x < 2^32 * P`, `montyReduceCore`
    lands strictly in `[0, P)` and satisfies `(res * 2^32) % P = x % P`. -/
def m2CleanSafe (x : Nat) : Bool :=
  match Nat.blt x (MONTY_R * BABYBEAR_P) with
  | true =>
      let r := montyReduceCore BABYBEAR_P BABYBEAR_MU x
      Nat.blt r BABYBEAR_P && Nat.beq ((r * MONTY_R) % BABYBEAR_P) (x % BABYBEAR_P)
  | false => true

/-- Buggy `monty_reduce` dropping `corr` when `x < u` (mirrors `patches/m02_monty31_drop_borrow_correction.diff`). -/
def m2BuggyMontyReduce (prime mu x : Nat) : Nat :=
  let t := (x * mu) % MONTY_R
  let u := t * prime
  match Nat.ble u x with
  | true => (x - u) / MONTY_R
  | false => ((MONTY_R * MONTY_R + x - u) / MONTY_R) % MONTY_R

/-- Buggy safety check under `patches/m02_monty31_drop_borrow_correction.diff`. -/
def m2BuggySafe (x : Nat) : Bool :=
  match Nat.blt x (MONTY_R * BABYBEAR_P) with
  | true =>
      let r := m2BuggyMontyReduce BABYBEAR_P BABYBEAR_MU x
      Nat.blt r BABYBEAR_P && Nat.beq ((r * MONTY_R) % BABYBEAR_P) (x % BABYBEAR_P)
  | false => true

/-- Concrete counterexample: `x = 1` triggers `u = MU * P > 1` (borrow `over = true`),
    producing `r = 2^32 - d >= P` when `corr` is dropped! -/
def witnessM2 : Nat := 1

end BugInjection.Mutants.M2_Monty31DropBorrow
