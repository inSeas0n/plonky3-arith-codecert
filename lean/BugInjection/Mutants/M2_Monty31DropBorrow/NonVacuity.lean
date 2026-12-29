import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Proofs.Monty31Proofs
import BugInjection.Mutants.M2_Monty31DropBorrow.Witness

/-!
# BugInjection Mutant M2 — Non-Vacuity & Universal Clean Safety
-/

namespace BugInjection.Mutants.M2_Monty31DropBorrow

open ConstellationCore.BugCert
open Plonky3ArithCodeCert.Spec
open Plonky3ArithCodeCert.Proofs.Monty31

/-- Universal clean safety: `montyReduceCore` satisfies range `< P` and exact Montgomery
    congruence for every `x < 2^32 * BABYBEAR_P`. -/
theorem clean_safe_all (x : Nat) : m2CleanSafe x = true := by
  unfold m2CleanSafe
  cases hx : Nat.blt x (MONTY_R * BABYBEAR_P) with
  | false => rfl
  | true =>
      have hlt : x < MONTY_R * BABYBEAR_P := Nat.le_of_ble_eq_true hx
      have hsound := babybear_monty_reduce_sound x hlt
      dsimp only
      have h1 : Nat.blt (montyReduceCore BABYBEAR_P BABYBEAR_MU x) BABYBEAR_P = true :=
        Nat.ble_eq_true_of_le hsound.1
      have h2 : Nat.beq ((montyReduceCore BABYBEAR_P BABYBEAR_MU x * MONTY_R) % BABYBEAR_P)
                        (x % BABYBEAR_P) = true := by
        rw [hsound.2]
        exact Nat.beq_refl _
      rw [h1, h2]
      rfl

private theorem witness_clean_safe : m2CleanSafe witnessM2 = true := by decide
private theorem witness_buggy_unsafe : m2BuggySafe witnessM2 = false := by decide

/-- Constructive non-vacuity separation between corrected and borrow-dropped `monty_reduce`. -/
theorem nonvacuous_separation : m2CleanSafe ≠ m2BuggySafe :=
  clean_ne_buggy_of_bool_witness m2CleanSafe m2BuggySafe witnessM2
    witness_clean_safe witness_buggy_unsafe

end BugInjection.Mutants.M2_Monty31DropBorrow
