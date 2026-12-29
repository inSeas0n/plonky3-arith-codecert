import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M2_Monty31DropBorrow.Witness

/-!
# BugInjection Mutant M2 — Formal Disproof (`0 sorry`)
-/

namespace BugInjection.Mutants.M2_Monty31DropBorrow

open ConstellationCore.BugCert

private theorem m2_witness_fails : m2BuggySafe witnessM2 = false := by decide

/-- Formal disproof: dropping borrow correction `corr` violates BabyBear `monty_reduce` soundness. -/
theorem buggy_not_safe : ¬ (∀ x : Nat, m2BuggySafe x = true) :=
  disproof_forall_bool m2BuggySafe witnessM2 m2_witness_fails

end BugInjection.Mutants.M2_Monty31DropBorrow
