import Plonky3ArithCodeCert

/-!
Negative control 02: falsifies claiming borrow-dropped `monty_reduce` (`M2`)
is safe on `witnessM2 = 1` over BabyBear.
Must fail with Lean kernel refutation (`is false`).
-/

open BugInjection.Mutants.M2_Monty31DropBorrow

theorem neg_02_monty_drop_borrow_safe :
    m2BuggySafe witnessM2 = true := by
  decide
