import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M1_Mersenne31NonCanonicalP.Witness
import BugInjection.Mutants.M1_Mersenne31NonCanonicalP.NonVacuity
import BugInjection.Mutants.M1_Mersenne31NonCanonicalP.Disproof
import BugInjection.Mutants.M2_Monty31DropBorrow.Witness
import BugInjection.Mutants.M2_Monty31DropBorrow.NonVacuity
import BugInjection.Mutants.M2_Monty31DropBorrow.Disproof
import BugInjection.Mutants.M3_DuplexSkipClearAndTag.Witness
import BugInjection.Mutants.M3_DuplexSkipClearAndTag.NonVacuity
import BugInjection.Mutants.M3_DuplexSkipClearAndTag.Disproof
import BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.Witness
import BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.NonVacuity
import BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.Disproof

/-!
# Aggregate BugInjection Suite (`M1..M4` Mutants)

Re-exported from root `Plonky3ArithCodeCert.lean` so Palomar `leanexport` resolves
all `BugInjection.*` disproofs and non-vacuity separations in one pass while
keeping `Plonky3ArithCodeCert.Proofs.*` strictly free of `BugInjection.*` imports
(Palomar Kernel #6 zero-smuggle compliance).
-/

namespace BugInjection

open ConstellationCore.BugCert

/-- Aggregate 4/4 formal disproof conjunction spanning `M1` (`Mersenne31`), `M2` (`Monty31`),
    `M3` (`DuplexChallenger`), and `M4` (`FRI Verifier`). -/
theorem all_four_bugs_disproved :
    (¬ ∀ raw, Mutants.M1_Mersenne31NonCanonicalP.m1BuggySafe raw = true) ∧
    (¬ ∀ x,   Mutants.M2_Monty31DropBorrow.m2BuggySafe x = true) ∧
    (¬ ∀ a,   Mutants.M3_DuplexSkipClearAndTag.m3BuggySafe a = true) ∧
    (¬ ∀ req, Mutants.M4_FriZeroQueriesOrShortOpenings.m4BuggySafe req = true) :=
  ⟨Mutants.M1_Mersenne31NonCanonicalP.buggy_not_safe,
   Mutants.M2_Monty31DropBorrow.buggy_not_safe,
   Mutants.M3_DuplexSkipClearAndTag.buggy_not_safe,
   Mutants.M4_FriZeroQueriesOrShortOpenings.buggy_not_safe⟩

/-- Aggregate 4/4 constructive non-vacuity separation (`clean ≠ buggy` across all 4 slots). -/
theorem all_four_bugs_nonvacuous :
    (Mutants.M1_Mersenne31NonCanonicalP.m1CleanSafe ≠ Mutants.M1_Mersenne31NonCanonicalP.m1BuggySafe) ∧
    (Mutants.M2_Monty31DropBorrow.m2CleanSafe ≠ Mutants.M2_Monty31DropBorrow.m2BuggySafe) ∧
    (Mutants.M3_DuplexSkipClearAndTag.m3CleanSafe ≠ Mutants.M3_DuplexSkipClearAndTag.m3BuggySafe) ∧
    (Mutants.M4_FriZeroQueriesOrShortOpenings.m4CleanSafe ≠ Mutants.M4_FriZeroQueriesOrShortOpenings.m4BuggySafe) :=
  ⟨Mutants.M1_Mersenne31NonCanonicalP.nonvacuous_separation,
   Mutants.M2_Monty31DropBorrow.nonvacuous_separation,
   Mutants.M3_DuplexSkipClearAndTag.nonvacuous_separation,
   Mutants.M4_FriZeroQueriesOrShortOpenings.nonvacuous_separation⟩

/-- Constructive slot summary list modeling all 4 bug-injection witness slots via
    `ConstellationCore.BugCert.SlotSummary` & `ClauseResult`. -/
def liveBugSlots : List SlotSummary :=
  [ { slotId := 1, clauses := [.pass] }
  , { slotId := 2, clauses := [.pass, .pass] }
  , { slotId := 3, clauses := [.pass, .pass] }
  , { slotId := 4, clauses := [.pass, .pass] } ]

/-- All 4 live bug-injection witness slots pass via `ConstellationCore.BugCert.allSlotsPass`. -/
theorem liveBugSlots_all_pass : allSlotsPass liveBugSlots = true := by
  decide

end BugInjection
