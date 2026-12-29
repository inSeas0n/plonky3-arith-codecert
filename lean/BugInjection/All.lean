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

/-- Dynamically evaluated slot summary list computing every `ClauseResult` from
    actual clean-vs-buggy witness predicates across all 4 bug-injection slots
    (`M1`: `Mersenne31` non-canonical `P`, `M2`: `BabyBear` & `KoalaBear` borrow drop,
    `M3`: `DuplexChallenger` length-tag & output-clear, `M4`: FRI `ZeroQueries` &
    truncated openings) via `ConstellationCore.BugCert.SlotSummary`. -/
def liveBugSlots : List SlotSummary :=
  let m1Ok :=
    Mutants.M1_Mersenne31NonCanonicalP.m1CleanSafe Mutants.M1_Mersenne31NonCanonicalP.witnessM1 &&
    !Mutants.M1_Mersenne31NonCanonicalP.m1BuggySafe Mutants.M1_Mersenne31NonCanonicalP.witnessM1
  let m2BbOk :=
    Mutants.M2_Monty31DropBorrow.m2CleanSafe Mutants.M2_Monty31DropBorrow.witnessM2 &&
    !Mutants.M2_Monty31DropBorrow.m2BuggySafe Mutants.M2_Monty31DropBorrow.witnessM2
  let m2KbOk :=
    Nat.blt
      (Plonky3ArithCodeCert.Spec.montyReduceCore
        Plonky3ArithCodeCert.Spec.KOALABEAR_P Plonky3ArithCodeCert.Spec.KOALABEAR_MU
        Mutants.M2_Monty31DropBorrow.witnessM2)
      Plonky3ArithCodeCert.Spec.KOALABEAR_P &&
    !(Nat.blt
      (Mutants.M2_Monty31DropBorrow.m2BuggyMontyReduce
        Plonky3ArithCodeCert.Spec.KOALABEAR_P Plonky3ArithCodeCert.Spec.KOALABEAR_MU
        Mutants.M2_Monty31DropBorrow.witnessM2)
      Plonky3ArithCodeCert.Spec.KOALABEAR_P)
  let m3TagOk :=
    Mutants.M3_DuplexSkipClearAndTag.m3CleanSafe Mutants.M3_DuplexSkipClearAndTag.witnessM3 &&
    !Mutants.M3_DuplexSkipClearAndTag.m3BuggySafe Mutants.M3_DuplexSkipClearAndTag.witnessM3
  let stWithOut :=
    { Plonky3ArithCodeCert.Spec.duplexInit
        Plonky3ArithCodeCert.Spec.DUPLEX_RATE Plonky3ArithCodeCert.Spec.DUPLEX_WIDTH
        Plonky3ArithCodeCert.Spec.BABYBEAR_P with outputBuf := [99] }
  let m3ClearOk :=
    Nat.beq
      (Plonky3ArithCodeCert.Spec.duplexObserve stWithOut Mutants.M3_DuplexSkipClearAndTag.witnessM3).outputBuf.length 0 &&
    !(Nat.beq
      (Mutants.M3_DuplexSkipClearAndTag.m3BuggyObserve stWithOut Mutants.M3_DuplexSkipClearAndTag.witnessM3).outputBuf.length 0)
  let m4ZeroQOk :=
    Mutants.M4_FriZeroQueriesOrShortOpenings.m4CleanSafe Mutants.M4_FriZeroQueriesOrShortOpenings.witnessM4 &&
    !Mutants.M4_FriZeroQueriesOrShortOpenings.m4BuggySafe Mutants.M4_FriZeroQueriesOrShortOpenings.witnessM4
  let m4ShortReq :=
    { Mutants.M4_FriZeroQueriesOrShortOpenings.witnessM4 with
      cfg := { Mutants.M4_FriZeroQueriesOrShortOpenings.witnessM4.cfg with numQueries := 2 } }
  let m4ShortOk :=
    Mutants.M4_FriZeroQueriesOrShortOpenings.m4CleanSafe m4ShortReq &&
    !Mutants.M4_FriZeroQueriesOrShortOpenings.m4BuggySafe m4ShortReq
  [ { slotId := 1, clauses := [if m1Ok then .pass else .fail 101] }
  , { slotId := 2, clauses := [if m2BbOk then .pass else .fail 201, if m2KbOk then .pass else .fail 202] }
  , { slotId := 3, clauses := [if m3TagOk then .pass else .fail 301, if m3ClearOk then .pass else .fail 302] }
  , { slotId := 4, clauses := [if m4ZeroQOk then .pass else .fail 401, if m4ShortOk then .pass else .fail 402] } ]

/-- All 4 dynamically evaluated live bug-injection witness slots pass via
    `ConstellationCore.BugCert.allSlotsPass`. -/
theorem liveBugSlots_all_pass : allSlotsPass liveBugSlots = true := by
  decide

end BugInjection
