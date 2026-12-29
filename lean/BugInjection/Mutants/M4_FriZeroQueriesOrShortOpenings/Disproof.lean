import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.Witness

/-!
# BugInjection Mutant M4 — Formal Disproof (`0 sorry`)
-/

namespace BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings

open ConstellationCore.BugCert

private theorem m4_witness_fails : m4BuggySafe witnessM4 = false := by decide

/-- Formal disproof: bypassing `ZeroQueries` and `CommitPhaseOpeningsCountMismatch` accepts vacuous FRI proofs. -/
theorem buggy_not_safe : ¬ (∀ req : M4FriReq, m4BuggySafe req = true) :=
  disproof_forall_bool m4BuggySafe witnessM4 m4_witness_fails

end BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings
