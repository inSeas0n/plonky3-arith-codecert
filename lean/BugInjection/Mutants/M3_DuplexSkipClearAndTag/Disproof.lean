import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M3_DuplexSkipClearAndTag.Witness

/-!
# BugInjection Mutant M3 — Formal Disproof (`0 sorry`)
-/

namespace BugInjection.Mutants.M3_DuplexSkipClearAndTag

open ConstellationCore.BugCert

private theorem m3_witness_fails : m3BuggySafe witnessM3 = false := by decide

/-- Formal disproof: dropping output-buffer clear and capacity length-tag enables Frozen-Heart collisions. -/
theorem buggy_not_safe : ¬ (∀ a : Nat, m3BuggySafe a = true) :=
  disproof_forall_bool m3BuggySafe witnessM3 m3_witness_fails

end BugInjection.Mutants.M3_DuplexSkipClearAndTag
