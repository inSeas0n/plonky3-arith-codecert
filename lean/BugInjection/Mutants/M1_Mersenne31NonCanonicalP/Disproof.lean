import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M1_Mersenne31NonCanonicalP.Witness

/-!
# BugInjection Mutant M1 — Formal Disproof (`0 sorry`)
-/

namespace BugInjection.Mutants.M1_Mersenne31NonCanonicalP

open ConstellationCore.BugCert

private theorem m1_witness_fails : m1BuggySafe witnessM1 = false := by decide

/-- Formal disproof: accepting `val <= P` admits the non-canonical zero alias `val = P`. -/
theorem buggy_not_safe : ¬ (∀ raw : Nat, m1BuggySafe raw = true) :=
  disproof_forall_bool m1BuggySafe witnessM1 m1_witness_fails

end BugInjection.Mutants.M1_Mersenne31NonCanonicalP
