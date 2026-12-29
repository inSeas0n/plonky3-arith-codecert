import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Proofs.Mersenne31Proofs
import BugInjection.Mutants.M1_Mersenne31NonCanonicalP.Witness

/-!
# BugInjection Mutant M1 — Non-Vacuity & Universal Clean Safety
-/

namespace BugInjection.Mutants.M1_Mersenne31NonCanonicalP

open ConstellationCore.BugCert
open Plonky3ArithCodeCert.Spec
open Plonky3ArithCodeCert.Proofs.Mersenne31

/-- Universal clean safety: `evalMersenne31Deserialize` strictly rejects every `raw >= P`
    and returns canonical `< P` on every `raw < P`. -/
theorem clean_safe_all (raw : Nat) : m1CleanSafe raw = true := by
  unfold m1CleanSafe evalMersenne31Deserialize
  cases hb : Nat.blt raw MERSENNE31_P with
  | true => exact hb
  | false => rfl

private theorem witness_clean_safe : m1CleanSafe witnessM1 = true := by decide
private theorem witness_buggy_unsafe : m1BuggySafe witnessM1 = false := by decide

/-- Constructive non-vacuity separation between strict `< P` and relaxed `<= P` deserialization. -/
theorem nonvacuous_separation : m1CleanSafe ≠ m1BuggySafe :=
  clean_ne_buggy_of_bool_witness m1CleanSafe m1BuggySafe witnessM1
    witness_clean_safe witness_buggy_unsafe

end BugInjection.Mutants.M1_Mersenne31NonCanonicalP
