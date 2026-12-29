import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Proofs.FriVerifierProofs
import BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.Witness

/-!
# BugInjection Mutant M4 — Non-Vacuity & Universal Clean Safety
-/

namespace BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings

open ConstellationCore.BugCert
open Plonky3ArithCodeCert.Spec
open Plonky3ArithCodeCert.Proofs.FriVerifier

private theorem nat_ne_of_beq_f {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  rw [heq] at h
  have ht := Nat.beq_refl b
  rw [ht] at h; cases h

/-- Universal clean safety: `evalFriVerifyShape` rejects every `0`-query or short-openings FRI proof. -/
theorem clean_safe_all (req : M4FriReq) : m4CleanSafe req = true := by
  unfold m4CleanSafe
  dsimp only
  cases hq : Nat.beq req.cfg.numQueries 0 with
  | true =>
      have hz : req.cfg.numQueries = 0 := Nat.eq_of_beq_eq_true hq
      have hnone := evalFriVerifyShape_rejects_zero_queries req.cfg req.pf req.numRounds hz
      rw [hnone]
      rfl
  | false =>
      cases ho : Nat.beq req.pf.commitOpeningsLen req.numRounds with
      | true =>
          cases evalFriVerifyShape req.cfg req.pf req.numRounds <;> rfl
      | false =>
          have hne : req.pf.commitOpeningsLen ≠ req.numRounds := nat_ne_of_beq_f ho
          have hnone := evalFriVerifyShape_rejects_openings_mismatch req.cfg req.pf req.numRounds hne
          rw [hnone]
          rfl

private theorem witness_clean_safe : m4CleanSafe witnessM4 = true := by decide
private theorem witness_buggy_unsafe : m4BuggySafe witnessM4 = false := by decide

/-- Constructive non-vacuity separation between guarded and bypassed FRI shape verification. -/
theorem nonvacuous_separation : m4CleanSafe ≠ m4BuggySafe :=
  clean_ne_buggy_of_bool_witness m4CleanSafe m4BuggySafe witnessM4
    witness_clean_safe witness_buggy_unsafe

end BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings
