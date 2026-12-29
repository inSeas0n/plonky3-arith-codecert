import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Proofs.DuplexChallengerProofs
import BugInjection.Mutants.M3_DuplexSkipClearAndTag.Witness

/-!
# BugInjection Mutant M3 — Non-Vacuity & Universal Clean Safety
-/

namespace BugInjection.Mutants.M3_DuplexSkipClearAndTag

open ConstellationCore.BugCert
open Plonky3ArithCodeCert.Spec
open Plonky3ArithCodeCert.Proofs.DuplexChallenger

private theorem p3ListNatEq_sound : ∀ (xs ys : List Nat), p3ListNatEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      unfold p3ListNatEq at h
      cases hx : Nat.beq x y with
      | false =>
          rw [hx] at h
          cases h
      | true =>
          rw [hx] at h
          have heq : x = y := Nat.eq_of_beq_eq_true hx
          have htl : xs = ys := p3ListNatEq_sound xs ys h
          rw [heq, htl]

/-- Universal clean safety: for EVERY field element `a : Nat`, `[a]` and `[a, 0]`
    produce distinct pre-permutation sponge states AND `observe` strictly clears `outputBuf`. -/
theorem clean_safe_all (a : Nat) : m3CleanSafe a = true := by
  unfold m3CleanSafe
  dsimp only
  have hsep := duplexAbsorb_babybear_separates_zero_extension a
  have hneq :
      p3ListNatEq
        (duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [a % BABYBEAR_P] })
        (duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [a % BABYBEAR_P, 0] }) =
      false := by
    cases hb :
      p3ListNatEq
        (duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [a % BABYBEAR_P] })
        (duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [a % BABYBEAR_P, 0] }) with
    | false => rfl
    | true => exact False.elim (hsep (p3ListNatEq_sound _ _ hb))
  have hclr :
      (duplexObserve { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with outputBuf := [99] } a).outputBuf = [] :=
    duplexObserve_clears_outputBuf
      { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with outputBuf := [99] } a
      (by decide)
  rw [hneq, hclr]
  rfl

private theorem witness_clean_safe : m3CleanSafe witnessM3 = true := by decide
private theorem witness_buggy_unsafe : m3BuggySafe witnessM3 = false := by decide

/-- Constructive non-vacuity separation between Frozen-Heart-hardened and unhardened `DuplexChallenger`. -/
theorem nonvacuous_separation : m3CleanSafe ≠ m3BuggySafe :=
  clean_ne_buggy_of_bool_witness m3CleanSafe m3BuggySafe witnessM3
    witness_clean_safe witness_buggy_unsafe

end BugInjection.Mutants.M3_DuplexSkipClearAndTag
