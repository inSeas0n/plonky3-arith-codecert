import Plonky3ArithCodeCert.Spec.Types
import Plonky3ArithCodeCert.Spec.SecuritySpec
import Plonky3ArithCodeCert.Spec.Mersenne31Model

/-!
# Pillar 1 Proofs: `p3-mersenne-31` Canonicality & Uniqueness (`<= {propext}`)

Strictly theorems-only (`0` `def`/`structure`/`inductive`, Palomar Kernel #6 clean).
-/

namespace Plonky3ArithCodeCert.Proofs.Mersenne31

open Plonky3ArithCodeCert.Spec

/-- Canonical uniqueness in `F_P` (`P = 2^31 - 1`): two values strictly below `P`
    with identical residues modulo `P` are identically equal. -/
theorem mersenne31_canonical_unique
    (a b : Nat) (ha : a < MERSENNE31_P) (hb : b < MERSENNE31_P)
    (hmod : a % MERSENNE31_P = b % MERSENNE31_P) : a = b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

/-- The non-canonical zero alias `val = P = 2^31 - 1` is strictly rejected by
    `evalMersenne31Deserialize` (`Mersenne31::Deserialize`). -/
theorem mersenne31_deserialize_rejects_p_zero_alias :
    evalMersenne31Deserialize MERSENNE31_P = none := rfl

/-- `m31New` always reduces into `[0, P)`. -/
theorem m31New_lt_prime (raw : Nat) : m31New raw < MERSENNE31_P :=
  Nat.mod_lt raw (by decide : 0 < MERSENNE31_P)

/-- `m31AsCanonical` collapses `P` to `0` and leaves every canonical `< P` unchanged. -/
theorem m31AsCanonical_idempotent_lt (v : Nat) (hv : v < MERSENNE31_P) :
    m31AsCanonical v = v := by
  unfold m31AsCanonical
  have hne : Nat.beq v MERSENNE31_P = false := by
    cases h : Nat.beq v MERSENNE31_P with
    | false => rfl
    | true =>
        have heq : v = MERSENNE31_P := Nat.eq_of_beq_eq_true h
        rw [heq] at hv
        exact False.elim (Nat.lt_irrefl MERSENNE31_P hv)
  rw [hne]

/-- `m31AsCanonical` maps the non-canonical zero alias `P` to canonical `0`. -/
theorem m31AsCanonical_maps_p_to_zero : m31AsCanonical MERSENNE31_P = 0 := rfl

/-- `m31FromCanonicalChecked` accepts strictly `[0, P)` and rejects `>= P`. -/
theorem m31FromCanonicalChecked_iff (raw : Nat) :
    (∃ v, m31FromCanonicalChecked raw = some v) ↔ raw < MERSENNE31_P := by
  unfold m31FromCanonicalChecked
  cases hb : Nat.blt raw MERSENNE31_P with
  | true =>
      have hlt : raw < MERSENNE31_P := Nat.le_of_ble_eq_true hb
      exact ⟨fun _ => hlt, fun _ => ⟨raw, rfl⟩⟩
  | false =>
      constructor
      · intro h
        cases h with
        | intro v hv => cases hv
      · intro hlt
        have ht : Nat.blt raw MERSENNE31_P = true := Nat.ble_eq_true_of_le hlt
        rw [ht] at hb
        cases hb

/-- Tier-1 `Mersenne31CanonicalSpec` soundness, liveness, and rejection theorem
    for `evalMersenne31Deserialize`. -/
theorem evalMersenne31Deserialize_safe (raw : Nat) :
    Mersenne31CanonicalSpec raw (evalMersenne31Deserialize raw) := by
  unfold Mersenne31CanonicalSpec evalMersenne31Deserialize
  cases hb : Nat.blt raw MERSENNE31_P with
  | true =>
      have hlt : raw < MERSENNE31_P := Nat.le_of_ble_eq_true hb
      refine ⟨?_, ?_, ?_⟩
      · intro o ho
        cases ho
        exact ⟨rfl, hlt, rfl⟩
      · intro _
        exact ⟨{ canonicalVal := raw, isZeroAlias := false }, rfl⟩
      · intro hge
        exact False.elim (Nat.not_le_of_gt hlt hge)
  | false =>
      have hge : MERSENNE31_P ≤ raw := by
        cases Nat.decLt raw MERSENNE31_P with
        | isTrue hlt =>
            have ht : Nat.blt raw MERSENNE31_P = true := Nat.ble_eq_true_of_le hlt
            rw [ht] at hb
            cases hb
        | isFalse hnot =>
            exact Nat.le_of_not_lt hnot
      refine ⟨?_, ?_, ?_⟩
      · intro o ho
        cases ho
      · intro hlt
        exact False.elim (Nat.not_le_of_gt hlt hge)
      · intro _
        rfl

end Plonky3ArithCodeCert.Proofs.Mersenne31
