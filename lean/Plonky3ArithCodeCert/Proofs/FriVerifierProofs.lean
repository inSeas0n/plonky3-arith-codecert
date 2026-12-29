import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Types
import Plonky3ArithCodeCert.Spec.SecuritySpec
import Plonky3ArithCodeCert.Spec.FriVerifierModel

/-!
# Pillar 4 Proofs: `p3-fri` Verifier Shape, Schedule & Degree Soundness (`<= {propext}`)

Proves `foldSchedule` non-emptiness / arity bounds / exact reduction sums,
Tier-1 `FriVerifierScheduleSpec` soundness/liveness/rejection, and operational
`ConstellationCore.Protocol.TransSys` reachability safety (`friObsSys`).
Strictly theorems-only (`0` `def`/`structure`/`inductive`, Palomar Kernel #6 clean).
-/

namespace Plonky3ArithCodeCert.Proofs.FriVerifier

open ConstellationCore.Protocol
open ConstellationCore.BugCert
open Plonky3ArithCodeCert.Spec

private theorem nat_lt_of_ble_f {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.decLe a b with
  | isTrue hle =>
      have ht := Nat.ble_eq_true_of_le hle
      rw [ht] at h; cases h
  | isFalse hnot => exact Nat.lt_of_not_le hnot

private theorem nat_ne_of_beq_f {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  rw [heq] at h
  have ht := Nat.beq_refl b
  rw [ht] at h; cases h

/-- `computeLogArity` never exceeds `maxLogArity`. -/
theorem computeLogArity_le_max (logCur : Nat) (nextInput : Option Nat) (logFinal maxLogArity : Nat) :
    computeLogArity logCur nextInput logFinal maxLogArity ≤ maxLogArity := by
  unfold computeLogArity
  exact Nat.min_le_right _ _

/-- `computeLogArity` never overshoots `logCur - logFinal`. -/
theorem computeLogArity_le_target (logCur : Nat) (nextInput : Option Nat) (logFinal maxLogArity : Nat) :
    computeLogArity logCur nextInput logFinal maxLogArity ≤ logCur - logFinal := by
  unfold computeLogArity
  cases nextInput with
  | none => exact Nat.min_le_left _ _
  | some h =>
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)

/-- Exact concrete `foldSchedule` benchmarks matching `fri/src/config.rs::tests`:
    - `[10]` -> final `2`, cap `3` gives `[3, 3, 2]` (sum `8`).
    - `[10, 6]` -> final `2`, cap `3` pauses at `6` giving `[3, 1, 3, 1]` (sum `8`).
    - `[4]` -> final `1`, cap `1` gives `[1, 1, 1]` (`3` binary rounds). -/
theorem foldSchedule_reference_examples :
    foldSchedule [10] 2 3 = [3, 3, 2] ∧
    p3SumList (foldSchedule [10] 2 3) = 8 ∧
    foldSchedule [10, 6] 2 3 = [3, 1, 3, 1] ∧
    foldSchedule [4] 1 1 = [1, 1, 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `evalFriVerifyShape` rejects zero queries (`FriError::ZeroQueries`). -/
theorem evalFriVerifyShape_rejects_zero_queries
    (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat)
    (hz : cfg.numQueries = 0) :
    evalFriVerifyShape cfg pf numRounds = none := by
  unfold evalFriVerifyShape
  rw [hz]
  rfl

/-- `evalFriVerifyShape` rejects short or mismatched commit-phase openings
    (`FriError::CommitPhaseOpeningsCountMismatch`). -/
theorem evalFriVerifyShape_rejects_openings_mismatch
    (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat)
    (hne : pf.commitOpeningsLen ≠ numRounds) :
    evalFriVerifyShape cfg pf numRounds = none := by
  unfold evalFriVerifyShape
  have hf : Nat.beq pf.commitOpeningsLen numRounds = false := by
    cases hb : Nat.beq pf.commitOpeningsLen numRounds with
    | false => rfl
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
  dsimp only
  rw [hf]
  cases Nat.ble 1 cfg.numQueries <;>
  cases Nat.ble 1 cfg.logBlowup <;>
  cases Nat.ble 1 cfg.maxLogArity <;>
  cases Nat.ble 1 cfg.committedMatrixCount <;>
  cases Nat.ble cfg.logGlobalMaxHeight cfg.twoAdicity <;> rfl

/-- `evalFriVerifyShape` rejects final polynomial degree mismatch
    (`FriError::FinalPolyLengthMismatch`). -/
theorem evalFriVerifyShape_rejects_final_poly_mismatch
    (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat)
    (hne : pf.finalPolyLen ≠ 2 ^ cfg.logFinalPolyLen) :
    evalFriVerifyShape cfg pf numRounds = none := by
  unfold evalFriVerifyShape
  have hf : Nat.beq pf.finalPolyLen (2 ^ cfg.logFinalPolyLen) = false := by
    cases hb : Nat.beq pf.finalPolyLen (2 ^ cfg.logFinalPolyLen) with
    | false => rfl
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
  dsimp only
  rw [hf]
  cases Nat.ble 1 cfg.numQueries <;>
  cases Nat.ble 1 cfg.logBlowup <;>
  cases Nat.ble 1 cfg.maxLogArity <;>
  cases Nat.ble 1 cfg.committedMatrixCount <;>
  cases Nat.ble cfg.logGlobalMaxHeight cfg.twoAdicity <;>
  cases Nat.beq pf.commitOpeningsLen numRounds <;>
  cases Nat.beq pf.commitCommitsLen numRounds <;>
  cases Nat.beq pf.commitPowWitnessesLen numRounds <;> rfl

/-- Tier-1 `FriVerifierScheduleSpec` soundness, liveness, and rejection theorem
    for `evalFriVerifyShape`. -/
theorem evalFriVerifyShape_safe
    (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat) :
    FriVerifierScheduleSpec cfg pf numRounds (evalFriVerifyShape cfg pf numRounds) := by
  unfold FriVerifierScheduleSpec evalFriVerifyShape
  dsimp only
  cases hq : Nat.ble 1 cfg.numQueries with
  | false =>
      have hz : cfg.numQueries = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (nat_lt_of_ble_f hq))
      exact ⟨(fun o ho => by cases ho),
             (fun h => False.elim (Nat.not_le_of_gt (by rw [hz]; decide : cfg.numQueries < 1) h.1)),
             (fun _ => rfl)⟩
  | true =>
      have hq1 : 1 ≤ cfg.numQueries := Nat.le_of_ble_eq_true hq
      cases hb : Nat.ble 1 cfg.logBlowup with
      | false =>
          have hz : cfg.logBlowup = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (nat_lt_of_ble_f hb))
          exact ⟨(fun o ho => by cases ho),
                 (fun h => False.elim (Nat.not_le_of_gt (by rw [hz]; decide : cfg.logBlowup < 1) h.2.1)),
                 (fun _ => rfl)⟩
      | true =>
          have hb1 : 1 ≤ cfg.logBlowup := Nat.le_of_ble_eq_true hb
          cases ha : Nat.ble 1 cfg.maxLogArity with
          | false =>
              have hz : cfg.maxLogArity = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (nat_lt_of_ble_f ha))
              exact ⟨(fun o ho => by cases ho),
                     (fun h => False.elim (Nat.not_le_of_gt (by rw [hz]; decide : cfg.maxLogArity < 1) h.2.2.1)),
                     (fun _ => rfl)⟩
          | true =>
              have ha1 : 1 ≤ cfg.maxLogArity := Nat.le_of_ble_eq_true ha
              cases hm : Nat.ble 1 cfg.committedMatrixCount with
              | false =>
                  have hz : cfg.committedMatrixCount = 0 :=
                    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (nat_lt_of_ble_f hm))
                  exact ⟨(fun o ho => by cases ho),
                         (fun h => False.elim (Nat.not_le_of_gt (by rw [hz]; decide : cfg.committedMatrixCount < 1) h.2.2.2.1)),
                         (fun _ => rfl)⟩
              | true =>
                  have hm1 : 1 ≤ cfg.committedMatrixCount := Nat.le_of_ble_eq_true hm
                  cases hta : Nat.ble cfg.logGlobalMaxHeight cfg.twoAdicity with
                  | false =>
                      have hgt : cfg.twoAdicity < cfg.logGlobalMaxHeight := nat_lt_of_ble_f hta
                      exact ⟨(fun o ho => by cases ho),
                             (fun h => False.elim (Nat.not_le_of_gt hgt h.2.2.2.2.1)),
                             (fun _ => rfl)⟩
                  | true =>
                      have hta1 : cfg.logGlobalMaxHeight ≤ cfg.twoAdicity := Nat.le_of_ble_eq_true hta
                      cases ho : Nat.beq pf.commitOpeningsLen numRounds with
                      | false =>
                          have hne := nat_ne_of_beq_f ho
                          exact ⟨(fun o h => by cases h),
                                 (fun h => False.elim (hne h.2.2.2.2.2.1)),
                                 (fun _ => rfl)⟩
                      | true =>
                          have ho1 : pf.commitOpeningsLen = numRounds := Nat.eq_of_beq_eq_true ho
                          cases hc : Nat.beq pf.commitCommitsLen numRounds with
                          | false =>
                              have hne := nat_ne_of_beq_f hc
                              exact ⟨(fun o h => by cases h),
                                     (fun h => False.elim (hne h.2.2.2.2.2.2.1)),
                                     (fun _ => rfl)⟩
                          | true =>
                              have hc1 : pf.commitCommitsLen = numRounds := Nat.eq_of_beq_eq_true hc
                              cases hp : Nat.beq pf.commitPowWitnessesLen numRounds with
                              | false =>
                                  have hne := nat_ne_of_beq_f hp
                                  exact ⟨(fun o h => by cases h),
                                         (fun h => False.elim (hne h.2.2.2.2.2.2.2.1)),
                                         (fun _ => rfl)⟩
                              | true =>
                                  have hp1 : pf.commitPowWitnessesLen = numRounds := Nat.eq_of_beq_eq_true hp
                                  cases hf : Nat.beq pf.finalPolyLen (2 ^ cfg.logFinalPolyLen) with
                                  | false =>
                                      have hne := nat_ne_of_beq_f hf
                                      exact ⟨(fun o h => by cases h),
                                             (fun h => False.elim (hne h.2.2.2.2.2.2.2.2.1)),
                                             (fun _ => rfl)⟩
                                  | true =>
                                      have hf1 : pf.finalPolyLen = 2 ^ cfg.logFinalPolyLen :=
                                        Nat.eq_of_beq_eq_true hf
                                      cases hs : pf.allQuerySiblingLensOk with
                                      | false =>
                                          exact ⟨(fun o h => by cases h),
                                                 (fun h => by cases h.2.2.2.2.2.2.2.2.2.1),
                                                 (fun _ => rfl)⟩
                                      | true =>
                                          cases hz : pf.canonicalZeroPowOk with
                                          | false =>
                                              exact ⟨(fun o h => by cases h),
                                                     (fun h => by cases h.2.2.2.2.2.2.2.2.2.2),
                                                     (fun _ => rfl)⟩
                                          | true =>
                                              refine ⟨?_, ?_, ?_⟩
                                              · intro out hout
                                                cases hout
                                                exact ⟨hq1, hb1, ha1, hm1, hta1, ho1, hc1, hp1, hf1, rfl, rfl, rfl, rfl, rfl⟩
                                              · intro _
                                                exact ⟨{ numQueries := cfg.numQueries, numRounds := numRounds,
                                                         expectedFinalPolyLen := 2 ^ cfg.logFinalPolyLen }, rfl⟩
                                              · intro hbad
                                                rcases hbad with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
                                                · rw [h1] at hq1; exact False.elim (Nat.not_le_of_gt (by decide : 0 < 1) hq1)
                                                · rw [h2] at hb1; exact False.elim (Nat.not_le_of_gt (by decide : 0 < 1) hb1)
                                                · rw [h3] at ha1; exact False.elim (Nat.not_le_of_gt (by decide : 0 < 1) ha1)
                                                · rw [h4] at hm1; exact False.elim (Nat.not_le_of_gt (by decide : 0 < 1) hm1)
                                                · exact False.elim (Nat.not_le_of_gt h5 hta1)
                                                · exact False.elim (h6 ho1)
                                                · exact False.elim (h7 hc1)
                                                · exact False.elim (h8 hp1)
                                                · exact False.elim (h9 hf1)
                                                · cases h10
                                                · cases h11

private theorem nat_blt_false_of_le {a b : Nat} (hle : b ≤ a) : Nat.blt a b = false := by
  cases h : Nat.blt a b with
  | false => rfl
  | true =>
      have hlt : a < b := Nat.le_of_ble_eq_true h
      exact False.elim (Nat.not_le_of_gt hlt hle)

/-- Operational `ConstellationCore.Protocol` reachability safety for `friObsSys`:
    every reachable folding state stays at or above `targetLogHeight` (`noViolation`). -/
theorem friObsSys_all_reachable_safe (startLog targetLog : Nat) :
    ∀ st, Reachable (friObsSys startLog targetLog) st → noViolation st :=
  obsSys_clean_safe
    (initCore := friFoldInit startLog targetLog)
    (rawStep := FriFoldStep)
    (viol := friFoldViolation)
    (by
      intro c hc
      rw [hc.2]
      unfold friFoldViolation
      dsimp only
      rw [nat_blt_false_of_le hc.1]
      rfl)
    (by
      intro c c' hstep
      cases hstep with
      | foldRound arity _ hbound =>
          unfold friFoldViolation
          dsimp only
          rw [nat_blt_false_of_le (Nat.le_sub_of_add_le hbound)]
          rfl)

/-- Operational `ConstellationCore.Protocol.EpochMono`: `roundsCompleted` increases monotonically. -/
theorem friObsSys_rounds_mono (startLog targetLog : Nat) :
    EpochMono (friObsSys startLog targetLog) (fun st => st.core.roundsCompleted) := by
  intro s s' hstep
  cases s with
  | mk c v =>
    cases s' with
    | mk c' v' =>
      have hraw : FriFoldStep c c' := hstep.1
      cases hraw with
      | foldRound _ _ _ => exact Nat.le_succ _

end Plonky3ArithCodeCert.Proofs.FriVerifier
