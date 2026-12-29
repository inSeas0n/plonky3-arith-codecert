import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Types
import Plonky3ArithCodeCert.Spec.SecuritySpec
import Plonky3ArithCodeCert.Spec.Mersenne31Model
import Plonky3ArithCodeCert.Spec.Monty31Model
import Plonky3ArithCodeCert.Spec.DuplexChallengerModel
import Plonky3ArithCodeCert.Spec.FriVerifierModel
import Plonky3ArithCodeCert.Proofs.Mersenne31Proofs
import Plonky3ArithCodeCert.Proofs.Monty31Proofs
import Plonky3ArithCodeCert.Proofs.DuplexChallengerProofs
import Plonky3ArithCodeCert.Proofs.FriVerifierProofs

/-!
# Pillar 5 Proofs: End-to-End 4-Pillar Composition, Anti-Goodhart Dual-TCB & `ConstellationCore v3.0.0` Bridges

Zero `def`/`structure`/`inductive` declarations (100% Palomar Kernel #6 clean;
never imports `BugInjection.*`). Strictly `<= {propext}` (`0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`).
-/

namespace Plonky3ArithCodeCert.Proofs.Compositional

open ConstellationCore.BugCert
open ConstellationCore.TrustedClosure
open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open Plonky3ArithCodeCert.Spec
open Plonky3ArithCodeCert.Proofs.Mersenne31
open Plonky3ArithCodeCert.Proofs.Monty31
open Plonky3ArithCodeCert.Proofs.DuplexChallenger
open Plonky3ArithCodeCert.Proofs.FriVerifier

/-- Anti-Goodhart Dual-TCB ex-vendor dominance:
    enforcing `tier1Loc * 20 <= projOwnedLoc` (`<= 5.0%` ex-vendor) strictly dominates
    the 5-strata inclusive ratio (`tier1Loc * 20 < projOwnedLoc + vendorLoc`) whenever `vendorLoc > 0`,
    aligned with `ConstellationCore.TrustedClosure.betaLoc_inclusive_le_ex_vendor`. -/
theorem antiGoodhart_dualTcb_dominates
    (tier1Loc projOwnedLoc vendorLoc : Nat)
    (ht1 : 0 < tier1Loc) (hproj : tier1Loc * 20 ≤ projOwnedLoc) (hven : 0 < vendorLoc) :
    Plonky3DualTcbDominance tier1Loc projOwnedLoc vendorLoc ∧
    tier1Loc * projOwnedLoc ≤ tier1Loc * (projOwnedLoc + vendorLoc) := by
  have hstrict : tier1Loc * 20 < projOwnedLoc + vendorLoc :=
    Nat.lt_of_le_of_lt hproj (Nat.lt_add_of_pos_right hven)
  exact ⟨⟨ht1, hproj, hven, hstrict⟩,
         betaLoc_inclusive_le_ex_vendor tier1Loc projOwnedLoc vendorLoc⟩

/-- Anti-Goodhart gaming control: a project-owned Tier-1 breach (`10%`, `10 * 20 > 100`)
    cannot be rescued by adding `20,000` vendored LOC to the denominator. -/
theorem antiGoodhart_gaming_control_rejected :
    ¬ Plonky3DualTcbDominance 10 100 20000 := by
  intro h
  have hle : 200 ≤ 100 := h.2.1
  exact Nat.not_le_of_lt (by decide : 100 < 200) hle

/-- **Master Four-Pillar + Frozen-Heart + Dual-TCB Compositional Crown**:
    simultaneously certifies `Mersenne31` canonicality (`P1`), `Monty31` (`BabyBear` &
    `KoalaBear`) exact Montgomery reduction (`P2`), `DuplexChallenger` Frozen-Heart
    defense (`P3`, binding tightened `DuplexFiatShamirBindingSpec` alongside concrete
    `duplexObserve_clears_outputBuf` and `duplexAbsorb_separates_zero_extension`),
    FRI verifier shape/schedule/degree soundness (`P4`), and Anti-Goodhart Dual-TCB
    dominance (`P5`) across arbitrary inputs. -/
theorem plonky3_end_to_end_crown
    (rawM31 : Nat)
    (prime mu x : Nat)
    (rate width numAbsorbed outBufLen prevCap dupPrime : Nat)
    (st : DuplexState) (obsVal a : Nat)
    (hnotfull : st.inputBuf.length + 1 ≠ st.rate)
    (hrate : 2 ≤ rate) (hwidth : rate < width) (hdupPrime : 2 < dupPrime)
    (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat)
    (tier1Loc projOwnedLoc vendorLoc : Nat)
    (ht1 : 0 < tier1Loc) (hproj : tier1Loc * 20 ≤ projOwnedLoc) (hven : 0 < vendorLoc) :
    Plonky3EndToEndSafe
      rawM31 (evalMersenne31Deserialize rawM31)
      prime mu x (evalMontyReduce prime mu x)
      rate width numAbsorbed outBufLen prevCap dupPrime
      (evalDuplexTransition rate width numAbsorbed outBufLen prevCap dupPrime)
      (duplexObserve st obsVal).outputBuf
      (duplexAbsorbPrePerm { duplexInit rate width dupPrime with inputBuf := [a % dupPrime] })
      (duplexAbsorbPrePerm { duplexInit rate width dupPrime with inputBuf := [a % dupPrime, 0] })
      cfg pf numRounds (evalFriVerifyShape cfg pf numRounds)
      tier1Loc projOwnedLoc vendorLoc :=
  ⟨evalMersenne31Deserialize_safe rawM31,
   evalMontyReduce_safe prime mu x,
   evalDuplexTransition_safe rate width numAbsorbed outBufLen prevCap dupPrime,
   duplexObserve_clears_outputBuf st obsVal hnotfull,
   duplexAbsorb_separates_zero_extension a rate width dupPrime hrate hwidth hdupPrime,
   evalFriVerifyShape_safe cfg pf numRounds,
   (antiGoodhart_dualTcb_dominates tier1Loc projOwnedLoc vendorLoc ht1 hproj hven).1⟩

/-- Concrete non-vacuity inhabitation witness demonstrating simultaneous live acceptance
    across all 4 Plonky3 Tier-2 evaluators (`Mersenne31`, `BabyBear` `Monty31`,
    `DuplexChallenger` Frozen-Heart clear + `[5]` vs `[5, 0]` separation, `FRI Verifier`)
    and Anti-Goodhart Dual-TCB satisfaction. -/
theorem plonky3_crown_inhabited :
    ∃ (rawM31 prime mu x rate width numAbsorbed outBufLen prevCap dupPrime numRounds : Nat)
      (observedOutBuf prePermSingle prePermZeroExt : List Nat)
      (cfg : FriShapeConfig) (pf : FriProofShape)
      (o1 : Mersenne31DeserOut) (o2 : MontyReduceOut)
      (o3 : DuplexTransitionOut) (o4 : FriVerifyOut),
      evalMersenne31Deserialize rawM31 = some o1 ∧
      evalMontyReduce prime mu x = some o2 ∧
      evalDuplexTransition rate width numAbsorbed outBufLen prevCap dupPrime = some o3 ∧
      evalFriVerifyShape cfg pf numRounds = some o4 ∧
      Plonky3EndToEndSafe
        rawM31 (some o1)
        prime mu x (some o2)
        rate width numAbsorbed outBufLen prevCap dupPrime (some o3)
        observedOutBuf prePermSingle prePermZeroExt
        cfg pf numRounds (some o4)
        80 5000 22000 := by
  let st : DuplexState :=
    { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with outputBuf := [99] }
  let cfg : FriShapeConfig :=
    { numQueries := 2, logBlowup := 1, maxLogArity := 1,
      logFinalPolyLen := 0, committedMatrixCount := 1,
      logGlobalMaxHeight := 4, twoAdicity := 27 }
  let pf : FriProofShape :=
    { commitOpeningsLen := 3, commitCommitsLen := 3,
      commitPowWitnessesLen := 3, finalPolyLen := 1,
      allQuerySiblingLensOk := true, canonicalZeroPowOk := true }
  have h1 : evalMersenne31Deserialize 42 = some ⟨42, false⟩ := rfl
  have h2 : evalMontyReduce BABYBEAR_P BABYBEAR_MU 1 =
      some ⟨BABYBEAR_P, montyReduceCore BABYBEAR_P BABYBEAR_MU 1⟩ := rfl
  have h3 : evalDuplexTransition DUPLEX_RATE DUPLEX_WIDTH 2 0 7 BABYBEAR_P =
      some ⟨DUPLEX_RATE, DUPLEX_WIDTH, 2, 0, (7 + 2) % BABYBEAR_P⟩ := rfl
  have h4 : evalFriVerifyShape cfg pf 3 = some ⟨2, 3, 1⟩ := rfl
  refine ⟨42, BABYBEAR_P, BABYBEAR_MU, 1, DUPLEX_RATE, DUPLEX_WIDTH, 2, 0, 7, BABYBEAR_P, 3,
          (duplexObserve st 5).outputBuf,
          duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [5 % BABYBEAR_P] },
          duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [5 % BABYBEAR_P, 0] },
          cfg, pf, _, _, _, _, h1, h2, h3, h4, ?_⟩
  rw [← h1, ← h2, ← h3, ← h4]
  exact plonky3_end_to_end_crown 42 BABYBEAR_P BABYBEAR_MU 1
    DUPLEX_RATE DUPLEX_WIDTH 2 0 7 BABYBEAR_P st 5 5
    (by decide) (by decide) (by decide) (by decide)
    cfg pf 3 80 5000 22000
    (by decide) (by decide) (by decide)

/-- Native `ConstellationCore.BugCert.AntiGoodhartDualTcbSpec` soundness bridge. -/
theorem plonky3_bugcert_dual_tcb_bridge (s : AntiGoodhartDualTcbSpec)
    (h : antiGoodhartDualTcbOk s = true) :
    s.leanSafe = true ∧ s.implSafe = true ∧ s.buggySafe = false ∧
    s.hasMutantWitness = true ∧ s.tcbParityOk = true :=
  antiGoodhartDualTcbOk_sound s h

/-- Native `ConstellationCore.TrustedClosure` Palomar Kernel #6 gate bridge:
    a passing `QedLeafInputs` gate guarantees zero smuggled constants, zero axiom stubs,
    zero incomplete/sorry items, and zero forbidden axioms. -/
theorem plonky3_trustedClosure_qedLeaf_bridge (k6 : QedLeafInputs)
    (hk6 : evalQedLeafGate k6 = true) :
    k6.smuggledCount = 0 ∧
    k6.axiomStubs = 0 ∧
    k6.incompleteCount = 0 ∧
    k6.forbiddenAxioms = 0 := by
  have hq := evalQedLeafGate_sound k6 hk6
  exact ⟨hq.2.2.2.2.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩

/-- Native `ConstellationCore.CryptoPrim.addNoOverflowU32` bridge for 31-bit field limb addition. -/
theorem plonky3_u32_add_no_overflow_bridge (a b : UInt32)
    (h : addNoOverflowU32 a b = true) :
    (a + b).toNat = a.toNat + b.toNat :=
  addNoOverflowU32_sound a b h

/-- Native `ConstellationCore.CertComb.checkAll_sound` bridge over FRI fold schedules. -/
theorem plonky3_fold_schedule_checkAll_bridge (sched : List Nat) (maxArity : Nat)
    (h : checkAll (fun a => Nat.ble 1 a && Nat.ble a maxArity) sched = true) :
    ∀ a, a ∈ sched → 1 ≤ a ∧ a ≤ maxArity := by
  intro a ha
  have hb := checkAll_sound (fun x => Nat.ble 1 x && Nat.ble x maxArity) sched h a ha
  exact ⟨Nat.le_of_ble_eq_true (bool_and_left hb), Nat.le_of_ble_eq_true (bool_and_right hb)⟩

end Plonky3ArithCodeCert.Proofs.Compositional
