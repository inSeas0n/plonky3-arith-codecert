import Plonky3ArithCodeCert

/-!
# Palomar Verification Challenge (`Challenge.lean`)

Minimal-import challenge file restating 41 certified headline examples across
Pillars P1–P5 (`Mersenne31`, `Monty31` BabyBear/KoalaBear, `DuplexChallenger`,
`FRI Verifier`, Compositional crown + `ConstellationCore v3.0.0` bridges,
144-vector parity, and all 4 `BugInjection` mutants `M1`–`M4`), with exact 1:1
`#guard_msgs` axiom pins (`<= {propext}`, `0 Classical.choice`, `0 Quot.sound`,
`0 sorryAx`, `0 native_decide`).
-/

open ConstellationCore.Protocol
open ConstellationCore.BugCert
open ConstellationCore.TrustedClosure
open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open Plonky3ArithCodeCert.Spec
open Plonky3ArithCodeCert.Proofs.Mersenne31
open Plonky3ArithCodeCert.Proofs.Monty31
open Plonky3ArithCodeCert.Proofs.DuplexChallenger
open Plonky3ArithCodeCert.Proofs.FriVerifier
open Plonky3ArithCodeCert.Proofs.Compositional

/-! ### Pillar 1: `Mersenne31` Canonicality & Uniqueness -/

example (a b : Nat) (ha : a < MERSENNE31_P) (hb : b < MERSENNE31_P)
    (hmod : a % MERSENNE31_P = b % MERSENNE31_P) : a = b :=
  mersenne31_canonical_unique a b ha hb hmod

example : evalMersenne31Deserialize MERSENNE31_P = none :=
  mersenne31_deserialize_rejects_p_zero_alias

example (raw : Nat) : m31New raw < MERSENNE31_P :=
  m31New_lt_prime raw

example (v : Nat) (hv : v < MERSENNE31_P) : m31AsCanonical v = v :=
  m31AsCanonical_idempotent_lt v hv

example (raw : Nat) : (∃ v, m31FromCanonicalChecked raw = some v) ↔ raw < MERSENNE31_P :=
  m31FromCanonicalChecked_iff raw

example (raw : Nat) : Mersenne31CanonicalSpec raw (evalMersenne31Deserialize raw) :=
  evalMersenne31Deserialize_safe raw

/-! ### Pillar 2: `Monty31` (`BabyBear` & `KoalaBear`) Exact Montgomery Reduction -/

example : (BABYBEAR_P * BABYBEAR_MU) % MONTY_R = 1 ∧ 0 < BABYBEAR_P ∧ BABYBEAR_P < MONTY_R :=
  babybear_monty_params_valid

example : (KOALABEAR_P * KOALABEAR_MU) % MONTY_R = 1 ∧ 0 < KOALABEAR_P ∧ KOALABEAR_P < MONTY_R :=
  koalabear_monty_params_valid

example (prime mu x : Nat) (hinv : (prime * mu) % MONTY_R = 1)
    (hp_pos : 0 < prime) (hp_lt : prime < MONTY_R) (hx : x < MONTY_R * prime) :
    montyReduceCore prime mu x < prime ∧
    (montyReduceCore prime mu x * MONTY_R) % prime = x % prime :=
  montyReduceCore_sound prime mu x hinv hp_pos hp_lt hx

example (x : Nat) (hx : x < MONTY_R * BABYBEAR_P) :
    montyReduceCore BABYBEAR_P BABYBEAR_MU x < BABYBEAR_P ∧
    (montyReduceCore BABYBEAR_P BABYBEAR_MU x * MONTY_R) % BABYBEAR_P = x % BABYBEAR_P :=
  babybear_monty_reduce_sound x hx

example (x : Nat) (hx : x < MONTY_R * KOALABEAR_P) :
    montyReduceCore KOALABEAR_P KOALABEAR_MU x < KOALABEAR_P ∧
    (montyReduceCore KOALABEAR_P KOALABEAR_MU x * MONTY_R) % KOALABEAR_P = x % KOALABEAR_P :=
  koalabear_monty_reduce_sound x hx

example (prime mu a : Nat) (hinv : (prime * mu) % MONTY_R = 1)
    (hp_pos : 0 < prime) (hp_lt : prime < MONTY_R) (ha : a < prime) :
    montyFromMonty prime mu (montyToMonty prime a) = a :=
  monty_roundtrip_canonical prime mu a hinv hp_pos hp_lt ha

example (prime mu x : Nat) : Monty31ReductionSpec prime mu x (evalMontyReduce prime mu x) :=
  evalMontyReduce_safe prime mu x

/-! ### Pillar 3: `DuplexChallenger` Frozen-Heart Defense -/

example (st : DuplexState) (v : Nat) (hnotfull : st.inputBuf.length + 1 ≠ st.rate) :
    (duplexObserve st v).outputBuf = [] :=
  duplexObserve_clears_outputBuf st v hnotfull

example (a rate width prime : Nat)
    (hrate : 2 ≤ rate) (hwidth : rate < width) (hprime : 2 < prime) :
    duplexAbsorbPrePerm { duplexInit rate width prime with inputBuf := [a % prime] } ≠
    duplexAbsorbPrePerm { duplexInit rate width prime with inputBuf := [a % prime, 0] } :=
  duplexAbsorb_separates_zero_extension a rate width prime hrate hwidth hprime

example (a : Nat) :
    duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [a % BABYBEAR_P] } ≠
    duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [a % BABYBEAR_P, 0] } :=
  duplexAbsorb_babybear_separates_zero_extension a

example (rate width numAbsorbed outputBufLenAfterObserve prevCap prime : Nat) :
    DuplexFiatShamirBindingSpec rate width numAbsorbed outputBufLenAfterObserve prevCap prime
      (evalDuplexTransition rate width numAbsorbed outputBufLenAfterObserve prevCap prime) :=
  evalDuplexTransition_safe rate width numAbsorbed outputBufLenAfterObserve prevCap prime

example : ∀ st, Reachable duplexObsSys st → noViolation st :=
  duplexObsSys_all_reachable_safe

example : EpochMono duplexObsSys (fun st => st.core.absorbedBlocks) :=
  duplexObsSys_blocks_mono

/-! ### Pillar 4: `FRI Verifier` Shape, Schedule & Degree Soundness -/

example (logCur : Nat) (nextInput : Option Nat) (logFinal maxLogArity : Nat) :
    computeLogArity logCur nextInput logFinal maxLogArity ≤ maxLogArity :=
  computeLogArity_le_max logCur nextInput logFinal maxLogArity

example :
    foldSchedule [10] 2 3 = [3, 3, 2] ∧
    p3SumList (foldSchedule [10] 2 3) = 8 ∧
    foldSchedule [10, 6] 2 3 = [3, 1, 3, 1] ∧
    foldSchedule [4] 1 1 = [1, 1, 1] :=
  foldSchedule_reference_examples

example (inputLogHeights : List Nat) (logFinalHeight maxLogArity : Nat)
    (hmax : 1 ≤ maxLogArity)
    (hdesc : List.Pairwise (fun x y => y < x) inputLogHeights) :
    ∀ a, a ∈ foldSchedule inputLogHeights logFinalHeight maxLogArity →
      1 ≤ a ∧ a ≤ maxLogArity :=
  foldSchedule_mem_range inputLogHeights logFinalHeight maxLogArity hmax hdesc

example (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat) (hz : cfg.numQueries = 0) :
    evalFriVerifyShape cfg pf numRounds = none :=
  evalFriVerifyShape_rejects_zero_queries cfg pf numRounds hz

example (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat)
    (hne : pf.commitOpeningsLen ≠ numRounds) :
    evalFriVerifyShape cfg pf numRounds = none :=
  evalFriVerifyShape_rejects_openings_mismatch cfg pf numRounds hne

example (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat)
    (hne : pf.finalPolyLen ≠ 2 ^ cfg.logFinalPolyLen) :
    evalFriVerifyShape cfg pf numRounds = none :=
  evalFriVerifyShape_rejects_final_poly_mismatch cfg pf numRounds hne

example (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat) :
    FriVerifierScheduleSpec cfg pf numRounds (evalFriVerifyShape cfg pf numRounds) :=
  evalFriVerifyShape_safe cfg pf numRounds

example (startLog targetLog : Nat) :
    ∀ st, Reachable (friObsSys startLog targetLog) st → noViolation st :=
  friObsSys_all_reachable_safe startLog targetLog

example (startLog targetLog : Nat) :
    EpochMono (friObsSys startLog targetLog) (fun st => st.core.roundsCompleted) :=
  friObsSys_rounds_mono startLog targetLog

/-! ### Pillar 5: Compositional Crown, Dual-TCB, `ConstellationCore v3.0.0` Bridges & 144-Vector Parity -/

example (tier1Loc projOwnedLoc vendorLoc : Nat)
    (ht1 : 0 < tier1Loc) (hproj : tier1Loc * 20 ≤ projOwnedLoc) (hven : 0 < vendorLoc) :
    Plonky3DualTcbDominance tier1Loc projOwnedLoc vendorLoc ∧
    tier1Loc * projOwnedLoc ≤ tier1Loc * (projOwnedLoc + vendorLoc) :=
  antiGoodhart_dualTcb_dominates tier1Loc projOwnedLoc vendorLoc ht1 hproj hven

example : ¬ Plonky3DualTcbDominance 10 100 20000 :=
  antiGoodhart_gaming_control_rejected

example (rawM31 prime mu x rate width numAbsorbed outBufLen prevCap dupPrime : Nat)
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
  plonky3_end_to_end_crown rawM31 prime mu x rate width numAbsorbed outBufLen prevCap dupPrime
    st obsVal a hnotfull hrate hwidth hdupPrime
    cfg pf numRounds tier1Loc projOwnedLoc vendorLoc ht1 hproj hven

example :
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
        80 5000 22000 :=
  plonky3_crown_inhabited

example (k6 : QedLeafInputs) (hk6 : evalQedLeafGate k6 = true) :
    k6.smuggledCount = 0 ∧ k6.axiomStubs = 0 ∧
    k6.incompleteCount = 0 ∧ k6.forbiddenAxioms = 0 :=
  plonky3_trustedClosure_qedLeaf_bridge k6 hk6

example : allGoldenVectors.length = 144 :=
  allGoldenVectors_length

example : allParityMatch (allGoldenVectors.map toParityRow) = true :=
  allGoldenVectors_parity_certified

/-! ### BugInjection 4/4 Formal Disproofs & Slot Closure (`M1..M4`) -/

example : ¬ (∀ raw : Nat, BugInjection.Mutants.M1_Mersenne31NonCanonicalP.m1BuggySafe raw = true) :=
  BugInjection.Mutants.M1_Mersenne31NonCanonicalP.buggy_not_safe

example : ¬ (∀ x : Nat, BugInjection.Mutants.M2_Monty31DropBorrow.m2BuggySafe x = true) :=
  BugInjection.Mutants.M2_Monty31DropBorrow.buggy_not_safe

example : ¬ (∀ a : Nat, BugInjection.Mutants.M3_DuplexSkipClearAndTag.m3BuggySafe a = true) :=
  BugInjection.Mutants.M3_DuplexSkipClearAndTag.buggy_not_safe

example : ¬ (∀ req, BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.m4BuggySafe req = true) :=
  BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.buggy_not_safe

example :
    (¬ ∀ raw, BugInjection.Mutants.M1_Mersenne31NonCanonicalP.m1BuggySafe raw = true) ∧
    (¬ ∀ x,   BugInjection.Mutants.M2_Monty31DropBorrow.m2BuggySafe x = true) ∧
    (¬ ∀ a,   BugInjection.Mutants.M3_DuplexSkipClearAndTag.m3BuggySafe a = true) ∧
    (¬ ∀ req, BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.m4BuggySafe req = true) :=
  BugInjection.all_four_bugs_disproved

example : allSlotsPass BugInjection.liveBugSlots = true :=
  BugInjection.liveBugSlots_all_pass

/-! ### Exact 1:1 `#guard_msgs` Axiom Pins (`<= {propext}`, `0` Choice, `0` Quot) -/

/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_canonical_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_canonical_unique

/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_deserialize_rejects_p_zero_alias' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.mersenne31_deserialize_rejects_p_zero_alias

/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.m31New_lt_prime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.m31New_lt_prime

/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.m31AsCanonical_idempotent_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.m31AsCanonical_idempotent_lt

/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.m31FromCanonicalChecked_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.m31FromCanonicalChecked_iff

/-- info: 'Plonky3ArithCodeCert.Proofs.Mersenne31.evalMersenne31Deserialize_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Mersenne31.evalMersenne31Deserialize_safe

/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_params_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_params_valid

/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_params_valid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_params_valid

/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.montyReduceCore_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.montyReduceCore_sound

/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_reduce_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.babybear_monty_reduce_sound

/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_reduce_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.koalabear_monty_reduce_sound

/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.monty_roundtrip_canonical' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.monty_roundtrip_canonical

/-- info: 'Plonky3ArithCodeCert.Proofs.Monty31.evalMontyReduce_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Monty31.evalMontyReduce_safe

/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObserve_clears_outputBuf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObserve_clears_outputBuf

/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_separates_zero_extension' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_separates_zero_extension

/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_babybear_separates_zero_extension' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexAbsorb_babybear_separates_zero_extension

/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.evalDuplexTransition_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.evalDuplexTransition_safe

/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_all_reachable_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_all_reachable_safe

/-- info: 'Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_blocks_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.DuplexChallenger.duplexObsSys_blocks_mono

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.computeLogArity_le_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.computeLogArity_le_max

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_reference_examples' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_reference_examples

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_mem_range' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.foldSchedule_mem_range

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_zero_queries' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_zero_queries

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_openings_mismatch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_openings_mismatch

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_final_poly_mismatch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_rejects_final_poly_mismatch

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.evalFriVerifyShape_safe

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_all_reachable_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_all_reachable_safe

/-- info: 'Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_rounds_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.FriVerifier.friObsSys_rounds_mono

/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_dualTcb_dominates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_dualTcb_dominates

/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_gaming_control_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.antiGoodhart_gaming_control_rejected

/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_end_to_end_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_end_to_end_crown

/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_crown_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_crown_inhabited

/-- info: 'Plonky3ArithCodeCert.Proofs.Compositional.plonky3_trustedClosure_qedLeaf_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Proofs.Compositional.plonky3_trustedClosure_qedLeaf_bridge

/-- info: 'Plonky3ArithCodeCert.Spec.allGoldenVectors_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Spec.allGoldenVectors_length

/-- info: 'Plonky3ArithCodeCert.Spec.allGoldenVectors_parity_certified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Plonky3ArithCodeCert.Spec.allGoldenVectors_parity_certified

/-- info: 'BugInjection.Mutants.M1_Mersenne31NonCanonicalP.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1_Mersenne31NonCanonicalP.buggy_not_safe

/-- info: 'BugInjection.Mutants.M2_Monty31DropBorrow.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2_Monty31DropBorrow.buggy_not_safe

/-- info: 'BugInjection.Mutants.M3_DuplexSkipClearAndTag.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3_DuplexSkipClearAndTag.buggy_not_safe

/-- info: 'BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings.buggy_not_safe

/-- info: 'BugInjection.all_four_bugs_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.all_four_bugs_disproved

/-- info: 'BugInjection.liveBugSlots_all_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.liveBugSlots_all_pass
