import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Types

/-!
# Tier-1 Normative Security Specifications for `Plonky3/Plonky3` (`0.8.0`)

Human-auditable normative security predicates (Stratum 1, `<= 5.0%` project-owned
ex-vendor LOC, including transitive import closure `SecuritySpec + Types`).
Zero calls to Tier-2 validators; every `Option`-returning predicate states
independent semantic preconditions with bidirectional soundness, liveness,
and rejection clauses so trivial `none` or constant stubs cannot satisfy Tier-1.
-/

namespace Plonky3ArithCodeCert.Spec

/-- P1: `Mersenne31` canonical deserialization (`val < 2^31 - 1`), rejecting the
    non-canonical zero alias `val = P` and all out-of-range `u32` inputs. -/
def Mersenne31CanonicalSpec (raw : Nat) (out : Option Mersenne31DeserOut) : Prop :=
  (∀ o, out = some o →
    o.canonicalVal = raw ∧
    o.canonicalVal < MERSENNE31_P ∧
    o.isZeroAlias = false) ∧
  (raw < MERSENNE31_P → ∃ o, out = some o) ∧
  (MERSENNE31_P ≤ raw → out = none)

/-- P2: `Monty31` (`BabyBear` & `KoalaBear`) `monty_reduce` range `< P` and exact
    Montgomery congruence `(res * 2^32) % P = x % P` over `[0, 2^32 * P)`. -/
def Monty31ReductionSpec (prime mu x : Nat) (out : Option MontyReduceOut) : Prop :=
  (∀ o, out = some o →
    o.prime = prime ∧
    o.reduced < prime ∧
    (o.reduced * MONTY_R) % prime = x % prime) ∧
  (((prime * mu) % MONTY_R = 1 ∧ 0 < prime ∧ prime < MONTY_R ∧ x < MONTY_R * prime) →
    ∃ o, out = some o) ∧
  ((MONTY_R * prime ≤ x ∨ prime = 0 ∨ MONTY_R ≤ prime ∨ (prime * mu) % MONTY_R ≠ 1) →
    out = none)

/-- P3: `DuplexChallenger` Frozen-Heart defense: `observe()` clears `output_buffer`,
    and non-empty absorption binds `numAbsorbed` (`1 <= numAbsorbed <= rate < width`,
    `rate < prime`) into the capacity length-tag slot (`(prevCap + numAbsorbed) % prime ≠ prevCap % prime`). -/
def DuplexFiatShamirBindingSpec
    (rate width numAbsorbed outputBufLenAfterObserve prevCap prime : Nat)
    (out : Option DuplexTransitionOut) : Prop :=
  (∀ o, out = some o →
    o.outputBufLenAfterObserve = 0 ∧
    1 ≤ o.numAbsorbed ∧
    o.numAbsorbed ≤ o.rate ∧
    o.rate < o.width ∧
    o.rate < prime ∧
    o.capLenTag = (prevCap + o.numAbsorbed) % prime ∧
    o.capLenTag ≠ prevCap % prime) ∧
  ((1 ≤ numAbsorbed ∧ numAbsorbed ≤ rate ∧ rate < width ∧ rate < prime ∧
    outputBufLenAfterObserve = 0) →
    ∃ o, out = some o) ∧
  ((numAbsorbed = 0 ∨ rate < numAbsorbed ∨ width ≤ rate ∨ prime ≤ rate ∨
    0 < outputBufLenAfterObserve) →
    out = none)

/-- P4: FRI verifier proof-shape & schedule safety (`ZeroQueries`, `ZeroBlowup`,
    `ZeroFoldingArity`, `NoCommittedMatrices`, `GlobalMaxHeightTooLarge`,
    `CommitPhaseOpeningsCountMismatch`, `CommitRoundCountMismatch`,
    `CommitPowWitnessCountMismatch`, `FinalPolyLengthMismatch`). -/
def FriVerifierScheduleSpec
    (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat)
    (out : Option FriVerifyOut) : Prop :=
  (∀ o, out = some o →
    1 ≤ cfg.numQueries ∧
    1 ≤ cfg.logBlowup ∧
    1 ≤ cfg.maxLogArity ∧
    1 ≤ cfg.committedMatrixCount ∧
    cfg.logGlobalMaxHeight ≤ cfg.twoAdicity ∧
    pf.commitOpeningsLen = numRounds ∧
    pf.commitCommitsLen = numRounds ∧
    pf.commitPowWitnessesLen = numRounds ∧
    pf.finalPolyLen = 2 ^ cfg.logFinalPolyLen ∧
    pf.allQuerySiblingLensOk = true ∧
    pf.canonicalZeroPowOk = true ∧
    o.numQueries = cfg.numQueries ∧
    o.numRounds = numRounds ∧
    o.expectedFinalPolyLen = 2 ^ cfg.logFinalPolyLen) ∧
  ((1 ≤ cfg.numQueries ∧ 1 ≤ cfg.logBlowup ∧ 1 ≤ cfg.maxLogArity ∧
    1 ≤ cfg.committedMatrixCount ∧ cfg.logGlobalMaxHeight ≤ cfg.twoAdicity ∧
    pf.commitOpeningsLen = numRounds ∧ pf.commitCommitsLen = numRounds ∧
    pf.commitPowWitnessesLen = numRounds ∧ pf.finalPolyLen = 2 ^ cfg.logFinalPolyLen ∧
    pf.allQuerySiblingLensOk = true ∧ pf.canonicalZeroPowOk = true) →
    ∃ o, out = some o) ∧
  ((cfg.numQueries = 0 ∨ cfg.logBlowup = 0 ∨ cfg.maxLogArity = 0 ∨
    cfg.committedMatrixCount = 0 ∨ cfg.twoAdicity < cfg.logGlobalMaxHeight ∨
    pf.commitOpeningsLen ≠ numRounds ∨ pf.commitCommitsLen ≠ numRounds ∨
    pf.commitPowWitnessesLen ≠ numRounds ∨ pf.finalPolyLen ≠ 2 ^ cfg.logFinalPolyLen ∨
    pf.allQuerySiblingLensOk = false ∨ pf.canonicalZeroPowOk = false) →
    out = none)

/-- P5a: Anti-Goodhart Dual-TCB ex-vendor dominance (`tier1 * 20 <= proj -> tier1 * 20 < proj + vendor`). -/
def Plonky3DualTcbDominance (tier1Loc projOwnedLoc vendorLoc : Nat) : Prop :=
  0 < tier1Loc ∧
  tier1Loc * 20 ≤ projOwnedLoc ∧
  0 < vendorLoc ∧
  tier1Loc * 20 < projOwnedLoc + vendorLoc

/-- P5b: End-to-end 4-pillar + Frozen-Heart + Dual-TCB compositional safety contract for `Plonky3/Plonky3`. -/
def Plonky3EndToEndSafe
    (rawM31 : Nat) (o1 : Option Mersenne31DeserOut)
    (prime mu x : Nat) (o2 : Option MontyReduceOut)
    (rate width numAbsorbed outBufLen prevCap dupPrime : Nat) (o3 : Option DuplexTransitionOut)
    (observedOutBuf prePermSingle prePermZeroExt : List Nat)
    (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat) (o4 : Option FriVerifyOut)
    (tier1Loc projOwnedLoc vendorLoc : Nat) : Prop :=
  Mersenne31CanonicalSpec rawM31 o1 ∧
  Monty31ReductionSpec prime mu x o2 ∧
  DuplexFiatShamirBindingSpec rate width numAbsorbed outBufLen prevCap dupPrime o3 ∧
  observedOutBuf = [] ∧
  prePermSingle ≠ prePermZeroExt ∧
  FriVerifierScheduleSpec cfg pf numRounds o4 ∧
  Plonky3DualTcbDominance tier1Loc projOwnedLoc vendorLoc

end Plonky3ArithCodeCert.Spec
