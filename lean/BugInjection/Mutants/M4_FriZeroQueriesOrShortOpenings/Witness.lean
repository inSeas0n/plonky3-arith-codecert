import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.FriVerifierModel

/-!
# BugInjection Mutant M4 — Witness (`m04_fri_allow_zero_queries_or_short_openings.diff`)

Targets `fri/src/verifier.rs::verify_fri`: bypassing the `ZeroQueries` and
`CommitPhaseOpeningsCountMismatch` guards accepts vacuous `0`-query FRI proofs
and proofs whose truncated `commit_phase_openings` silently skip trailing rounds.
-/

namespace BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings

open Plonky3ArithCodeCert.Spec

/-- Input bundle for Mutant M4 (`config`, `proof shape`, `derived numRounds`). -/
structure M4FriReq where
  cfg : FriShapeConfig
  pf : FriProofShape
  numRounds : Nat
  deriving DecidableEq, Repr

/-- Clean safety invariant: any instance with `numQueries = 0` OR `commitOpeningsLen ≠ numRounds`
    MUST be rejected (`none`) by `evalFriVerifyShape`. -/
def m4CleanSafe (req : M4FriReq) : Bool :=
  let invalid := Nat.beq req.cfg.numQueries 0 || !(Nat.beq req.pf.commitOpeningsLen req.numRounds)
  match invalid, evalFriVerifyShape req.cfg req.pf req.numRounds with
  | true, none => true
  | true, some _ => false
  | false, none => true
  | false, some _ => true

/-- Buggy FRI verifier bypassing `ZeroQueries` and `CommitPhaseOpeningsCountMismatch`
    (mirrors `patches/m04_fri_allow_zero_queries_or_short_openings.diff`). -/
def m4BuggyVerifyShape (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat) :
    Option FriVerifyOut :=
  let cond :=
    Nat.ble 1 cfg.logBlowup &&
    Nat.ble 1 cfg.maxLogArity &&
    Nat.ble 1 cfg.committedMatrixCount &&
    Nat.ble cfg.logGlobalMaxHeight cfg.twoAdicity &&
    Nat.beq pf.commitCommitsLen numRounds &&
    Nat.beq pf.commitPowWitnessesLen numRounds &&
    Nat.beq pf.finalPolyLen (2 ^ cfg.logFinalPolyLen) &&
    pf.allQuerySiblingLensOk &&
    pf.canonicalZeroPowOk
  match cond with
  | true =>
      some
        { numQueries := cfg.numQueries
          numRounds := numRounds
          expectedFinalPolyLen := 2 ^ cfg.logFinalPolyLen }
  | false => none

/-- Buggy safety check under `patches/m04_fri_allow_zero_queries_or_short_openings.diff`. -/
def m4BuggySafe (req : M4FriReq) : Bool :=
  let invalid := Nat.beq req.cfg.numQueries 0 || !(Nat.beq req.pf.commitOpeningsLen req.numRounds)
  match invalid, m4BuggyVerifyShape req.cfg req.pf req.numRounds with
  | true, none => true
  | true, some _ => false
  | false, none => true
  | false, some _ => true

/-- Concrete counterexample: `numQueries = 0` and short `commitOpeningsLen = 2` vs `numRounds = 3`. -/
def witnessM4 : M4FriReq :=
  { cfg :=
      { numQueries := 0
        logBlowup := 1
        maxLogArity := 1
        logFinalPolyLen := 0
        committedMatrixCount := 1
        logGlobalMaxHeight := 4
        twoAdicity := 27 }
    pf :=
      { commitOpeningsLen := 2
        commitCommitsLen := 3
        commitPowWitnessesLen := 3
        finalPolyLen := 1
        allQuerySiblingLensOk := true
        canonicalZeroPowOk := true }
    numRounds := 3 }

end BugInjection.Mutants.M4_FriZeroQueriesOrShortOpenings
