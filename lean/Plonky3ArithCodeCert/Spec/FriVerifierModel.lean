import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Types

/-!
# Tier-2 Executable Model: `p3-fri` (`fri/src/config.rs`, `fri/src/verifier.rs`)

Pure-`Init` executable mirror of `compute_log_arity_for_round`, `fold_schedule`,
and `verify_fri` parameter/shape/schedule/degree guards, plus an operational
`ConstellationCore.Protocol.TransSys` tracking monotone FRI folding progress.
-/

namespace Plonky3ArithCodeCert.Spec

open ConstellationCore.Protocol
open ConstellationCore.BugCert

/-- Pure-`Init` mirror of `fri/src/config.rs::compute_log_arity_for_round`. -/
def computeLogArity (logCur : Nat) (nextInput : Option Nat) (logFinal maxLogArity : Nat) : Nat :=
  let maxFoldToTarget := logCur - logFinal
  let maxFold :=
    match nextInput with
    | none => maxFoldToTarget
    | some nextH =>
        let maxFoldToNext := logCur - nextH
        Nat.min maxFoldToNext maxFoldToTarget
  Nat.min maxFold maxLogArity

/-- Fuel-bounded pure-`Init` loop mirroring `fri/src/config.rs::fold_schedule`. -/
def foldScheduleFuel : Nat → Nat → List Nat → Nat → Nat → List Nat
  | 0, _, _, _, _ => []
  | fuel + 1, logHeight, restInputs, logFinal, maxLogArity =>
      match Nat.blt logFinal logHeight && Nat.blt 0 maxLogArity with
      | true =>
          let nextOpt :=
            match restInputs with
            | [] => none
            | h :: _ => some h
          let arity := computeLogArity logHeight nextOpt logFinal maxLogArity
          let nextHeight := logHeight - arity
          let rest' :=
            match restInputs with
            | [] => []
            | h :: hs =>
                match Nat.beq h nextHeight with
                | true => hs
                | false => h :: hs
          arity :: foldScheduleFuel fuel nextHeight rest' logFinal maxLogArity
      | false => []

/-- Exact mirror of `fri/src/config.rs::fold_schedule` on strictly decreasing `inputLogHeights`. -/
def foldSchedule (inputLogHeights : List Nat) (logFinalHeight maxLogArity : Nat) : List Nat :=
  match inputLogHeights with
  | [] => []
  | tallest :: rest =>
      match Nat.ble tallest logFinalHeight with
      | true => []
      | false => foldScheduleFuel (tallest - logFinalHeight) tallest rest logFinalHeight maxLogArity

/-- Sum of a `List Nat`. -/
def p3SumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + p3SumList xs

/-- Exact mirror of `verify_fri` Phase 1 + Phase 2 parameter/shape/schedule/degree guards. -/
def evalFriVerifyShape
    (cfg : FriShapeConfig) (pf : FriProofShape) (numRounds : Nat) :
    Option FriVerifyOut :=
  let cond :=
    Nat.ble 1 cfg.numQueries &&
    Nat.ble 1 cfg.logBlowup &&
    Nat.ble 1 cfg.maxLogArity &&
    Nat.ble 1 cfg.committedMatrixCount &&
    Nat.ble cfg.logGlobalMaxHeight cfg.twoAdicity &&
    Nat.beq pf.commitOpeningsLen numRounds &&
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

/-! ### Operational `ConstellationCore.Protocol.TransSys` for FRI Folding Progress -/

/-- Operational state for FRI folding rounds (`roundsCompleted` monotonically increases). -/
structure FriFoldCore where
  curLogHeight : Nat
  targetLogHeight : Nat
  roundsCompleted : Nat
  underflowed : Bool
  deriving DecidableEq, Repr

/-- Symmetric violation observer: true iff folding dropped below `targetLogHeight` or underflowed. -/
def friFoldViolation (c : FriFoldCore) : Bool :=
  c.underflowed || Nat.blt c.curLogHeight c.targetLogHeight

/-- Initial folding state at `startLogHeight >= targetLogHeight`. -/
def friFoldInit (startLog targetLog : Nat) (c : FriFoldCore) : Prop :=
  targetLog ≤ startLog ∧
  c = { curLogHeight := startLog, targetLogHeight := targetLog, roundsCompleted := 0, underflowed := false }

/-- Clean operational FRI folding step: requires positive arity `1 <= arity <= cur - target`. -/
inductive FriFoldStep : FriFoldCore → FriFoldCore → Prop where
  | foldRound (c : FriFoldCore) (arity : Nat)
      (hpos : 1 ≤ arity)
      (hbound : c.targetLogHeight + arity ≤ c.curLogHeight) :
      FriFoldStep c
        { curLogHeight := c.curLogHeight - arity
          targetLogHeight := c.targetLogHeight
          roundsCompleted := c.roundsCompleted + 1
          underflowed := false }

/-- Clean observable FRI folding system via `ConstellationCore.BugCert.obsSys`. -/
def friObsSys (startLog targetLog : Nat) : TransSys (ObsState FriFoldCore) :=
  obsSys (friFoldInit startLog targetLog) FriFoldStep friFoldViolation

/-- Golden-vector evaluator for FRI shape & schedule checks. -/
def evalFriShapeVector
    (numQueries logBlowup maxLogArity logFinalPolyLen committedMats logDegree twoAdicity : Nat)
    (openingsLen commitsLen powLen finalPolyLen : Nat)
    (siblingsOk zeroPowOk : Bool) : Bool :=
  let logGlobalMax := logDegree + logBlowup
  let logFinalH := logBlowup + logFinalPolyLen
  let sched :=
    match Nat.ble 1 committedMats && Nat.ble 1 maxLogArity with
    | true => foldSchedule [logGlobalMax] logFinalH maxLogArity
    | false => []
  let cfg : FriShapeConfig :=
    { numQueries := numQueries
      logBlowup := logBlowup
      maxLogArity := maxLogArity
      logFinalPolyLen := logFinalPolyLen
      committedMatrixCount := committedMats
      logGlobalMaxHeight := logGlobalMax
      twoAdicity := twoAdicity }
  let pf : FriProofShape :=
    { commitOpeningsLen := openingsLen
      commitCommitsLen := commitsLen
      commitPowWitnessesLen := powLen
      finalPolyLen := finalPolyLen
      allQuerySiblingLensOk := siblingsOk
      canonicalZeroPowOk := zeroPowOk }
  match evalFriVerifyShape cfg pf sched.length with
  | some _ => true
  | none => false

end Plonky3ArithCodeCert.Spec
