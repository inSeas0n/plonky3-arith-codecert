import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Types

/-!
# Tier-2 Executable Model: `p3-challenger` (`challenger/src/duplex_challenger.rs`)

Pure-`Init` executable mirror of `DuplexChallenger` (`duplexing`, `observe`, `sample`),
capacity length-tag binding (`sponge_state[RATE] += num_absorbed`), output-buffer
invalidation on `observe()`, and an operational `ConstellationCore.Protocol.TransSys`
with symmetric `ConstellationCore.BugCert.obsSys` violation observer.
-/

namespace Plonky3ArithCodeCert.Spec

open ConstellationCore.Protocol
open ConstellationCore.BugCert

/-- Pure-`Init` helper: construct a list of `n` zeros. -/
def p3ZeroList : Nat → List Nat
  | 0 => []
  | k + 1 => 0 :: p3ZeroList k

/-- Pure-`Init` helper: update list index `idx` to `val` (total, no-op if OOB). -/
def p3ListSet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, k + 1, val => x :: p3ListSet xs k val

/-- Pure-`Init` helper: read list element at `idx` (default `0`). -/
def p3ListGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => p3ListGet xs k

/-- Pure-`Init` helper: take first `n` elements of a list. -/
def p3ListTake : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: p3ListTake k xs

/-- Pure-`Init` helper: drop last element of a list. -/
def p3ListDropLast : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: rest => x :: p3ListDropLast (y :: rest)

/-- Pure-`Init` helper: last element of a list (default `0`). -/
def p3ListLast : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: y :: rest => p3ListLast (y :: rest)

/-- Overwrite `sponge[i..i+inputs.length)` with `inputs` (reduced mod `prime`). -/
def p3OverwriteFrom (sponge : List Nat) (idx prime : Nat) : List Nat → List Nat
  | [] => sponge
  | v :: vs => p3OverwriteFrom (p3ListSet sponge idx (v % prime)) (idx + 1) prime vs

/-- Zero-fill `sponge[start..start+count)`. -/
def p3ZeroRange (sponge : List Nat) (start : Nat) : Nat → List Nat
  | 0 => sponge
  | k + 1 => p3ZeroRange (p3ListSet sponge start 0) (start + 1) k

/-- Initial zero-filled `DuplexState` for `(rate, width, prime)`. -/
def duplexInit (rate width prime : Nat) : DuplexState :=
  { rate := rate
    width := width
    prime := prime
    sponge := p3ZeroList width
    inputBuf := []
    outputBuf := [] }

/-- Pre-permutation sponge absorption step mirroring `duplex_challenger.rs:88-107`:
    1. Overwrite `sponge[0..numAbsorbed)` with `inputBuf`.
    2. If `numAbsorbed > 0`:
       - Zero-fill `sponge[numAbsorbed..rate)`.
       - Bind length tag `sponge[rate] = (sponge[rate] + numAbsorbed) % prime`. -/
def duplexAbsorbPrePerm (st : DuplexState) : List Nat :=
  let numAbs := st.inputBuf.length
  let s1 := p3OverwriteFrom st.sponge 0 st.prime st.inputBuf
  match numAbs with
  | 0 => s1
  | _ + 1 =>
      let s2 := p3ZeroRange s1 numAbs (st.rate - numAbs)
      let curCap := p3ListGet s2 st.rate
      p3ListSet s2 st.rate ((curCap + numAbs) % st.prime)

/-- Full `duplexing()` step using the bijective reverse permutation (`TestPermutation`,
    matching `challenger/src/duplex_challenger.rs` tests). -/
def duplexDuplexing (st : DuplexState) : DuplexState :=
  let pre := duplexAbsorbPrePerm st
  let permuted := pre.reverse
  { st with
    sponge := permuted
    inputBuf := []
    outputBuf := p3ListTake st.rate permuted }

/-- Exact mirror of `CanObserve<F>::observe`:
    1. Strictly clears `outputBuf := []` (invalidating any buffered challenges).
    2. Appends `val % prime` to `inputBuf`.
    3. Auto-duplexes iff `inputBuf.length == rate`. -/
def duplexObserve (st : DuplexState) (val : Nat) : DuplexState :=
  let stCleared : DuplexState :=
    { st with
      outputBuf := []
      inputBuf := st.inputBuf ++ [val % st.prime] }
  match Nat.beq stCleared.inputBuf.length stCleared.rate with
  | true => duplexDuplexing stCleared
  | false => stCleared

/-- Observe a sequence of field elements left-to-right. -/
def duplexObserveList (st : DuplexState) : List Nat → DuplexState
  | [] => st
  | v :: vs => duplexObserveList (duplexObserve st v) vs

/-- Pure-`Init` helper: structural equality on `List Nat` (`0` `Classical.choice`). -/
def p3ListNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && p3ListNatEq xs ys
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Exact mirror of `CanSample::sample`: duplexes if `inputBuf` non-empty or `outputBuf` empty,
    then pops from the back of `outputBuf`. -/
def duplexSample (st : DuplexState) : Nat × DuplexState :=
  let needDuplex :=
    match st.inputBuf with
    | [] =>
        match st.outputBuf with
        | [] => true
        | _ :: _ => false
    | _ :: _ => true
  let stReady :=
    match needDuplex with
    | true => duplexDuplexing st
    | false => st
  let sampleVal := p3ListLast stReady.outputBuf
  let stNext := { stReady with outputBuf := p3ListDropLast stReady.outputBuf }
  (sampleVal, stNext)

/-- Sample `k` consecutive challenges from a `DuplexState`. -/
def duplexSampleVec : Nat → DuplexState → List Nat
  | 0, _ => []
  | k + 1, st =>
      let (v, st') := duplexSample st
      v :: duplexSampleVec k st'

/-- Guarded Tier-2 evaluator for `DuplexFiatShamirBindingSpec`:
    enforces `1 <= numAbsorbed <= rate < width`, `rate < prime`, and `outputBufLenAfterObserve = 0`,
    and computes `capLenTag := (prevCap + numAbsorbed) % prime` directly from state. -/
def evalDuplexTransition
    (rate width numAbsorbed outputBufLenAfterObserve prevCap prime : Nat) :
    Option DuplexTransitionOut :=
  let cond :=
    Nat.ble 1 numAbsorbed &&
    Nat.ble numAbsorbed rate &&
    Nat.blt rate width &&
    Nat.blt rate prime &&
    Nat.beq outputBufLenAfterObserve 0
  match cond with
  | true =>
      some
        { rate := rate
          width := width
          numAbsorbed := numAbsorbed
          outputBufLenAfterObserve := 0
          capLenTag := (prevCap + numAbsorbed) % prime }
  | false => none

/-! ### Operational `ConstellationCore.Protocol.TransSys` for `DuplexChallenger` -/

/-- Operational state for the Frozen-Heart duplex state machine. -/
structure DuplexObsCore where
  absorbedBlocks : Nat
  inputPending : Nat
  outputStale : Bool
  deriving DecidableEq, Repr

/-- Symmetric violation observer: true iff stale output survived an `observe` step. -/
def duplexObsViolation (c : DuplexObsCore) : Bool :=
  c.outputStale

/-- Clean initial state (`0` blocks absorbed, no stale output). -/
def duplexObsInit (c : DuplexObsCore) : Prop :=
  c = { absorbedBlocks := 0, inputPending := 0, outputStale := false }

/-- Clean operational step:
    - `observe`: clears `outputStale := false`, increments `inputPending` (or flushes at rate).
    - `sample`: flushes pending input if any, keeps `outputStale := false`. -/
inductive DuplexObsStep : DuplexObsCore → DuplexObsCore → Prop where
  | observeBuf (c : DuplexObsCore) (h : c.inputPending + 1 < DUPLEX_RATE) :
      DuplexObsStep c { absorbedBlocks := c.absorbedBlocks, inputPending := c.inputPending + 1, outputStale := false }
  | observeFlush (c : DuplexObsCore) (h : c.inputPending + 1 = DUPLEX_RATE) :
      DuplexObsStep c { absorbedBlocks := c.absorbedBlocks + 1, inputPending := 0, outputStale := false }
  | sampleFlush (c : DuplexObsCore) :
      DuplexObsStep c { absorbedBlocks := c.absorbedBlocks + 1, inputPending := 0, outputStale := false }

/-- Clean observable transition system via `ConstellationCore.BugCert.obsSys`. -/
def duplexObsSys : TransSys (ObsState DuplexObsCore) :=
  obsSys duplexObsInit DuplexObsStep duplexObsViolation

/-- Golden-vector evaluator: observe `inputs`, verify `outputBuf` cleared on non-full observe,
    verify first `sample` equals `expectedFirstSample`, and check `[a]` vs `[a, 0]` separation
    when `checkZeroPadSep = true`. -/
def evalDuplexVector
    (inputs : List Nat) (prime expectedFirstSample : Nat)
    (checkObserveClears checkZeroPadSep : Bool) : Bool :=
  let st0 := duplexInit DUPLEX_RATE DUPLEX_WIDTH prime
  let stObs := duplexObserveList st0 inputs
  let clearOk :=
    match checkObserveClears with
    | true =>
        let (_, stSampled) := duplexSample stObs
        let stReObs := duplexObserve stSampled 1
        Nat.beq stReObs.outputBuf.length 0
    | false => true
  let (s1, _) := duplexSample stObs
  let sampleOk := Nat.beq s1 expectedFirstSample
  let padSepOk :=
    match checkZeroPadSep with
    | true =>
        let stPad := duplexObserveList st0 (inputs ++ [0])
        let sA := duplexSampleVec DUPLEX_RATE stObs
        let sB := duplexSampleVec DUPLEX_RATE stPad
        !(p3ListNatEq sA sB)
    | false => true
  clearOk && sampleOk && padSepOk

end Plonky3ArithCodeCert.Spec
