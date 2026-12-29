import Vendor.ConstellationCoreSingle
import Plonky3ArithCodeCert.Spec.Types
import Plonky3ArithCodeCert.Spec.SecuritySpec
import Plonky3ArithCodeCert.Spec.DuplexChallengerModel

/-!
# Pillar 3 Proofs: `p3-challenger` `DuplexChallenger` Frozen-Heart Defense (`<= {propext}`)

Proves output-buffer invalidation on non-auto-duplexing `observe()`, capacity length-tag
separation of `[a]` vs `[a, 0]`, Tier-1 `DuplexFiatShamirBindingSpec`, and operational
`ConstellationCore.Protocol.TransSys` reachability safety (`duplexObsSys`).
Strictly theorems-only (`0` `def`/`structure`/`inductive`, Palomar Kernel #6 clean).
-/

namespace Plonky3ArithCodeCert.Proofs.DuplexChallenger

open ConstellationCore.Protocol
open ConstellationCore.BugCert
open Plonky3ArithCodeCert.Spec

private theorem p3ListGet_set_same : ∀ (xs : List Nat) (idx val : Nat),
    idx < xs.length → p3ListGet (p3ListSet xs idx val) idx = val
  | [], idx, _, h => False.elim (Nat.not_lt_zero idx h)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, val, h =>
      p3ListGet_set_same xs k val (Nat.lt_of_succ_lt_succ h)

private theorem p3ListSet_length : ∀ (xs : List Nat) (idx val : Nat),
    (p3ListSet xs idx val).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, val => congrArg Nat.succ (p3ListSet_length xs k val)

private theorem p3OverwriteFrom_length : ∀ (vs sponge : List Nat) (idx prime : Nat),
    (p3OverwriteFrom sponge idx prime vs).length = sponge.length
  | [], _, _, _ => rfl
  | v :: vs, sponge, idx, prime => by
      unfold p3OverwriteFrom
      rw [p3OverwriteFrom_length vs, p3ListSet_length]

private theorem p3ZeroRange_length : ∀ (k : Nat) (sponge : List Nat) (start : Nat),
    (p3ZeroRange sponge start k).length = sponge.length
  | 0, _, _ => rfl
  | k + 1, sponge, start => by
      unfold p3ZeroRange
      rw [p3ZeroRange_length k, p3ListSet_length]

private theorem p3ZeroList_length : ∀ n : Nat, (p3ZeroList n).length = n
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (p3ZeroList_length k)

private theorem p3ListGet_set_ne : ∀ (xs : List Nat) (i j val : Nat),
    i ≠ j → p3ListGet (p3ListSet xs i val) j = p3ListGet xs j
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => False.elim (hne rfl)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, i + 1, j + 1, val, hne =>
      p3ListGet_set_ne xs i j val (fun h => hne (congrArg Nat.succ h))

private theorem p3OverwriteFrom_get_ge : ∀ (vs sponge : List Nat) (idx prime target : Nat),
    idx + vs.length ≤ target →
    p3ListGet (p3OverwriteFrom sponge idx prime vs) target = p3ListGet sponge target
  | [], _, _, _, _, _ => rfl
  | v :: vs, sponge, idx, prime, target, hle => by
      unfold p3OverwriteFrom
      have hle' : idx + 1 + vs.length ≤ target := by
        rw [Nat.add_assoc, Nat.add_comm 1 vs.length, ← Nat.add_assoc]
        exact hle
      have hne : idx ≠ target := by
        intro heq
        rw [heq] at hle
        have hgt : target < target + (vs.length + 1) :=
          Nat.lt_add_of_pos_right (Nat.zero_lt_succ vs.length)
        exact Nat.not_le_of_gt hgt hle
      rw [p3OverwriteFrom_get_ge vs _ (idx + 1) prime target hle', p3ListGet_set_ne _ _ _ _ hne]

private theorem p3ZeroRange_get_ge : ∀ (k : Nat) (sponge : List Nat) (start target : Nat),
    start + k ≤ target →
    p3ListGet (p3ZeroRange sponge start k) target = p3ListGet sponge target
  | 0, _, _, _, _ => rfl
  | k + 1, sponge, start, target, hle => by
      unfold p3ZeroRange
      have hle' : start + 1 + k ≤ target := by
        rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
        exact hle
      have hne : start ≠ target := by
        intro heq
        rw [heq] at hle
        have hgt : target < target + (k + 1) := Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)
        exact Nat.not_le_of_gt hgt hle
      rw [p3ZeroRange_get_ge k _ (start + 1) target hle', p3ListGet_set_ne _ _ _ _ hne]

private theorem p3ListGet_zeroList : ∀ (n idx : Nat), p3ListGet (p3ZeroList n) idx = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, j + 1 => p3ListGet_zeroList k j

/-- **Frozen-Heart Guard 1 (Stale Challenge Invalidation)**:
    Whenever `observe(v)` buffers into a non-full `input_buffer` (`len + 1 ≠ rate`),
    `outputBuf` is strictly empty (`[]`), eliminating stale-challenge replay. -/
theorem duplexObserve_clears_outputBuf
    (st : DuplexState) (v : Nat)
    (hnotfull : st.inputBuf.length + 1 ≠ st.rate) :
    (duplexObserve st v).outputBuf = [] := by
  unfold duplexObserve
  dsimp only
  have hlen : (st.inputBuf ++ [v % st.prime]).length = st.inputBuf.length + 1 := by
    rw [List.length_append]
    rfl
  have hbeq : Nat.beq (st.inputBuf ++ [v % st.prime]).length st.rate = false := by
    cases hb : Nat.beq (st.inputBuf ++ [v % st.prime]).length st.rate with
    | false => rfl
    | true =>
        have heq : (st.inputBuf ++ [v % st.prime]).length = st.rate := Nat.eq_of_beq_eq_true hb
        rw [hlen] at heq
        exact False.elim (hnotfull heq)
  rw [hbeq]

/-- **Frozen-Heart Guard 2 (Prefix-Free Capacity Length-Tag Binding)**:
    For any `rate >= 2`, `width > rate`, `prime > 2`, and ANY field element `a : Nat`,
    absorbing `[a]` vs `[a, 0]` produces strictly distinct pre-permutation sponge states
    (index `rate` holds `1` vs `2` mod `prime`), defeating zero-padding collisions! -/
theorem duplexAbsorb_separates_zero_extension
    (a rate width prime : Nat)
    (hrate : 2 ≤ rate) (hwidth : rate < width) (hprime : 2 < prime) :
    duplexAbsorbPrePerm { duplexInit rate width prime with inputBuf := [a % prime] } ≠
    duplexAbsorbPrePerm { duplexInit rate width prime with inputBuf := [a % prime, 0] } := by
  intro heq
  have hget := congrArg (fun xs => p3ListGet xs rate) heq
  have h1 :
      p3ListGet (duplexAbsorbPrePerm { duplexInit rate width prime with inputBuf := [a % prime] }) rate =
      1 := by
    change p3ListGet
      (p3ListSet
        (p3ZeroRange (p3OverwriteFrom (p3ZeroList width) 0 prime [a % prime]) 1 (rate - 1))
        rate
        ((p3ListGet (p3ZeroRange (p3OverwriteFrom (p3ZeroList width) 0 prime [a % prime]) 1 (rate - 1)) rate + 1) % prime))
      rate = 1
    have hlen1 : (p3ZeroRange (p3OverwriteFrom (p3ZeroList width) 0 prime [a % prime]) 1 (rate - 1)).length = width := by
      rw [p3ZeroRange_length, p3OverwriteFrom_length, p3ZeroList_length]
    have hlt1 : rate < (p3ZeroRange (p3OverwriteFrom (p3ZeroList width) 0 prime [a % prime]) 1 (rate - 1)).length := by
      rw [hlen1]; exact hwidth
    rw [p3ListGet_set_same _ rate _ hlt1]
    have hle1_z : 1 + (rate - 1) ≤ rate := by
      rw [Nat.add_sub_of_le (Nat.le_trans (by decide : 1 ≤ 2) hrate)]
      exact Nat.le_refl rate
    have hle1_o : 0 + ([a % prime] : List Nat).length ≤ rate := by
      rw [Nat.zero_add]; exact Nat.le_trans (by decide : 1 ≤ 2) hrate
    rw [p3ZeroRange_get_ge _ _ 1 rate hle1_z, p3OverwriteFrom_get_ge _ _ 0 prime rate hle1_o,
        p3ListGet_zeroList, Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (by decide : 1 < 2) hprime)
  have h2 :
      p3ListGet (duplexAbsorbPrePerm { duplexInit rate width prime with inputBuf := [a % prime, 0] }) rate =
      2 := by
    change p3ListGet
      (p3ListSet
        (p3ZeroRange (p3OverwriteFrom (p3ZeroList width) 0 prime [a % prime, 0]) 2 (rate - 2))
        rate
        ((p3ListGet (p3ZeroRange (p3OverwriteFrom (p3ZeroList width) 0 prime [a % prime, 0]) 2 (rate - 2)) rate + 2) % prime))
      rate = 2
    have hlen2 : (p3ZeroRange (p3OverwriteFrom (p3ZeroList width) 0 prime [a % prime, 0]) 2 (rate - 2)).length = width := by
      rw [p3ZeroRange_length, p3OverwriteFrom_length, p3ZeroList_length]
    have hlt2 : rate < (p3ZeroRange (p3OverwriteFrom (p3ZeroList width) 0 prime [a % prime, 0]) 2 (rate - 2)).length := by
      rw [hlen2]; exact hwidth
    rw [p3ListGet_set_same _ rate _ hlt2]
    have hle2_z : 2 + (rate - 2) ≤ rate := by
      rw [Nat.add_sub_of_le hrate]
      exact Nat.le_refl rate
    have hle2_o : 0 + ([a % prime, 0] : List Nat).length ≤ rate := by
      rw [Nat.zero_add]; exact hrate
    rw [p3ZeroRange_get_ge _ _ 2 rate hle2_z, p3OverwriteFrom_get_ge _ _ 0 prime rate hle2_o,
        p3ListGet_zeroList, Nat.zero_add]
    exact Nat.mod_eq_of_lt hprime
  rw [h1, h2] at hget
  cases hget

/-- BabyBear (`P = 2013265921`) concrete corollary: `[a]` and `[a, 0]` always diverge. -/
theorem duplexAbsorb_babybear_separates_zero_extension (a : Nat) :
    duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [a % BABYBEAR_P] } ≠
    duplexAbsorbPrePerm { duplexInit DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P with inputBuf := [a % BABYBEAR_P, 0] } :=
  duplexAbsorb_separates_zero_extension a DUPLEX_RATE DUPLEX_WIDTH BABYBEAR_P
    (by decide) (by decide) (by decide)

private theorem nat_lt_of_ble_f {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.decLe a b with
  | isTrue hle =>
      have ht := Nat.ble_eq_true_of_le hle
      rw [ht] at h; cases h
  | isFalse hnot => exact Nat.lt_of_not_le hnot

private theorem nat_le_of_blt_f {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  cases Nat.decLt a b with
  | isTrue hlt =>
      have ht : Nat.blt a b = true := Nat.ble_eq_true_of_le hlt
      rw [ht] at h; cases h
  | isFalse hnot => exact Nat.le_of_not_lt hnot

private theorem nat_pos_of_beq_zero_f {n : Nat} (h : Nat.beq n 0 = false) : 0 < n := by
  cases n with
  | zero => cases h
  | succ k => exact Nat.zero_lt_succ k

/-- Tier-1 `DuplexFiatShamirBindingSpec` soundness, liveness, and rejection theorem. -/
theorem evalDuplexTransition_safe
    (rate width numAbsorbed outputBufLenAfterObserve capLenTag : Nat) :
    DuplexFiatShamirBindingSpec rate width numAbsorbed outputBufLenAfterObserve capLenTag
      (evalDuplexTransition rate width numAbsorbed outputBufLenAfterObserve capLenTag) := by
  unfold DuplexFiatShamirBindingSpec evalDuplexTransition
  dsimp only
  cases h1 : Nat.ble 1 numAbsorbed with
  | false =>
      have hz : numAbsorbed = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (nat_lt_of_ble_f h1))
      exact ⟨(fun o ho => by cases ho),
             (fun h => False.elim (Nat.not_le_of_gt (by rw [hz]; decide : numAbsorbed < 1) h.1)),
             (fun _ => rfl)⟩
  | true =>
      have h1le : 1 ≤ numAbsorbed := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.ble numAbsorbed rate with
      | false =>
          have hgt : rate < numAbsorbed := nat_lt_of_ble_f h2
          exact ⟨(fun o ho => by cases ho),
                 (fun h => False.elim (Nat.not_le_of_gt hgt h.2.1)),
                 (fun _ => rfl)⟩
      | true =>
          have h2le : numAbsorbed ≤ rate := Nat.le_of_ble_eq_true h2
          cases h3 : Nat.blt rate width with
          | false =>
              have hge : width ≤ rate := nat_le_of_blt_f h3
              exact ⟨(fun o ho => by cases ho),
                     (fun h => False.elim (Nat.not_le_of_gt h.2.2.1 hge)),
                     (fun _ => rfl)⟩
          | true =>
              have h3lt : rate < width := Nat.le_of_ble_eq_true h3
              cases h4 : Nat.beq outputBufLenAfterObserve 0 with
              | false =>
                  have hpos : 0 < outputBufLenAfterObserve := nat_pos_of_beq_zero_f h4
                  exact ⟨(fun o ho => by cases ho),
                         (fun h => False.elim (Nat.lt_irrefl 0 (by rw [h.2.2.2] at hpos; exact hpos))),
                         (fun _ => rfl)⟩
              | true =>
                  have h0 : outputBufLenAfterObserve = 0 := Nat.eq_of_beq_eq_true h4
                  refine ⟨?_, ?_, ?_⟩
                  · intro o ho
                    cases ho
                    exact ⟨rfl, h1le, h2le, h3lt, rfl⟩
                  · intro _
                    exact ⟨{ rate := rate, width := width, numAbsorbed := numAbsorbed,
                             outputBufLenAfterObserve := 0, capLenTag := capLenTag }, rfl⟩
                  · intro hbad
                    cases hbad with
                    | inl ha =>
                        rw [ha] at h1le
                        exact False.elim (Nat.not_le_of_gt (by decide : 0 < 1) h1le)
                    | inr hb =>
                        cases hb with
                        | inl hc => exact False.elim (Nat.not_le_of_gt hc h2le)
                        | inr hd =>
                            cases hd with
                            | inl he => exact False.elim (Nat.not_le_of_gt h3lt he)
                            | inr hf =>
                                rw [h0] at hf
                                exact False.elim (Nat.lt_irrefl 0 hf)

/-- Operational `ConstellationCore.Protocol` reachability safety for `duplexObsSys`:
    every reachable state satisfies `noViolation st` (zero stale output survives `observe`). -/
theorem duplexObsSys_all_reachable_safe :
    ∀ st, Reachable duplexObsSys st → noViolation st :=
  obsSys_clean_safe
    (initCore := duplexObsInit)
    (rawStep := DuplexObsStep)
    (viol := duplexObsViolation)
    (by
      intro c hc
      rw [hc]
      rfl)
    (by
      intro c c' hstep
      cases hstep with
      | observeBuf _ => rfl
      | observeFlush _ => rfl
      | sampleFlush => rfl)

/-- Operational `ConstellationCore.Protocol.EpochMono`: `absorbedBlocks` is monotonically
    non-decreasing across every step of `duplexObsSys`. -/
theorem duplexObsSys_blocks_mono :
    EpochMono duplexObsSys (fun st => st.core.absorbedBlocks) := by
  intro s s' hstep
  cases s with
  | mk c v =>
    cases s' with
    | mk c' v' =>
      have hraw : DuplexObsStep c c' := hstep.1
      cases hraw with
      | observeBuf _ => exact Nat.le_refl _
      | observeFlush _ => exact Nat.le_succ _
      | sampleFlush => exact Nat.le_succ _

end Plonky3ArithCodeCert.Proofs.DuplexChallenger
