import Plonky3ArithCodeCert.Spec.Types
import Plonky3ArithCodeCert.Spec.SecuritySpec
import Plonky3ArithCodeCert.Spec.Monty31Model

/-!
# Pillar 2 Proofs: `p3-monty-31` (`BabyBear` & `KoalaBear`) Exact Montgomery Reduction (`<= {propext}`)

Universal machine-checked algebraic soundness over all `x < 2^32 * P` (`~8.6e18` BabyBear
and `~9.1e18` KoalaBear inputs) with zero `Classical.choice`, zero `Quot.sound`, and
strictly zero `def`/`structure`/`inductive` declarations (Palomar Kernel #6 clean).
-/

namespace Plonky3ArithCodeCert.Proofs.Monty31

open Plonky3ArithCodeCert.Spec

/-- BabyBear Montgomery parameters satisfy `P * MU ≡ 1 (mod 2^32)` and `0 < P < 2^32`. -/
theorem babybear_monty_params_valid :
    (BABYBEAR_P * BABYBEAR_MU) % MONTY_R = 1 ∧ 0 < BABYBEAR_P ∧ BABYBEAR_P < MONTY_R :=
  ⟨rfl, by decide, by decide⟩

/-- KoalaBear Montgomery parameters satisfy `P * MU ≡ 1 (mod 2^32)` and `0 < P < 2^32`. -/
theorem koalabear_monty_params_valid :
    (KOALABEAR_P * KOALABEAR_MU) % MONTY_R = 1 ∧ 0 < KOALABEAR_P ∧ KOALABEAR_P < MONTY_R :=
  ⟨rfl, by decide, by decide⟩

private theorem nat_sub_mod_eq_zero {a b m : Nat} (heq : b % m = a % m) :
    (a - b) % m = 0 := by
  have ha : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have hb : m * (b / m) + b % m = b := Nat.div_add_mod b m
  have hsub : a - b = m * (a / m - b / m) :=
    calc
      a - b = (m * (a / m) + a % m) - (m * (b / m) + b % m) := by rw [ha, hb]
      _ = (m * (a / m) + a % m) - (m * (b / m) + a % m) := by rw [heq]
      _ = m * (a / m) - m * (b / m) := Nat.add_sub_add_right _ _ _
      _ = m * (a / m - b / m) := (Nat.mul_sub_left_distrib m (a / m) (b / m)).symm
  rw [hsub, Nat.mul_mod_right]

private theorem p3_nat_lt_of_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.decLe a b with
  | isTrue hle =>
      have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
      rw [ht] at h
      cases h
  | isFalse hnot =>
      exact Nat.lt_of_not_le hnot

private theorem nat_le_of_blt_false {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  cases Nat.decLt a b with
  | isTrue hlt =>
      have ht : Nat.blt a b = true := Nat.ble_eq_true_of_le hlt
      rw [ht] at h
      cases h
  | isFalse hnot =>
      exact Nat.le_of_not_lt hnot

private theorem p3_nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  rw [heq] at h
  have ht : Nat.beq b b = true := Nat.beq_refl b
  rw [ht] at h
  cases h

private theorem p3_nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.decLt a b with
  | isTrue hlt => exact hlt
  | isFalse hnot =>
      exact False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_right c (Nat.le_of_not_lt hnot)))

private theorem monty_mul_exact_div {k : Nat} (hmod0 : k % MONTY_R = 0) :
    (k / MONTY_R) * MONTY_R = k := by
  have h := Nat.div_add_mod k MONTY_R
  rw [hmod0, Nat.add_zero, Nat.mul_comm] at h
  exact h

private theorem monty_borrow_num {R d x u : Nat} (hu : u = x + d * R) :
    R * R + x - u = (R - d) * R := by
  calc
    R * R + x - u = R * R + x - (d * R + x) := by rw [hu, Nat.add_comm x (d * R)]
    _ = R * R - d * R := Nat.add_sub_add_right (R * R) x (d * R)
    _ = (R - d) * R := (Nat.mul_sub_right_distrib R d R).symm

private theorem monty_borrow_add {R d p : Nat} (hdR : d ≤ R) (hdp : d ≤ p) :
    R - d + p = R + (p - d) := by
  apply Nat.add_right_cancel (m := d)
  calc
    R - d + p + d = R - d + d + p := by rw [Nat.add_assoc, Nat.add_comm p d, ← Nat.add_assoc]
    _ = R + p := by rw [Nat.sub_add_cancel hdR]
    _ = R + (p - d + d) := by rw [Nat.sub_add_cancel hdp]
    _ = R + (p - d) + d := (Nat.add_assoc R (p - d) d).symm

private theorem monty_borrow_sum {p d R x u : Nat} (hdp : d ≤ p) (hu : u = x + d * R) :
    (p - d) * R + u = x + R * p := by
  calc
    (p - d) * R + u = (p - d) * R + (x + d * R) := by rw [hu]
    _ = x + ((p - d) * R + d * R) := by rw [Nat.add_left_comm]
    _ = x + ((p - d + d) * R) := by rw [Nat.add_mul]
    _ = x + p * R := by rw [Nat.sub_add_cancel hdp]
    _ = x + R * p := by rw [Nat.mul_comm p R]

private theorem nat_mod_add_eq_zero_unique {r a w p : Nat}
    (hr : r < p) (ha : a < p) (hw : w < p)
    (hr0 : (r + w) % p = 0) (ha0 : (a + w) % p = 0) : r = a := by
  cases w with
  | zero =>
      rw [Nat.add_zero, Nat.mod_eq_of_lt hr] at hr0
      rw [Nat.add_zero, Nat.mod_eq_of_lt ha] at ha0
      exact Eq.trans hr0 ha0.symm
  | succ w' =>
      have hr_ge : p ≤ r + Nat.succ w' := by
        cases Nat.decLt (r + Nat.succ w') p with
        | isTrue hlt =>
            rw [Nat.mod_eq_of_lt hlt] at hr0
            exact False.elim (Nat.succ_ne_zero (r + w') hr0)
        | isFalse hnot => exact Nat.le_of_not_lt hnot
      have ha_ge : p ≤ a + Nat.succ w' := by
        cases Nat.decLt (a + Nat.succ w') p with
        | isTrue hlt =>
            rw [Nat.mod_eq_of_lt hlt] at ha0
            exact False.elim (Nat.succ_ne_zero (a + w') ha0)
        | isFalse hnot => exact Nat.le_of_not_lt hnot
      have hr_sub_lt : r + Nat.succ w' - p < p :=
        Nat.sub_lt_left_of_lt_add hr_ge (Nat.add_lt_add hr hw)
      have ha_sub_lt : a + Nat.succ w' - p < p :=
        Nat.sub_lt_left_of_lt_add ha_ge (Nat.add_lt_add ha hw)
      rw [Nat.mod_eq_sub_mod hr_ge, Nat.mod_eq_of_lt hr_sub_lt] at hr0
      rw [Nat.mod_eq_sub_mod ha_ge, Nat.mod_eq_of_lt ha_sub_lt] at ha0
      have hr_eq : r + Nat.succ w' = p := Nat.le_antisymm (Nat.le_of_sub_eq_zero hr0) hr_ge
      have ha_eq : a + Nat.succ w' = p := Nat.le_antisymm (Nat.le_of_sub_eq_zero ha0) ha_ge
      exact Nat.add_right_cancel (Eq.trans hr_eq ha_eq.symm)

/-- **Universal `monty_reduce` Soundness Theorem**:
    For ANY prime `P` (`0 < P < 2^32`) and inverse `MU` (`(P * MU) % 2^32 = 1`)
    and ANY `x < 2^32 * P`, `montyReduceCore P MU x` lies strictly in `[0, P)`
    and satisfies `(res * 2^32) % P = x % P`. -/
theorem montyReduceCore_sound
    (prime mu x : Nat)
    (hinv : (prime * mu) % MONTY_R = 1)
    (hp_pos : 0 < prime)
    (hp_lt : prime < MONTY_R)
    (hx : x < MONTY_R * prime) :
    montyReduceCore prime mu x < prime ∧
    (montyReduceCore prime mu x * MONTY_R) % prime = x % prime := by
  have hR_pos : 0 < MONTY_R := by decide
  unfold montyReduceCore
  dsimp only
  have hmod : (((x * mu) % MONTY_R) * prime) % MONTY_R = x % MONTY_R := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.mul_assoc, Nat.mul_comm mu prime]
    rw [Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
  have ht_lt : (x * mu) % MONTY_R < MONTY_R := Nat.mod_lt _ hR_pos
  have hu_lt : ((x * mu) % MONTY_R) * prime < MONTY_R * prime :=
    Nat.mul_lt_mul_of_pos_right ht_lt hp_pos
  cases hble : Nat.ble (((x * mu) % MONTY_R) * prime) x with
  | true =>
      have hle : ((x * mu) % MONTY_R) * prime ≤ x := Nat.le_of_ble_eq_true hble
      have hsub_mod : (x - ((x * mu) % MONTY_R) * prime) % MONTY_R = 0 :=
        nat_sub_mod_eq_zero hmod
      have hmul : ((x - ((x * mu) % MONTY_R) * prime) / MONTY_R) * MONTY_R =
                  x - ((x * mu) % MONTY_R) * prime :=
        monty_mul_exact_div hsub_mod
      have hrecon : ((x - ((x * mu) % MONTY_R) * prime) / MONTY_R) * MONTY_R +
                    ((x * mu) % MONTY_R) * prime = x := by
        rw [hmul, Nat.sub_add_cancel hle]
      have hres_lt : (x - ((x * mu) % MONTY_R) * prime) / MONTY_R < prime := by
        have h1 : ((x - ((x * mu) % MONTY_R) * prime) / MONTY_R) * MONTY_R < prime * MONTY_R := by
          rw [hmul, Nat.mul_comm prime MONTY_R]
          exact Nat.lt_of_le_of_lt (Nat.sub_le x _) hx
        exact p3_nat_lt_of_mul_lt_mul_right h1
      have hcong : (((x - ((x * mu) % MONTY_R) * prime) / MONTY_R) * MONTY_R) % prime =
                   x % prime :=
        Eq.trans
          (Nat.add_mul_mod_self_right
            (((x - ((x * mu) % MONTY_R) * prime) / MONTY_R) * MONTY_R)
            ((x * mu) % MONTY_R) prime).symm
          (congrArg (fun z => z % prime) hrecon)
      exact ⟨hres_lt, hcong⟩
  | false =>
      have hlt : x < ((x * mu) % MONTY_R) * prime := p3_nat_lt_of_ble_false hble
      have hle_ux : x ≤ ((x * mu) % MONTY_R) * prime := Nat.le_of_lt hlt
      have hdiff_mod : (((x * mu) % MONTY_R) * prime - x) % MONTY_R = 0 :=
        nat_sub_mod_eq_zero hmod.symm
      have hdmul : ((((x * mu) % MONTY_R) * prime - x) / MONTY_R) * MONTY_R =
                   ((x * mu) % MONTY_R) * prime - x :=
        monty_mul_exact_div hdiff_mod
      have hu_eq : ((x * mu) % MONTY_R) * prime =
                   x + ((((x * mu) % MONTY_R) * prime - x) / MONTY_R) * MONTY_R := by
        rw [hdmul, Nat.add_sub_of_le hle_ux]
      have hd_pos : 0 < (((x * mu) % MONTY_R) * prime - x) / MONTY_R := by
        have hdiff_pos : 0 < ((x * mu) % MONTY_R) * prime - x := Nat.sub_pos_of_lt hlt
        cases hd : (((x * mu) % MONTY_R) * prime - x) / MONTY_R with
        | zero =>
            rw [hd, Nat.zero_mul] at hdmul
            rw [← hdmul] at hdiff_pos
            exact False.elim (Nat.lt_irrefl 0 hdiff_pos)
        | succ k =>
            exact Nat.zero_lt_succ k
      have hd_lt_p : (((x * mu) % MONTY_R) * prime - x) / MONTY_R < prime := by
        have h1 : ((((x * mu) % MONTY_R) * prime - x) / MONTY_R) * MONTY_R < prime * MONTY_R := by
          rw [hdmul, Nat.mul_comm prime MONTY_R]
          exact Nat.lt_of_le_of_lt (Nat.sub_le _ x) hu_lt
        exact p3_nat_lt_of_mul_lt_mul_right h1
      have hd_le_p : (((x * mu) % MONTY_R) * prime - x) / MONTY_R ≤ prime :=
        Nat.le_of_lt hd_lt_p
      have hd_le_R : (((x * mu) % MONTY_R) * prime - x) / MONTY_R ≤ MONTY_R :=
        Nat.le_of_lt (Nat.lt_trans hd_lt_p hp_lt)
      have hnum_eq :
          MONTY_R * MONTY_R + x - ((x * mu) % MONTY_R) * prime =
          (MONTY_R - (((x * mu) % MONTY_R) * prime - x) / MONTY_R) * MONTY_R :=
        monty_borrow_num hu_eq
      have hdiv_eq :
          (MONTY_R * MONTY_R + x - ((x * mu) % MONTY_R) * prime) / MONTY_R =
          MONTY_R - (((x * mu) % MONTY_R) * prime - x) / MONTY_R := by
        rw [hnum_eq, Nat.mul_div_left _ hR_pos]
      have hadd_eq :
          (MONTY_R - (((x * mu) % MONTY_R) * prime - x) / MONTY_R) + prime =
          MONTY_R + (prime - (((x * mu) % MONTY_R) * prime - x) / MONTY_R) :=
        monty_borrow_add hd_le_R hd_le_p
      have hpd_lt_R : prime - (((x * mu) % MONTY_R) * prime - x) / MONTY_R < MONTY_R :=
        Nat.lt_of_le_of_lt (Nat.sub_le prime _) hp_lt
      have hres_eq :
          (((MONTY_R * MONTY_R + x - ((x * mu) % MONTY_R) * prime) / MONTY_R) + prime) % MONTY_R =
          prime - (((x * mu) % MONTY_R) * prime - x) / MONTY_R := by
        rw [hdiv_eq, hadd_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hpd_lt_R]
      rw [hres_eq]
      have hres_lt : prime - (((x * mu) % MONTY_R) * prime - x) / MONTY_R < prime :=
        Nat.sub_lt hp_pos hd_pos
      have hsum_eq :
          (prime - (((x * mu) % MONTY_R) * prime - x) / MONTY_R) * MONTY_R +
          ((x * mu) % MONTY_R) * prime =
          x + MONTY_R * prime :=
        monty_borrow_sum hd_le_p hu_eq
      have hcong :
          ((prime - (((x * mu) % MONTY_R) * prime - x) / MONTY_R) * MONTY_R) % prime =
          x % prime := by
        have hL : ((prime - (((x * mu) % MONTY_R) * prime - x) / MONTY_R) * MONTY_R) % prime =
                  ((prime - (((x * mu) % MONTY_R) * prime - x) / MONTY_R) * MONTY_R +
                   ((x * mu) % MONTY_R) * prime) % prime :=
          (Nat.add_mul_mod_self_right _ _ _).symm
        rw [hL, hsum_eq, Nat.add_mul_mod_self_right]
      exact ⟨hres_lt, hcong⟩

/-- Specialized BabyBear (`P = 2013265921`, `MU = 2281701377`) universal `monty_reduce` soundness. -/
theorem babybear_monty_reduce_sound (x : Nat) (hx : x < MONTY_R * BABYBEAR_P) :
    montyReduceCore BABYBEAR_P BABYBEAR_MU x < BABYBEAR_P ∧
    (montyReduceCore BABYBEAR_P BABYBEAR_MU x * MONTY_R) % BABYBEAR_P = x % BABYBEAR_P :=
  montyReduceCore_sound BABYBEAR_P BABYBEAR_MU x
    babybear_monty_params_valid.1
    babybear_monty_params_valid.2.1
    babybear_monty_params_valid.2.2
    hx

/-- Specialized KoalaBear (`P = 2130706433`, `MU = 2164260865`) universal `monty_reduce` soundness. -/
theorem koalabear_monty_reduce_sound (x : Nat) (hx : x < MONTY_R * KOALABEAR_P) :
    montyReduceCore KOALABEAR_P KOALABEAR_MU x < KOALABEAR_P ∧
    (montyReduceCore KOALABEAR_P KOALABEAR_MU x * MONTY_R) % KOALABEAR_P = x % KOALABEAR_P :=
  montyReduceCore_sound KOALABEAR_P KOALABEAR_MU x
    koalabear_monty_params_valid.1
    koalabear_monty_params_valid.2.1
    koalabear_monty_params_valid.2.2
    hx

/-- Exact roundtrip `from_monty(to_monty(a)) = a` for every canonical `a < P`. -/
theorem monty_roundtrip_canonical
    (prime mu a : Nat)
    (hinv : (prime * mu) % MONTY_R = 1)
    (hp_pos : 0 < prime)
    (hp_lt : prime < MONTY_R)
    (ha : a < prime) :
    montyFromMonty prime mu (montyToMonty prime a) = a := by
  unfold montyFromMonty montyToMonty
  have hR_pos : 0 < MONTY_R := by decide
  have hm_lt_p : (a * MONTY_R) % prime < prime := Nat.mod_lt _ hp_pos
  have hm_lt_Rp : (a * MONTY_R) % prime < MONTY_R * prime := by
    have h1 : 1 * prime ≤ MONTY_R * prime := Nat.mul_le_mul_right prime hR_pos
    rw [Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le hm_lt_p h1
  have hsound := montyReduceCore_sound prime mu ((a * MONTY_R) % prime) hinv hp_pos hp_lt hm_lt_Rp
  have hres_lt : montyReduceCore prime mu ((a * MONTY_R) % prime) < prime := hsound.1
  have hcong : (montyReduceCore prime mu ((a * MONTY_R) % prime) * MONTY_R) % prime =
               (a * MONTY_R) % prime := by
    rw [hsound.2, Nat.mod_mod]
  have hk_eq : MONTY_R * ((prime * mu) / MONTY_R) + 1 = prime * mu := by
    have h := Nat.div_add_mod (prime * mu) MONTY_R
    rw [hinv] at h
    exact h
  have hmul_k :
      (montyReduceCore prime mu ((a * MONTY_R) % prime) * (MONTY_R * ((prime * mu) / MONTY_R))) % prime =
      (a * (MONTY_R * ((prime * mu) / MONTY_R))) % prime := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_mod (montyReduceCore prime mu ((a * MONTY_R) % prime) * MONTY_R),
        hcong, ← Nat.mul_mod]
  have hr_zero :
      (montyReduceCore prime mu ((a * MONTY_R) % prime) +
       montyReduceCore prime mu ((a * MONTY_R) % prime) * (MONTY_R * ((prime * mu) / MONTY_R))) % prime = 0 := by
    have h1 :
        montyReduceCore prime mu ((a * MONTY_R) % prime) +
        montyReduceCore prime mu ((a * MONTY_R) % prime) * (MONTY_R * ((prime * mu) / MONTY_R)) =
        montyReduceCore prime mu ((a * MONTY_R) % prime) * (MONTY_R * ((prime * mu) / MONTY_R) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [h1, hk_eq, ← Nat.mul_assoc, Nat.mul_comm _ prime, Nat.mul_assoc, Nat.mul_mod_right]
  have ha_zero :
      (a + a * (MONTY_R * ((prime * mu) / MONTY_R))) % prime = 0 := by
    have h1 :
        a + a * (MONTY_R * ((prime * mu) / MONTY_R)) =
        a * (MONTY_R * ((prime * mu) / MONTY_R) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [h1, hk_eq, ← Nat.mul_assoc, Nat.mul_comm a prime, Nat.mul_assoc, Nat.mul_mod_right]
  have hr_mod :
      (montyReduceCore prime mu ((a * MONTY_R) % prime) +
       (montyReduceCore prime mu ((a * MONTY_R) % prime) * (MONTY_R * ((prime * mu) / MONTY_R))) % prime) % prime = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hr_zero
  have ha_mod :
      (a + (montyReduceCore prime mu ((a * MONTY_R) % prime) * (MONTY_R * ((prime * mu) / MONTY_R))) % prime) % prime = 0 := by
    rw [hmul_k, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact ha_zero
  exact nat_mod_add_eq_zero_unique hres_lt ha (Nat.mod_lt _ hp_pos) hr_mod ha_mod

/-- Tier-1 `Monty31ReductionSpec` soundness, liveness, and rejection theorem
    for `evalMontyReduce`. -/
theorem evalMontyReduce_safe (prime mu x : Nat) :
    Monty31ReductionSpec prime mu x (evalMontyReduce prime mu x) := by
  unfold Monty31ReductionSpec evalMontyReduce
  dsimp only
  cases hinvB : Nat.beq ((prime * mu) % MONTY_R) 1 with
  | false =>
      have hne : (prime * mu) % MONTY_R ≠ 1 := p3_nat_ne_of_beq_false hinvB
      exact ⟨(fun o ho => by cases ho), (fun h => False.elim (hne h.1)), (fun _ => rfl)⟩
  | true =>
      have hinv : (prime * mu) % MONTY_R = 1 := Nat.eq_of_beq_eq_true hinvB
      cases hp0B : Nat.blt 0 prime with
      | false =>
          have hp0 : prime = 0 := Nat.eq_zero_of_le_zero (nat_le_of_blt_false hp0B)
          exact ⟨(fun o ho => by cases ho),
                 (fun h => False.elim (Nat.lt_irrefl 0 (by rw [hp0] at h; exact h.2.1))),
                 (fun _ => rfl)⟩
      | true =>
          have hp_pos : 0 < prime := Nat.le_of_ble_eq_true hp0B
          cases hpRB : Nat.blt prime MONTY_R with
          | false =>
              have hpge : MONTY_R ≤ prime := nat_le_of_blt_false hpRB
              exact ⟨(fun o ho => by cases ho),
                     (fun h => False.elim (Nat.not_le_of_gt h.2.2.1 hpge)),
                     (fun _ => rfl)⟩
          | true =>
              have hp_lt : prime < MONTY_R := Nat.le_of_ble_eq_true hpRB
              cases hxB : Nat.blt x (MONTY_R * prime) with
              | false =>
                  have hxge : MONTY_R * prime ≤ x := nat_le_of_blt_false hxB
                  exact ⟨(fun o ho => by cases ho),
                         (fun h => False.elim (Nat.not_le_of_gt h.2.2.2 hxge)),
                         (fun _ => rfl)⟩
              | true =>
                  have hx_lt : x < MONTY_R * prime := Nat.le_of_ble_eq_true hxB
                  have hsound := montyReduceCore_sound prime mu x hinv hp_pos hp_lt hx_lt
                  refine ⟨?_, ?_, ?_⟩
                  · intro o ho
                    cases ho
                    exact ⟨rfl, hsound.1, hsound.2⟩
                  · intro _
                    exact ⟨{ prime := prime, reduced := montyReduceCore prime mu x }, rfl⟩
                  · intro hbad
                    cases hbad with
                    | inl h1 => exact False.elim (Nat.not_le_of_gt hx_lt h1)
                    | inr h2 =>
                        cases h2 with
                        | inl h3 =>
                            rw [h3] at hp_pos
                            exact False.elim (Nat.lt_irrefl 0 hp_pos)
                        | inr h4 =>
                            cases h4 with
                            | inl h5 => exact False.elim (Nat.not_le_of_gt hp_lt h5)
                            | inr h6 => exact False.elim (h6 hinv)

end Plonky3ArithCodeCert.Proofs.Monty31
