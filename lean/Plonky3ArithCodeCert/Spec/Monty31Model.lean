import Plonky3ArithCodeCert.Spec.Types

/-!
# Tier-2 Executable Model: `p3-monty-31` (`monty-31/src/utils.rs`, `baby-bear`, `koala-bear`)

Pure-`Init` executable mirror of `monty_reduce`, `to_monty`, `from_monty`, `add`,
and `sub` for both `BabyBear` (`P = 2013265921`, `MU = 2281701377`) and
`KoalaBear` (`P = 2130706433`, `MU = 2164260865`).
-/

namespace Plonky3ArithCodeCert.Spec

/-- Prime modulus `P` for a `MontyFieldKind`. -/
def montyPrime : MontyFieldKind → Nat
  | .babyBear => BABYBEAR_P
  | .koalaBear => KOALABEAR_P

/-- Montgomery constant `MU = P^{-1} mod 2^32` for a `MontyFieldKind`. -/
def montyMu : MontyFieldKind → Nat
  | .babyBear => BABYBEAR_MU
  | .koalaBear => KOALABEAR_MU

/-- Exact executable mirror of `monty-31/src/utils.rs::monty_reduce<MP>(x: u64) -> u32`:
    - `t = (x * MU) mod 2^32`
    - `u = t * P`
    - `(x_sub_u, over) = x.overflowing_sub(u)`
    - `x_sub_u_hi = (x_sub_u >> 32) as u32`
    - `corr = if over { P } else { 0 }`
    - `x_sub_u_hi.wrapping_add(corr)` -/
def montyReduceCore (prime mu x : Nat) : Nat :=
  let t := (x * mu) % MONTY_R
  let u := t * prime
  match Nat.ble u x with
  | true => (x - u) / MONTY_R
  | false => (((MONTY_R * MONTY_R + x - u) / MONTY_R) + prime) % MONTY_R

/-- Guarded `monty_reduce` evaluator enforcing valid Montgomery parameters and domain `x < 2^32 * P`. -/
def evalMontyReduce (prime mu x : Nat) : Option MontyReduceOut :=
  let cond :=
    Nat.beq ((prime * mu) % MONTY_R) 1 &&
    Nat.blt 0 prime &&
    Nat.blt prime MONTY_R &&
    Nat.blt x (MONTY_R * prime)
  match cond with
  | true => some { prime := prime, reduced := montyReduceCore prime mu x }
  | false => none

/-- Executable mirror of `monty-31/src/utils.rs::to_monty`. -/
def montyToMonty (prime x : Nat) : Nat :=
  (x * MONTY_R) % prime

/-- Executable mirror of `monty-31/src/utils.rs::from_monty`. -/
def montyFromMonty (prime mu m : Nat) : Nat :=
  montyReduceCore prime mu m

/-- Executable mirror of `MontyField31` multiplication `monty_reduce(a_m * b_m)`. -/
def montyMulMonty (prime mu aMonty bMonty : Nat) : Nat :=
  montyReduceCore prime mu (aMonty * bMonty)

/-- Executable mirror of `monty-31/src/utils.rs::add` on values in `[0, P)`. -/
def montyAdd (prime a b : Nat) : Nat :=
  let s := a + b
  match Nat.ble prime s with
  | true => s - prime
  | false => s

/-- Executable mirror of `monty-31/src/utils.rs::sub` on values in `[0, P)`. -/
def montySub (prime a b : Nat) : Nat :=
  match Nat.ble b a with
  | true => a - b
  | false => a + prime - b

/-- Golden-vector evaluator for `MontyField31::Deserialize` (`raw < P`, canonical Montgomery form)
    paired with `from_monty` / `monty_reduce` check. -/
def evalMontyDeserVector (kind : MontyFieldKind) (rawMonty : Nat) : Bool :=
  let p := montyPrime kind
  let mu := montyMu kind
  match Nat.blt rawMonty p with
  | true =>
      let canon := montyFromMonty p mu rawMonty
      Nat.blt canon p && Nat.beq ((canon * MONTY_R) % p) (rawMonty % p)
  | false => false

/-- Golden-vector evaluator for `Monty31` product reduction: checks `x = aM * bM < R * P`,
    canonical inputs `< P`, and exact Montgomery reduction output matching `expectedCanon`. -/
def evalMontyMulVector (kind : MontyFieldKind) (a b expectedCanon : Nat) : Bool :=
  let p := montyPrime kind
  let mu := montyMu kind
  let aM := montyToMonty p a
  let bM := montyToMonty p b
  let prodM := montyMulMonty p mu aM bM
  let prodCanon := montyFromMonty p mu prodM
  Nat.blt a p && Nat.blt b p && Nat.beq prodCanon expectedCanon

end Plonky3ArithCodeCert.Spec
