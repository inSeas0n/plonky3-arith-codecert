# Mutant M2: `Monty31::monty_reduce` Drops Borrow Correction `corr`

- **Target:** `monty-31/src/utils.rs` (`pub(crate) const fn monty_reduce`)
- **Patch:** `patches/m02_monty31_drop_borrow_correction.diff`
- **Witness Token:** `WITNESS_M2_MONTY31_DROP_BORROW`
- **Lean Disproof:** `BugInjection.Mutants.M2_Monty31DropBorrow.buggy_not_safe`
- **Impact:** Dropping `let corr = if over { MP::PRIME } else { 0 };` leaves negative differences `x - u < 0` wrapped near `2^32 - d >= P`, corrupting both `BabyBear` and `KoalaBear` Montgomery reductions.
