# Mutant M1: `Mersenne31::Deserialize` Accepts Non-Canonical Zero Alias `P`

- **Target:** `mersenne-31/src/mersenne_31.rs` (`impl Deserialize for Mersenne31`)
- **Patch:** `patches/m01_mersenne31_accept_noncanonical_p.diff`
- **Witness Token:** `WITNESS_M1_MERSENNE31_NONCANONICAL_P`
- **Lean Disproof:** `BugInjection.Mutants.M1_Mersenne31NonCanonicalP.buggy_not_safe`
- **Impact:** Relaxing `val < P` to `val <= P` admits `val = 2^31 - 1 = P` as an alternate wire encoding of `0`, violating canonical proof-encoding uniqueness.
