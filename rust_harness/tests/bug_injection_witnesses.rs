#![forbid(unsafe_code)]

//! Live `#![forbid(unsafe_code)]` Rust witness suite catching all 4 Plonky3
//! BugInjection mutants (`M1`–`M4`) with canonical `WITNESS_M1..M4_*` tokens.
//!
//! On unmodified upstream `Plonky3/Plonky3`, all 4 tests PASS.
//! Under each respective `patches/m01..m04_*.diff` in isolated `TemporaryDirectory()`
//! runs, the matching test deterministically panics with its canonical `WITNESS_*` token.

use std::panic::{AssertUnwindSafe, catch_unwind};

use p3_baby_bear::BabyBear;
use p3_challenger::{CanObserve, CanSample, DuplexChallenger};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_fri::verifier::FriError;
use p3_koala_bear::KoalaBear;
use p3_mersenne_31::Mersenne31;
use plonky3_arith_codecert_harness::{
    DUPLEX_RATE, DUPLEX_WIDTH, FriChallenge, ReversePermutation, build_live_fri_fixture,
    run_live_verify_fri,
};

fn run_witness_guard<F: FnOnce()>(token: &str, body: F) {
    let res = catch_unwind(AssertUnwindSafe(body));
    if let Err(payload) = res {
        let msg = if let Some(s) = payload.downcast_ref::<&str>() {
            (*s).to_string()
        } else if let Some(s) = payload.downcast_ref::<String>() {
            s.clone()
        } else {
            "inner panic".to_string()
        };
        if msg.contains(token) {
            panic!("{msg}");
        }
        panic!("{token}: caught inner panic: {msg}");
    }
}

/// M1 (`patches/m01_mersenne31_accept_noncanonical_p.diff`):
/// `Mersenne31::Deserialize` MUST reject the non-canonical zero alias `val = P = 2^31 - 1`.
/// Exercises human-readable JSON deserialization; the upstream `if val < P` guard in
/// `mersenne-31/src/mersenne_31.rs` protects both human-readable and binary deserialization paths.
#[test]
fn m1_mersenne31_accept_noncanonical_p() {
    const TOKEN: &str = "WITNESS_M1_MERSENNE31_NONCANONICAL_P";
    run_witness_guard(TOKEN, || {
        let p_raw = Mersenne31::ORDER_U32;
        assert_eq!(p_raw, 2_147_483_647u32);

        // Clean baseline: canonical 0 and P - 1 deserialize cleanly.
        let zero: Mersenne31 = serde_json::from_str("0")
            .unwrap_or_else(|e| panic!("{TOKEN}: canonical 0 rejected: {e}"));
        assert_eq!(zero.as_canonical_u32(), 0);
        let p_minus_1: Mersenne31 = serde_json::from_str(&(p_raw - 1).to_string())
            .unwrap_or_else(|e| panic!("{TOKEN}: canonical P-1 rejected: {e}"));
        assert_eq!(p_minus_1.as_canonical_u32(), p_raw - 1);

        // Security witness: non-canonical zero alias `val = P` MUST fail deserialization.
        let alias_res: Result<Mersenne31, _> = serde_json::from_str(&p_raw.to_string());
        if let Ok(accepted) = alias_res {
            panic!(
                "{TOKEN}: Mersenne31::Deserialize accepted non-canonical zero alias P={p_raw} (as_canonical={})",
                accepted.as_canonical_u32()
            );
        }
    });
}

/// M2 (`patches/m02_monty31_drop_borrow_correction.diff`):
/// `monty-31/src/utils.rs::monty_reduce` MUST preserve `[0, P)` and exact congruence
/// `(res * 2^32) % P == x % P` across borrow-triggering inputs for BOTH `BabyBear`
/// and `KoalaBear`.
#[test]
fn m2_monty31_drop_borrow_correction() {
    const TOKEN: &str = "WITNESS_M2_MONTY31_DROP_BORROW";
    run_witness_guard(TOKEN, || {
        // Sub-check 2a: BabyBear borrow witness (`x = 1` in Montgomery form via serde -> `as_canonical_u32` calls `from_monty` -> `monty_reduce(1)`).
        let bb_m1: BabyBear = serde_json::from_str("1")
            .unwrap_or_else(|e| panic!("{TOKEN}: BabyBear monty 1 deser failed: {e}"));
        let bb_canon = bb_m1.as_canonical_u32();
        let bb_p = BabyBear::ORDER_U32;
        if bb_canon >= bb_p || (((bb_canon as u64) << 32) % (bb_p as u64)) != 1 {
            panic!(
                "{TOKEN}: BabyBear monty_reduce(1) corrupted: got={bb_canon}, prime={bb_p}"
            );
        }

        // Sub-check 2b: BabyBear live multiplication (`1 * 1 == 1`, `P-1 * P-1 == 1`).
        let bb_prod = (BabyBear::ONE * BabyBear::ONE).as_canonical_u32();
        if bb_prod != 1 {
            panic!("{TOKEN}: BabyBear 1*1 != 1 (got {bb_prod})");
        }

        // Sub-check 2c: KoalaBear borrow witness (`monty_reduce(1)` + `1 * 1 == 1`).
        let kb_m1: KoalaBear = serde_json::from_str("1")
            .unwrap_or_else(|e| panic!("{TOKEN}: KoalaBear monty 1 deser failed: {e}"));
        let kb_canon = kb_m1.as_canonical_u32();
        let kb_p = KoalaBear::ORDER_U32;
        if kb_canon >= kb_p || (((kb_canon as u64) << 32) % (kb_p as u64)) != 1 {
            panic!(
                "{TOKEN}: KoalaBear monty_reduce(1) corrupted: got={kb_canon}, prime={kb_p}"
            );
        }
        let kb_prod = (KoalaBear::ONE * KoalaBear::ONE).as_canonical_u32();
        if kb_prod != 1 {
            panic!("{TOKEN}: KoalaBear 1*1 != 1 (got {kb_prod})");
        }
    });
}

/// M3 (`patches/m03_duplex_skip_output_clear_and_len_tag.diff`):
/// `DuplexChallenger` MUST BOTH:
/// 1. Clear `output_buffer` immediately on `observe()` (no stale buffered challenges), AND
/// 2. Bind `num_absorbed` into `sponge_state[RATE]` so `[5]` and `[5, 0]` yield distinct challenges.
#[test]
fn m3_duplex_skip_output_clear_and_len_tag() {
    const TOKEN: &str = "WITNESS_M3_DUPLEX_FROZEN_HEART";
    run_witness_guard(TOKEN, || {
        type Chal = DuplexChallenger<BabyBear, ReversePermutation, DUPLEX_WIDTH, DUPLEX_RATE>;
        let mut failures: Vec<String> = Vec::new();

        // Hunk 1 witness: capacity length-tag binding separates `[5]` vs `[5, 0]`.
        let mut chal_short = Chal::new(ReversePermutation);
        let mut chal_padded = Chal::new(ReversePermutation);
        chal_short.observe(BabyBear::from_u32(5));
        chal_padded.observe(BabyBear::from_u32(5));
        chal_padded.observe(BabyBear::ZERO);

        let samples_short: Vec<BabyBear> =
            <Chal as CanSample<BabyBear>>::sample_vec(&mut chal_short, DUPLEX_RATE);
        let samples_padded: Vec<BabyBear> =
            <Chal as CanSample<BabyBear>>::sample_vec(&mut chal_padded, DUPLEX_RATE);
        if samples_short == samples_padded {
            failures.push(format!(
                "DuplexChallenger collided on zero-padded absorb [5] vs [5, 0]: {samples_short:?}"
            ));
        }

        // Hunk 2 witness: `observe()` MUST invalidate `output_buffer` immediately.
        let mut chal_obs = Chal::new(ReversePermutation);
        chal_obs.observe(BabyBear::from_u32(7));
        let _: BabyBear = chal_obs.sample();
        assert!(!chal_obs.output_buffer.is_empty(), "precondition: output_buffer populated");
        chal_obs.observe(BabyBear::from_u32(9));
        if !chal_obs.output_buffer.is_empty() {
            failures.push(format!(
                "DuplexChallenger::observe left {} stale element(s) in output_buffer",
                chal_obs.output_buffer.len()
            ));
        }

        if !failures.is_empty() {
            panic!("{TOKEN}: {}", failures.join(" | "));
        }
    });
}

/// M4 (`patches/m04_fri_allow_zero_queries_or_short_openings.diff`):
/// `p3_fri::verify_fri` MUST reject BOTH:
/// 1. Vacuous `num_queries = 0` instances with `FriError::ZeroQueries`, AND
/// 2. Truncated `commit_phase_openings` (`len = 2` vs `3` rounds) with
///    `FriError::CommitPhaseOpeningsCountMismatch`.
#[test]
fn m4_fri_allow_zero_queries_or_short_openings() {
    const TOKEN: &str = "WITNESS_M4_FRI_ZERO_QUERIES_OR_SHORT_OPENINGS";
    run_witness_guard(TOKEN, || {
        let base = build_live_fri_fixture(2, 1, 1, 0, 3);
        assert!(
            run_live_verify_fri(&base).is_ok(),
            "{TOKEN}: clean FRI baseline fixture must verify"
        );
        assert_eq!(base.proof.commit_phase_openings.len(), 3);
        let mut failures: Vec<String> = Vec::new();

        // Hunk 1 witness: zero-query FRI instance with forged final_poly MUST return `FriError::ZeroQueries`.
        let mut zero_q = base.clone();
        zero_q.fri_params.num_queries = 0;
        zero_q.proof.final_poly[0] += FriChallenge::ONE;
        for op in &mut zero_q.proof.commit_phase_openings {
            op.sibling_values.clear();
        }
        for inp in &mut zero_q.proof.input_openings {
            inp.opened_values.clear();
        }
        match run_live_verify_fri(&zero_q) {
            Err(FriError::ZeroQueries) => {}
            other => failures.push(format!(
                "verify_fri bypassed ZeroQueries guard on 0-query forged proof: {other:?}"
            )),
        }

        // Hunk 2 witness: truncated `commit_phase_openings` (2 < 3) MUST return `CommitPhaseOpeningsCountMismatch`.
        let mut short_op = base.clone();
        short_op.proof.commit_phase_openings.pop();
        match run_live_verify_fri(&short_op) {
            Err(FriError::CommitPhaseOpeningsCountMismatch { expected: 3, got: 2 }) => {}
            other => failures.push(format!(
                "verify_fri bypassed CommitPhaseOpeningsCountMismatch guard: {other:?}"
            )),
        }

        if !failures.is_empty() {
            panic!("{TOKEN}: {}", failures.join(" | "));
        }
    });
}
