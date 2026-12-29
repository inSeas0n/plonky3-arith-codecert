#![forbid(unsafe_code)]

//! Live `#![forbid(unsafe_code)]` Rust differential parity harness executing EVERY
//! accept and reject row of `artifacts/golden_vectors.json` directly against live
//! unmodified `Plonky3/Plonky3` (`0.8.0`) crates.

use std::collections::HashMap;
use std::env;
use std::fs;
use std::path::PathBuf;

use p3_baby_bear::BabyBear;
use p3_challenger::{CanObserve, CanSample, DuplexChallenger};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::integers::QuotientMap;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear;
use p3_mersenne_31::Mersenne31;
use plonky3_arith_codecert_harness::{
    DUPLEX_RATE, DUPLEX_WIDTH, LiveFriFixture, ReversePermutation, build_live_fri_fixture,
    run_live_verify_fri,
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Debug, Deserialize)]
struct GoldenFile {
    total_vectors: usize,
    accept_vectors: usize,
    reject_vectors: usize,
    vectors: Vec<GoldenRow>,
}

#[derive(Debug, Deserialize)]
struct GoldenRow {
    id: String,
    pillar: String,
    kind: String,
    lean_accept: bool,
    expected_accept: bool,
    params: Value,
}

fn eval_m31_deserialize(params: &Value) -> bool {
    let raw = params["raw"].as_u64().expect("raw u64") as u32;
    let json_res: Result<Mersenne31, _> = serde_json::from_str(&raw.to_string());
    let checked = <Mersenne31 as QuotientMap<u32>>::from_canonical_checked(raw);
    assert_eq!(
        json_res.is_ok(),
        checked.is_some(),
        "Mersenne31::Deserialize diverged from from_canonical_checked on raw={raw}"
    );
    match (json_res, checked) {
        (Ok(m), Some(c)) => m.as_canonical_u32() == raw && c.as_canonical_u32() == raw,
        _ => false,
    }
}

fn eval_m31_arith(params: &Value) -> bool {
    let a = params["a"].as_u64().expect("a") as u32;
    let b = params["b"].as_u64().expect("b") as u32;
    let expected_sum = params["expected_sum"].as_u64().expect("expected_sum") as u32;
    let expected_prod = params["expected_prod"].as_u64().expect("expected_prod") as u32;
    let fa = Mersenne31::new(a);
    let fb = Mersenne31::new(b);
    let got_sum = (fa + fb).as_canonical_u32();
    let got_prod = (fa * fb).as_canonical_u32();
    got_sum == expected_sum
        && got_prod == expected_prod
        && expected_sum < Mersenne31::ORDER_U32
        && expected_prod < Mersenne31::ORDER_U32
}

fn eval_monty_deserialize(params: &Value) -> bool {
    let field = params["field"].as_str().expect("field str");
    let raw_monty = params["raw_monty"].as_u64().expect("raw_monty") as u32;
    match field {
        "baby_bear" => match serde_json::from_str::<BabyBear>(&raw_monty.to_string()) {
            Ok(elem) => {
                let canon = elem.as_canonical_u32();
                let p = BabyBear::ORDER_U32 as u64;
                canon < BabyBear::ORDER_U32
                    && (((canon as u64) << 32) % p == (raw_monty as u64) % p)
            }
            Err(_) => false,
        },
        "koala_bear" => match serde_json::from_str::<KoalaBear>(&raw_monty.to_string()) {
            Ok(elem) => {
                let canon = elem.as_canonical_u32();
                let p = KoalaBear::ORDER_U32 as u64;
                canon < KoalaBear::ORDER_U32
                    && (((canon as u64) << 32) % p == (raw_monty as u64) % p)
            }
            Err(_) => false,
        },
        other => panic!("unexpected field kind: {other}"),
    }
}

fn eval_monty_mul(params: &Value) -> bool {
    let field = params["field"].as_str().expect("field str");
    let a = params["a"].as_u64().expect("a") as u32;
    let b = params["b"].as_u64().expect("b") as u32;
    let expected_canon = params["expected_canon"].as_u64().expect("expected_canon") as u32;
    match field {
        "baby_bear" => {
            let (Some(fa), Some(fb)) = (
                <BabyBear as QuotientMap<u32>>::from_canonical_checked(a),
                <BabyBear as QuotientMap<u32>>::from_canonical_checked(b),
            ) else {
                return false;
            };
            (fa * fb).as_canonical_u32() == expected_canon
        }
        "koala_bear" => {
            let (Some(fa), Some(fb)) = (
                <KoalaBear as QuotientMap<u32>>::from_canonical_checked(a),
                <KoalaBear as QuotientMap<u32>>::from_canonical_checked(b),
            ) else {
                return false;
            };
            (fa * fb).as_canonical_u32() == expected_canon
        }
        other => panic!("unexpected field kind: {other}"),
    }
}

fn eval_duplex_for_field<F: PrimeField32>(
    inputs: &[u32],
    expected_first_sample: u32,
    check_observe_clears: bool,
    check_zero_pad_sep: bool,
) -> bool {
    type Chal<F> = DuplexChallenger<F, ReversePermutation, DUPLEX_WIDTH, DUPLEX_RATE>;
    let mut chal = Chal::<F>::new(ReversePermutation);
    for &v in inputs {
        chal.observe(F::from_u32(v));
    }

    let clear_ok = if check_observe_clears {
        let mut c2 = chal.clone();
        let _: F = c2.sample();
        c2.observe(F::ONE);
        c2.output_buffer.is_empty()
    } else {
        true
    };

    let s1: F = chal.sample();
    let sample_ok = s1.as_canonical_u32() == expected_first_sample;

    let pad_sep_ok = if check_zero_pad_sep {
        let mut ca = Chal::<F>::new(ReversePermutation);
        let mut cb = Chal::<F>::new(ReversePermutation);
        for &v in inputs {
            ca.observe(F::from_u32(v));
            cb.observe(F::from_u32(v));
        }
        cb.observe(F::ZERO);
        let sa: Vec<F> = <Chal<F> as CanSample<F>>::sample_vec(&mut ca, DUPLEX_RATE);
        let sb: Vec<F> = <Chal<F> as CanSample<F>>::sample_vec(&mut cb, DUPLEX_RATE);
        sa != sb
    } else {
        true
    };

    clear_ok && sample_ok && pad_sep_ok
}

fn eval_duplex_observe_sample(params: &Value) -> bool {
    let field = params["field"].as_str().expect("field str");
    let inputs: Vec<u32> = params["inputs"]
        .as_array()
        .expect("inputs array")
        .iter()
        .map(|v| v.as_u64().expect("u64") as u32)
        .collect();
    let expected = params["expected_first_sample"].as_u64().expect("expected") as u32;
    let chk_clr = params["check_observe_clears"].as_bool().expect("chk_clr");
    let chk_pad = params["check_zero_pad_sep"].as_bool().expect("chk_pad");
    match field {
        "baby_bear" => eval_duplex_for_field::<BabyBear>(&inputs, expected, chk_clr, chk_pad),
        "koala_bear" => eval_duplex_for_field::<KoalaBear>(&inputs, expected, chk_clr, chk_pad),
        other => panic!("unexpected field kind: {other}"),
    }
}

fn eval_fri_verify_shape(
    params: &Value,
    cache: &mut HashMap<(usize, usize, usize, usize, usize), LiveFriFixture>,
) -> bool {
    let nq = params["num_queries"].as_u64().expect("nq") as usize;
    let lb = params["log_blowup"].as_u64().expect("lb") as usize;
    let ma = params["max_log_arity"].as_u64().expect("ma") as usize;
    let lfp = params["log_final_poly_len"].as_u64().expect("lfp") as usize;
    let cm = params["committed_matrices"].as_u64().expect("cm") as usize;
    let ld = params["log_degree"].as_u64().expect("ld") as usize;
    let ol = params["openings_len"].as_u64().expect("ol") as usize;
    let cl = params["commits_len"].as_u64().expect("cl") as usize;
    let pl = params["pow_witnesses_len"].as_u64().expect("pl") as usize;
    let fpl = params["final_poly_len"].as_u64().expect("fpl") as usize;
    let siblings_ok = params["siblings_ok"].as_bool().expect("siblings_ok");
    let zero_pow_ok = params["zero_pow_ok"].as_bool().expect("zero_pow_ok");

    // Pick a valid base fixture for proving, then mutate strictly the targeted parameter/shape field.
    let base_nq = nq.max(1);
    let base_lb = lb.max(1);
    let base_ma = ma.max(1);
    let base_ld = if ld >= 20 { 3 } else { ld };
    let key = (base_nq, base_lb, base_ma, lfp, base_ld);
    let mut fixture = cache
        .entry(key)
        .or_insert_with(|| build_live_fri_fixture(base_nq, base_lb, base_ma, lfp, base_ld))
        .clone();

    fixture.fri_params.num_queries = nq;
    fixture.fri_params.log_blowup = lb;
    fixture.fri_params.max_log_arity = ma;

    if cm == 0 {
        fixture.commitments_with_opening_points.clear();
    } else if ld >= 20 {
        // Construct O(1) coset domain with log_degree = 27 so log_global_max_height = 28 > TWO_ADICITY (27).
        let huge_domain = TwoAdicMultiplicativeCoset::new(BabyBear::GENERATOR, ld)
            .expect("2^27 coset exists in BabyBear");
        fixture.commitments_with_opening_points[0].matrices[0].domain = huge_domain;
    }

    // Adjust commit_phase_openings length
    while fixture.proof.commit_phase_openings.len() > ol {
        fixture.proof.commit_phase_openings.pop();
    }
    while fixture.proof.commit_phase_openings.len() < ol {
        let extra = fixture.proof.commit_phase_openings[0].clone();
        fixture.proof.commit_phase_openings.push(extra);
    }

    // Adjust commit_phase_commits length
    while fixture.proof.commit_phase_commits.len() > cl {
        fixture.proof.commit_phase_commits.pop();
    }
    while fixture.proof.commit_phase_commits.len() < cl {
        let extra = fixture.proof.commit_phase_commits[0].clone();
        fixture.proof.commit_phase_commits.push(extra);
    }

    // Adjust commit_pow_witnesses length
    while fixture.proof.commit_pow_witnesses.len() > pl {
        fixture.proof.commit_pow_witnesses.pop();
    }
    while fixture.proof.commit_pow_witnesses.len() < pl {
        fixture.proof.commit_pow_witnesses.push(BabyBear::ZERO);
    }

    // Adjust final_poly length
    while fixture.proof.final_poly.len() > fpl {
        fixture.proof.final_poly.pop();
    }
    while fixture.proof.final_poly.len() < fpl {
        let extra = fixture.proof.final_poly[0];
        fixture.proof.final_poly.push(extra);
    }

    if !siblings_ok && !fixture.proof.commit_phase_openings.is_empty() {
        fixture.proof.commit_phase_openings[0].sibling_values[0].pop();
    }

    if !zero_pow_ok {
        fixture.proof.query_pow_witness = BabyBear::ONE;
    }

    run_live_verify_fri(&fixture).is_ok()
}

fn pearson_r(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut dx = 0.0;
    let mut dy = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let a = x - mx;
        let b = y - my;
        num += a * b;
        dx += a * a;
        dy += b * b;
    }
    if dx == 0.0 || dy == 0.0 {
        0.0
    } else {
        num / (dx.sqrt() * dy.sqrt())
    }
}

#[test]
fn live_plonky3_golden_vectors_parity() {
    let golden_path = env::var("PLONKY3_ARITH_CODECERT_GOLDEN_JSON")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join("artifacts")
                .join("golden_vectors.json")
        });

    let raw = fs::read_to_string(&golden_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", golden_path.display()));
    let gf: GoldenFile = serde_json::from_str(&raw).expect("valid golden_vectors.json");

    assert_eq!(gf.vectors.len(), gf.total_vectors, "vector count header mismatch");
    assert_eq!(gf.accept_vectors + gf.reject_vectors, gf.total_vectors);

    let mut fri_cache: HashMap<(usize, usize, usize, usize, usize), LiveFriFixture> = HashMap::new();
    let mut checked_vectors = 0usize;
    let mut matched_vectors = 0usize;
    let mut lean_bits: Vec<f64> = Vec::with_capacity(gf.total_vectors);
    let mut rust_bits: Vec<f64> = Vec::with_capacity(gf.total_vectors);
    let mut mismatches: Vec<String> = Vec::new();
    let mut pillar_counts: HashMap<String, (usize, usize)> = HashMap::new();

    for row in &gf.vectors {
        let actual = match row.kind.as_str() {
            "m31_deserialize" => eval_m31_deserialize(&row.params),
            "m31_arith" => eval_m31_arith(&row.params),
            "monty_deserialize" => eval_monty_deserialize(&row.params),
            "monty_mul" => eval_monty_mul(&row.params),
            "duplex_observe_sample" => eval_duplex_observe_sample(&row.params),
            "fri_verify_shape" => eval_fri_verify_shape(&row.params, &mut fri_cache),
            other => panic!("unknown vector kind: {other}"),
        };

        checked_vectors += 1;
        lean_bits.push(if row.lean_accept { 1.0 } else { 0.0 });
        rust_bits.push(if actual { 1.0 } else { 0.0 });

        let entry = pillar_counts.entry(row.pillar.clone()).or_insert((0, 0));
        entry.0 += 1;

        if actual == row.lean_accept && actual == row.expected_accept {
            matched_vectors += 1;
            entry.1 += 1;
        } else {
            mismatches.push(format!(
                "FAIL_PARITY_MISMATCH id={} pillar={} kind={} lean={} expected={} rust={}",
                row.id, row.pillar, row.kind, row.lean_accept, row.expected_accept, actual
            ));
        }
    }

    assert_eq!(checked_vectors, gf.total_vectors, "all golden rows must execute");
    let r = pearson_r(&lean_bits, &rust_bits);
    let r_rounded = if (r - 1.0).abs() < 1e-12 { 1.0 } else { r };
    let zero_day_embargo_triggered = !mismatches.is_empty() || matched_vectors != checked_vectors;
    let passed = !zero_day_embargo_triggered && r_rounded == 1.0;

    if let Ok(receipt_out) = env::var("PLONKY3_ARITH_CODECERT_PARITY_RECEIPT") {
        let mut by_pillar = serde_json::Map::new();
        let mut keys: Vec<String> = pillar_counts.keys().cloned().collect();
        keys.sort();
        for k in keys {
            let (tot, mat) = pillar_counts[&k];
            by_pillar.insert(k, json!({ "total": tot, "matched": mat }));
        }
        let receipt = json!({
            "schema_version": "plonky3-arith-rust-parity-v1",
            "upstream_repo": "https://github.com/Plonky3/Plonky3",
            "upstream_commit": "0d803737b681774186cd283b1fd2d8e493655c82",
            "forbid_unsafe_code": true,
            "total_vectors": gf.total_vectors,
            "accept_vectors": gf.accept_vectors,
            "reject_vectors": gf.reject_vectors,
            "checked_vectors": checked_vectors,
            "matched_vectors": matched_vectors,
            "pearson_r": r_rounded,
            "passed": passed,
            "zero_day_embargo_triggered": zero_day_embargo_triggered,
            "mismatches": mismatches,
            "pillars": by_pillar
        });
        let rendered = serde_json::to_string_pretty(&receipt).expect("serialize receipt") + "\n";
        fs::write(&receipt_out, rendered).expect("write parity receipt");
    }

    assert!(
        mismatches.is_empty(),
        "Live Plonky3 parity mismatches detected:\n{}",
        mismatches.join("\n")
    );
    assert_eq!(matched_vectors, gf.total_vectors);
    assert_eq!(r_rounded, 1.0);
}
