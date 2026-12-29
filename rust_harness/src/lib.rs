#![forbid(unsafe_code)]

//! Live `#![forbid(unsafe_code)]` Rust verification harness driving unmodified
//! upstream `Plonky3/Plonky3` (`0.8.0`) crates (`p3-mersenne-31`, `p3-monty-31`,
//! `p3-baby-bear`, `p3-koala-bear`, `p3-challenger`, `p3-fri`) with zero inline
//! re-implementations of Plonky3 arithmetic or verifier logic.

use core::marker::PhantomData;

use p3_baby_bear::{BabyBear, Poseidon2BabyBear};
use p3_challenger::{CanObserve, DuplexChallenger, FieldChallenger};
use p3_commit::{ExtensionMmcs, Mmcs, OpeningRequest, Pcs};
use p3_dft::Radix2Dit;
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::extension::BinomialExtensionField;
use p3_field::Field;
use p3_fri::verifier::{FriError, verify_fri};
use p3_fri::{
    BatchMultiOpening, CommitmentWithOpeningPoints, FriParameters, FriProof, PcsShape,
    PcsVerifierTranscript, TwoAdicFriFolding, TwoAdicFriFoldingForMmcs, TwoAdicFriPcs,
};
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{CryptographicPermutation, PaddingFreeSponge, Permutation, TruncatedPermutation};
use rand::SeedableRng;
use rand::rngs::SmallRng;

pub const DUPLEX_WIDTH: usize = 16;
pub const DUPLEX_RATE: usize = 8;

/// Bijective reverse permutation over `[F; 16]`, matching Plonky3's own
/// `challenger/src/duplex_challenger.rs` test permutation.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReversePermutation;

impl<F: Clone> Permutation<[F; DUPLEX_WIDTH]> for ReversePermutation {
    fn permute_mut(&self, input: &mut [F; DUPLEX_WIDTH]) {
        input.reverse();
    }
}

impl<F: Clone> CryptographicPermutation<[F; DUPLEX_WIDTH]> for ReversePermutation {}

pub type FriVal = BabyBear;
pub type FriChallenge = BinomialExtensionField<FriVal, 4>;
pub type FriPerm = Poseidon2BabyBear<16>;
pub type FriHash = PaddingFreeSponge<FriPerm, 16, 8, 8>;
pub type FriCompress = TruncatedPermutation<FriPerm, 2, 8, 16>;
pub type FriValMmcs =
    MerkleTreeMmcs<<FriVal as Field>::Packing, <FriVal as Field>::Packing, FriHash, FriCompress, 2, 8>;
pub type FriChallengeMmcs = ExtensionMmcs<FriVal, FriChallenge, FriValMmcs>;
pub type FriChallenger = DuplexChallenger<FriVal, FriPerm, 16, 8>;
pub type LiveFriProof =
    FriProof<FriChallenge, FriChallengeMmcs, FriVal, Vec<BatchMultiOpening<FriVal, FriValMmcs>>>;
pub type LiveFriFolding = TwoAdicFriFoldingForMmcs<FriVal, FriValMmcs>;
pub type LiveFriError =
    FriError<<FriChallengeMmcs as Mmcs<FriChallenge>>::Error, <FriValMmcs as Mmcs<FriVal>>::Error>;

#[derive(Clone)]
pub struct LiveFriFixture {
    pub fri_params: FriParameters<FriChallengeMmcs>,
    pub input_mmcs: FriValMmcs,
    pub proof: LiveFriProof,
    pub challenger: FriChallenger,
    pub alpha: FriChallenge,
    pub commitments_with_opening_points: Vec<
        CommitmentWithOpeningPoints<
            FriChallenge,
            <FriValMmcs as Mmcs<FriVal>>::Commitment,
            TwoAdicMultiplicativeCoset<FriVal>,
        >,
    >,
}

/// Construct a deterministic, real `TwoAdicFriPcs` proof & verifier fixture
/// directly through live unmodified `p3-fri` and `p3-baby-bear`.
pub fn build_live_fri_fixture(
    num_queries: usize,
    log_blowup: usize,
    max_log_arity: usize,
    log_final_poly_len: usize,
    log_degree: usize,
) -> LiveFriFixture {
    let mut rng = SmallRng::seed_from_u64(42);
    let perm = FriPerm::new_from_rng_128(&mut rng);
    let hash = FriHash::new(perm.clone());
    let compress = FriCompress::new(perm.clone());

    let input_mmcs = FriValMmcs::new(hash.clone(), compress.clone(), 0);
    let challenge_mmcs = FriChallengeMmcs::new(FriValMmcs::new(hash, compress, 0));

    let fri_params = FriParameters {
        log_blowup,
        log_final_poly_len,
        max_log_arity,
        num_queries,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 0,
        mmcs: challenge_mmcs,
    };

    let pcs = TwoAdicFriPcs::new(Radix2Dit::default(), input_mmcs.clone(), fri_params.clone());
    let width = 2;
    let domain = <TwoAdicFriPcs<FriVal, Radix2Dit<FriVal>, FriValMmcs, FriChallengeMmcs> as Pcs<
        FriChallenge,
        FriChallenger,
    >>::natural_domain_for_degree(&pcs, 1 << log_degree);
    let trace = RowMajorMatrix::<FriVal>::rand_nonzero(&mut rng, 1 << log_degree, width);

    let (commitment, prover_data) =
        <TwoAdicFriPcs<FriVal, Radix2Dit<FriVal>, FriValMmcs, FriChallengeMmcs> as Pcs<
            FriChallenge,
            FriChallenger,
        >>::commit(&pcs, [(domain, trace)])
        .expect("live TwoAdicFriPcs::commit must succeed on valid fixture");

    let mut p_challenger = FriChallenger::new(perm.clone());
    p_challenger.observe(&commitment);
    let zeta: FriChallenge = p_challenger.sample_algebra_element();
    let (opened_values, proof) = pcs
        .open(
            vec![OpeningRequest {
                prover_data: &prover_data,
                points: vec![vec![zeta]],
            }],
            &mut p_challenger,
        )
        .expect("live TwoAdicFriPcs::open must succeed on valid fixture");

    let mut v_challenger = FriChallenger::new(perm);
    v_challenger.observe(&commitment);
    let v_zeta: FriChallenge = v_challenger.sample_algebra_element();
    assert_eq!(v_zeta, zeta, "prover and verifier must sample identical zeta");

    let cwop: Vec<CommitmentWithOpeningPoints<_, _, _>> = vec![
        (
            commitment,
            vec![(domain, vec![(zeta, opened_values[0][0][0].clone())])],
        )
            .into(),
    ];

    let mut transcript = PcsVerifierTranscript::<FriChallenger, FriVal, FriChallenge>::new(
        &mut v_challenger,
        PcsShape::from_claims(&fri_params, &cwop),
    );
    transcript
        .claimed_openings(&cwop)
        .expect("claims describe their own shape");
    let alpha = transcript
        .batch_phase(Some(proof.batch_pow_witness))
        .expect("batch_phase replay must succeed");
    transcript.delegate(|_| ());
    transcript.finish();

    LiveFriFixture {
        fri_params,
        input_mmcs,
        proof,
        challenger: v_challenger,
        alpha,
        commitments_with_opening_points: cwop,
    }
}

/// Invoke live unmodified `p3_fri::verify_fri` on a fixture.
pub fn run_live_verify_fri(fixture: &LiveFriFixture) -> Result<(), LiveFriError> {
    let folding: LiveFriFolding = TwoAdicFriFolding(PhantomData);
    let mut challenger = fixture.challenger.clone();
    verify_fri(
        &folding,
        &fixture.fri_params,
        &fixture.proof,
        &mut challenger,
        &fixture.commitments_with_opening_points,
        &fixture.input_mmcs,
        fixture.alpha,
    )
}
