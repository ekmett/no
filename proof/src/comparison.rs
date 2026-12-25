//! Fixed-field comparisons. Every produced proof passes the same verifier
//! used on supplied bytes. These unmasked experiments disclose witness data.
mod natural;
#[cfg(test)]
mod profile;
mod search;

use winterfell::{
    crypto::{hashers::Blake3_256, DefaultRandomCoin, MerkleTree},
    math::{fields::f64::BaseElement as B, FieldElement},
    matrix::ColMatrix,
    Air, AuxRandElements, BatchingMethod, CompositionPoly, CompositionPolyTrace,
    DefaultConstraintCommitment, DefaultConstraintEvaluator, DefaultTraceLde, FieldExtension,
    PartitionOptions, ProofOptions, Prover, StarkDomain, TraceInfo, TracePolyTable, TraceTable,
};
type Hash = Blake3_256<B>;
type Tree = MerkleTree<Hash>;
type Coin = DefaultRandomCoin<Hash>;

struct Engine<A: Air<BaseField = B>> {
    public: A::PublicInputs,
    opts: ProofOptions,
}
impl<A: Air<BaseField = B> + 'static> Prover for Engine<A>
where
    A::PublicInputs: Clone,
{
    type BaseField = B;
    type Air = A;
    type Trace = TraceTable<B>;
    type HashFn = Hash;
    type VC = Tree;
    type RandomCoin = Coin;
    type TraceLde<E: FieldElement<BaseField = B>> = DefaultTraceLde<E, Hash, Tree>;
    type ConstraintCommitment<E: FieldElement<BaseField = B>> =
        DefaultConstraintCommitment<E, Hash, Tree>;
    type ConstraintEvaluator<'a, E: FieldElement<BaseField = B>> =
        DefaultConstraintEvaluator<'a, A, E>;
    fn get_pub_inputs(&self, _: &Self::Trace) -> A::PublicInputs {
        self.public.clone()
    }
    fn options(&self) -> &ProofOptions {
        &self.opts
    }
    fn new_trace_lde<E: FieldElement<BaseField = B>>(
        &self,
        info: &TraceInfo,
        m: &ColMatrix<B>,
        d: &StarkDomain<B>,
        p: PartitionOptions,
    ) -> (Self::TraceLde<E>, TracePolyTable<E>) {
        DefaultTraceLde::new(info, m, d, p)
    }
    fn build_constraint_commitment<E: FieldElement<BaseField = B>>(
        &self,
        t: CompositionPolyTrace<E>,
        n: usize,
        d: &StarkDomain<B>,
        p: PartitionOptions,
    ) -> (Self::ConstraintCommitment<E>, CompositionPoly<E>) {
        DefaultConstraintCommitment::new(t, n, d, p)
    }
    fn new_evaluator<'a, E: FieldElement<BaseField = B>>(
        &self,
        a: &'a A,
        r: Option<AuxRandElements<E>>,
        c: winterfell::ConstraintCompositionCoefficients<E>,
    ) -> Self::ConstraintEvaluator<'a, E> {
        DefaultConstraintEvaluator::new(a, r, c)
    }
}

fn options() -> ProofOptions {
    ProofOptions::new(
        160,
        32,
        0,
        FieldExtension::Cubic,
        4,
        7,
        BatchingMethod::Linear,
        BatchingMethod::Linear,
    )
}

/// A comparison run has one public statement and either a witness or a proof.
pub enum Input<'a> {
    Witness(&'a str),
    Proof(Vec<u8>),
}

impl Input<'_> {
    fn bytes(
        self,
        produce: impl FnOnce(&str) -> Result<Vec<u8>, String>,
    ) -> Result<Vec<u8>, String> {
        match self {
            Self::Witness(text) => produce(text),
            Self::Proof(data) => Ok(data),
        }
    }
}

pub struct Verified {
    pub proof: Vec<u8>,
    pub report: String,
    pub term: Option<String>,
}

impl Verified {
    fn new(proof: Vec<u8>, summary: impl std::fmt::Display) -> Self {
        let report = format!("verified {summary}, {} bytes", proof.len());
        Self {
            proof,
            report,
            term: None,
        }
    }
}

pub enum Scheme {
    Arithmetic,
    Tiles,
    Search,
    Term,
}

impl Scheme {
    pub fn check(self, statement: &str, input: Input<'_>) -> Result<Verified, String> {
        let opts = options();
        match self {
            Self::Arithmetic => natural::run(statement, input, opts),
            Self::Tiles => natural::tiles::run(statement, input, opts),
            Self::Search => search::run(statement, input, opts),
            Self::Term => search::term::run(statement, input, opts),
        }
    }
}
