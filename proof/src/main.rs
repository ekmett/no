// Optional proof of a completed Sudoku against independent public clues.
// The only source of the completion is the Clank answer on stdin.
// No zero-knowledge masking. The proof can reveal solution values.
use std::{
    fs,
    io::{self, Read},
};
use winterfell::{
    crypto::{hashers::Blake3_256, DefaultRandomCoin, MerkleTree},
    math::{fields::f64::BaseElement as B, FieldElement, ToElements},
    matrix::ColMatrix,
    AcceptableOptions, Air, AirContext, Assertion, AuxRandElements, BatchingMethod,
    CompositionPoly, CompositionPolyTrace, DefaultConstraintCommitment, DefaultConstraintEvaluator,
    DefaultTraceLde, EvaluationFrame, FieldExtension, PartitionOptions, Proof, ProofOptions,
    Prover, StarkDomain, TraceInfo, TracePolyTable, TraceTable,
    TransitionConstraintDegree as Degree,
};
type Hash = Blake3_256<B>;
type Tree = MerkleTree<Hash>;
type Coin = DefaultRandomCoin<Hash>;

#[derive(Clone)]
struct Puzzle {
    n: usize,
    clues: Vec<u8>,
}
impl ToElements<B> for Puzzle {
    fn to_elements(&self) -> Vec<B> {
        let mut el = vec![B::new(self.n as u64)];
        el.extend(self.clues.iter().copied().map(B::from));
        el
    }
}
impl Puzzle {
    fn side(&self) -> usize {
        match self.n {
            9 => 3,
            16 => 4,
            _ => panic!(),
        }
    }
    fn len(&self) -> usize {
        (self.n + 1).next_power_of_two()
    }
    fn goal(&self) -> B {
        B::new(0x1111111111111111u64 >> (4 * (16 - self.n)))
    }
    fn assertions(&self) -> Vec<Assertion<B>> {
        let n = self.n;
        assert_eq!(self.clues.len(), n * n);
        let mut out = Vec::new();
        for c in 0..n {
            out.push(Assertion::single(4 * n + c, 0, B::ZERO));
            out.push(Assertion::single(4 * n + c, n, self.goal()));
        }
        for (i, &v) in self.clues.iter().enumerate() {
            assert!(v as usize <= n);
            if v == 0 {
                continue;
            }
            for bit in 0..4 {
                out.push(Assertion::single(
                    4 * (i % n) + bit,
                    i / n,
                    B::from(((v - 1) >> bit) & 1),
                ));
            }
        }
        out
    }
    fn trace(&self, grid: &[u8]) -> TraceTable<B> {
        let n = self.n;
        assert_eq!(grid.len(), n * n);
        let mut cols = vec![vec![B::ZERO; self.len()]; 5 * n];
        for r in 0..self.len() - 1 {
            // The padding repeats a valid row. Only the first n rows feed
            // the column end assertions and box-band checks.
            for c in 0..n {
                let d = grid[(r % n) * n + c];
                assert!((1..=16).contains(&d));
                for bit in 0..4 {
                    cols[4 * c + bit][r] = B::from(((d - 1) >> bit) & 1);
                }
                cols[4 * n + c][r + 1] = cols[4 * n + c][r] + B::new(1u64 << (4 * (d - 1)));
            }
        }
        TraceTable::init(cols)
    }
}
struct Sudoku {
    ctx: AirContext<B>,
    puzzle: Puzzle,
}
impl Air for Sudoku {
    type BaseField = B;
    type PublicInputs = Puzzle;
    fn new(info: TraceInfo, puzzle: Puzzle, opts: ProofOptions) -> Self {
        let n = puzzle.n;
        assert_eq!(info.width(), 5 * n);
        assert_eq!(info.length(), puzzle.len());
        let mut deg = vec![Degree::new(2); 4 * n];
        deg.extend(vec![Degree::new(4); n + 1]);
        deg.extend(vec![
            Degree::with_cycles(1, vec![puzzle.len()]);
            puzzle.side()
        ]);
        let ctx = AirContext::new(info, deg, puzzle.assertions().len(), opts);
        Self { ctx, puzzle }
    }
    fn context(&self) -> &AirContext<B> {
        &self.ctx
    }
    fn get_assertions(&self) -> Vec<Assertion<B>> {
        self.puzzle.assertions()
    }
    fn get_periodic_column_values(&self) -> Vec<Vec<B>> {
        let b = self.puzzle.side();
        let mut mask = vec![B::ZERO; self.puzzle.len()];
        let mut target = mask.clone();
        for band in 1..=b {
            mask[band * b - 1] = B::ONE;
            target[band * b - 1] = self.puzzle.goal() * B::new(band as u64);
        }
        vec![mask, target]
    }
    fn evaluate_transition<E: FieldElement + From<B>>(
        &self,
        frame: &EvaluationFrame<E>,
        periodic: &[E],
        out: &mut [E],
    ) {
        let n = self.puzzle.n;
        let b = self.puzzle.side();
        let cur = frame.current();
        let next = frame.next();
        let mut sum = E::ZERO;
        for c in 0..n {
            let mut weight = E::ONE;
            for k in 0..4 {
                let bit = cur[4 * c + k];
                out[4 * c + k] = bit * (bit - E::ONE);
                weight *= E::ONE + bit * E::from(B::new((1u64 << (4 << k)) - 1));
            }
            sum += weight;
            out[4 * n + c] = next[4 * n + c] - cur[4 * n + c] - weight;
        }
        out[5 * n] = sum - E::from(self.puzzle.goal());
        for stack in 0..b {
            let mut accum = E::ZERO;
            for c in stack * b..(stack + 1) * b {
                accum += next[4 * n + c];
            }
            out[5 * n + 1 + stack] = periodic[0] * accum - periodic[1];
        }
    }
}
struct Engine {
    puzzle: Puzzle,
    opts: ProofOptions,
}
impl Prover for Engine {
    type BaseField = B;
    type Air = Sudoku;
    type Trace = TraceTable<B>;
    type HashFn = Hash;
    type VC = Tree;
    type RandomCoin = Coin;
    type TraceLde<E: FieldElement<BaseField = B>> = DefaultTraceLde<E, Hash, Tree>;
    type ConstraintCommitment<E: FieldElement<BaseField = B>> =
        DefaultConstraintCommitment<E, Hash, Tree>;
    type ConstraintEvaluator<'a, E: FieldElement<BaseField = B>> =
        DefaultConstraintEvaluator<'a, Sudoku, E>;
    fn get_pub_inputs(&self, _: &Self::Trace) -> Puzzle {
        self.puzzle.clone()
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
        a: &'a Sudoku,
        r: Option<AuxRandElements<E>>,
        c: winterfell::ConstraintCompositionCoefficients<E>,
    ) -> Self::ConstraintEvaluator<'a, E> {
        DefaultConstraintEvaluator::new(a, r, c)
    }
}

fn valid(proof: Proof, p: Puzzle, options: ProofOptions) -> bool {
    winterfell::verify::<Sudoku, Hash, Coin, Tree>(
        proof,
        p,
        &AcceptableOptions::OptionSet(vec![options]),
    )
    .is_ok()
}
fn solution(input: &str) -> Vec<u8> {
    let body = input
        .trim()
        .strip_prefix("puzzle([[")
        .and_then(|s| s.strip_suffix("]])"))
        .expect("expected a solved puzzle");
    let rows: Vec<_> = body.split("], [").collect();
    assert_eq!(rows.len(), 9);
    let mut cells = Vec::new();
    for row in rows {
        let v: Vec<u8> = row
            .split(',')
            .map(|x| x.trim().parse().expect("invalid cell"))
            .collect();
        assert_eq!(v.len(), 9);
        assert!(v.iter().all(|&d| (1..=9).contains(&d)));
        cells.extend(v);
    }
    cells
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 4, "expected prove|verify PUZZLE PROOF");
    let source = fs::read_to_string(&args[2]).unwrap();
    let clues: Vec<_> = source
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| {
            assert!(b.is_ascii_digit());
            b - b'0'
        })
        .collect();
    assert_eq!(clues.len(), 81);
    let p = Puzzle { n: 9, clues };
    let opts = ProofOptions::new(
        160,
        32,
        0,
        FieldExtension::Cubic,
        4,
        7,
        BatchingMethod::Linear,
        BatchingMethod::Linear,
    );
    let data = match args[1].as_str() {
        "prove" => {
            let mut text = String::new();
            io::stdin().read_to_string(&mut text).unwrap();
            let grid = solution(&text);
            let e = Engine {
                puzzle: p.clone(),
                opts: opts.clone(),
            };
            e.prove(p.trace(&grid)).unwrap().to_bytes()
        }
        "verify" => fs::read(&args[3]).unwrap(),
        _ => panic!("expected prove or verify"),
    };
    let proof = Proof::from_bytes(&data).unwrap();
    if proof.to_bytes() != data || !valid(proof, p, opts) {
        eprintln!("rejected");
        std::process::exit(1);
    }
    if args[1] == "prove" {
        fs::write(&args[3], &data).unwrap();
    }
    println!("verified 9x9 Sudoku, {} bytes", data.len());
}
