//! A Sudoku uniqueness AIR for certificates consisting of forced moves.
//! The claimed solution is public. Each move must be forced independently
//! of the still unknown part of that solution.
use super::{Coin, Engine, Hash, Tree, B};
use std::{
    fs,
    io::{self, Read},
};
use winterfell::{
    math::{FieldElement, ToElements},
    AcceptableOptions, Air, AirContext, Assertion, EvaluationFrame, Proof, ProofOptions, Prover,
    TraceInfo, TraceTable, TransitionConstraintDegree as Degree,
};
const ROW: usize = 81;
const COL: usize = 90;
const KIND: usize = 99;
const PULSE: usize = 103;
const WIDTH: usize = 104;
type Cover = [usize; 4];

fn slots(i: usize, d: usize) -> Cover {
    let (r, c) = (i / 9, i % 9);
    [
        i,
        81 + 9 * r + d,
        162 + 9 * c + d,
        243 + 9 * (3 * (r / 3) + c / 3) + d,
    ]
}

#[derive(Clone)]
struct Claim {
    clues: [u8; 81],
    grid: [u8; 81],
    owner: [usize; 324],
    alternatives: Vec<Vec<Cover>>,
    missing: usize,
}
impl Claim {
    fn new(clues: [u8; 81], grid: [u8; 81]) -> Result<Self, String> {
        let mut owner = [81; 324];
        for (i, &digit) in grid.iter().enumerate() {
            if !(1..=9).contains(&digit) || clues[i] != 0 && clues[i] != digit {
                return Err("solution conflicts with the puzzle".into());
            }
            for s in slots(i, digit as usize - 1) {
                if owner[s] != 81 {
                    return Err("solution violates exact cover".into());
                }
                owner[s] = i;
            }
        }
        // Each slot is owned once by the target. A rival placement
        // conflicts with its four owners but is excluded only when at
        // least one such owner has already been forced.
        let mut alternatives = (0..324).map(|_| Vec::with_capacity(8)).collect::<Vec<_>>();
        for (cell, &value) in grid.iter().enumerate() {
            for d in 0..9 {
                if d + 1 == value as usize {
                    continue;
                }
                let rivals = slots(cell, d);
                let blockers = rivals.map(|s| owner[s]);
                for s in rivals {
                    alternatives[s].push(blockers);
                }
            }
        }
        let missing = clues.iter().filter(|&&d| d == 0).count();
        Ok(Self {
            clues,
            grid,
            owner,
            alternatives,
            missing,
        })
    }
    fn len(&self) -> usize {
        (self.missing + 1).next_power_of_two().max(8)
    }
    fn assertions(&self) -> Vec<Assertion<B>> {
        let mut assertions = vec![Assertion::single(PULSE, 0, B::ONE)];
        for (i, &d) in self.clues.iter().enumerate() {
            assertions.push(Assertion::single(
                i,
                0,
                if d == 0 { B::ZERO } else { B::ONE },
            ));
            assertions.push(Assertion::single(i, self.len() - 1, B::ONE));
        }
        assertions
    }
    fn constraints<E: FieldElement + From<B>>(
        &self,
        a: &[E],
        b: &[E],
        mut put: impl FnMut(E, usize),
    ) {
        // Pick exactly one row, column and kind of slot, or no move.
        let mut totals = [E::ZERO; 3];
        for (j, group) in [&a[ROW..COL], &a[COL..KIND], &a[KIND..PULSE]]
            .iter()
            .enumerate()
        {
            for &v in *group {
                put(v * (v - E::ONE), 2);
                totals[j] += v;
            }
        }
        put(totals[0] * (totals[0] - E::ONE), 2);
        put(totals[0] - totals[1], 1);
        put(totals[0] - totals[2], 1);
        let mut remaining = E::ZERO;
        for (i, &d) in self.grid.iter().enumerate() {
            let selected = a[ROW + i / 9] * a[COL + i % 9];
            put(b[i] - a[i] - selected, 2);
            put(b[i] * (b[i] - E::ONE), 2);
            let mut reasons = E::ZERO;
            for (k, s) in slots(i, d as usize - 1).iter().enumerate() {
                let mut allowed = E::ZERO;
                for blocker in &self.alternatives[*s] {
                    let mut possible = E::ONE;
                    for &owner in blocker {
                        possible *= E::ONE - a[owner];
                    }
                    allowed += possible;
                }
                reasons += a[KIND + k] * allowed;
            }
            remaining += selected * reasons;
        }
        // On Boolean states this is an integer from 0 to 8. The selected
        // placement is unavoidable exactly when all its rivals are blocked.
        put(remaining, 7);
    }
    fn trace(&self, steps: &[usize]) -> Result<TraceTable<B>, String> {
        if steps.len() != self.missing {
            return Err("expected one force per blank".into());
        }
        let mut cols = vec![vec![B::ZERO; self.len()]; WIDTH];
        cols[PULSE][0] = B::ONE;
        let mut fixed = self.clues.map(|d| d != 0);
        for i in 0..self.len() {
            for (j, is_fixed) in fixed.iter().enumerate() {
                if *is_fixed {
                    cols[j][i] = B::ONE;
                }
            }
            if let Some(&slot) = steps.get(i) {
                let &cell = self.owner.get(slot).ok_or("invalid slot")?;
                if fixed[cell]
                    || self.alternatives[slot]
                        .iter()
                        .any(|os| os.iter().all(|&j| !fixed[j]))
                {
                    return Err(format!("move {} is not forced", i + 1));
                }
                cols[ROW + cell / 9][i] = B::ONE;
                cols[COL + cell % 9][i] = B::ONE;
                cols[KIND + slot / 81][i] = B::ONE;
                fixed[cell] = true;
            }
        }
        Ok(TraceTable::init(cols))
    }
}
impl ToElements<B> for Claim {
    fn to_elements(&self) -> Vec<B> {
        let mut out = vec![B::new(0x554e49515545)];
        out.extend(
            self.clues
                .iter()
                .chain(self.grid.iter())
                .copied()
                .map(B::from),
        );
        out
    }
}

struct Forced {
    claim: Claim,
    ctx: AirContext<B>,
}

impl Air for Forced {
    type BaseField = B;
    type PublicInputs = Claim;
    fn new(info: TraceInfo, claim: Claim, opts: ProofOptions) -> Self {
        assert_eq!(info, TraceInfo::new(WIDTH, claim.len()));
        let row = [B::ZERO; WIDTH];
        let mut deg = vec![Degree::new(1)];
        claim.constraints(&row, &row, |_, d| deg.push(Degree::new(d + 1)));
        let ctx = AirContext::new(info, deg, claim.assertions().len(), opts);
        Self { claim, ctx }
    }
    fn context(&self) -> &AirContext<B> {
        &self.ctx
    }
    fn get_assertions(&self) -> Vec<Assertion<B>> {
        self.claim.assertions()
    }
    fn evaluate_transition<E: FieldElement + From<B>>(
        &self,
        frame: &EvaluationFrame<E>,
        _: &[E],
        out: &mut [E],
    ) {
        let a = frame.current();
        let b = frame.next();
        out[0] = b[PULSE];
        let s = a[PULSE];
        let z = s * (s - E::ONE);
        let mut i = 1;
        self.claim.constraints(a, b, |v, d| {
            let mut pad = z;
            for _ in 1..d {
                pad *= s;
            }
            out[i] = v + pad;
            i += 1;
        });
    }
}
fn digits(raw: &str) -> Result<[u8; 81], String> {
    let bytes = raw
        .bytes()
        .filter(|c| !c.is_ascii_whitespace())
        .map(|x| {
            if x.is_ascii_digit() {
                Ok(x - b'0')
            } else {
                Err("bad digit")
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    bytes.try_into().map_err(|_| "expected 81 digits".into())
}
pub fn run(args: &[String], opts: ProofOptions) -> Result<(), String> {
    let err = |e: io::Error| e.to_string();
    let clues = digits(&fs::read_to_string(&args[2]).map_err(err)?)?;
    let prove = args[1] == "prove-unique";
    let (claim, bytes) = if prove {
        let mut text = String::new();
        io::stdin().read_to_string(&mut text).map_err(err)?;
        let mut parts = text.split_whitespace();
        if parts.next() != Some("unique") {
            return Err("expected a uniqueness certificate".into());
        }
        let claim = Claim::new(clues, digits(parts.next().ok_or("missing grid")?)?)?;
        let mut steps = Vec::new();
        loop {
            match parts.next() {
                Some("force") => steps.push(
                    parts
                        .next()
                        .and_then(|x| x.parse().ok())
                        .ok_or("bad move")?,
                ),
                Some("done") => break,
                Some("split") => return Err("this AIR requires a branch-free proof".into()),
                _ => return Err("invalid proof step".into()),
            }
        }
        if parts.next().is_some() {
            return Err("extra moves".into());
        }
        let trace = claim.trace(&steps)?;
        let proof = Engine::<Forced> {
            public: claim.clone(),
            opts: opts.clone(),
        }
        .prove(trace)
        .map_err(|e| e.to_string())?;
        (claim, proof.to_bytes())
    } else {
        let data = fs::read(&args[3]).map_err(err)?;
        if data.len() < 145 || data.len() > 16 * 1024 * 1024 {
            return Err("invalid proof length".into());
        }
        let grid = data[..81].try_into().unwrap();
        (Claim::new(clues, grid)?, data[81..].to_vec())
    };
    let proof = std::panic::catch_unwind(|| Proof::from_bytes(&bytes))
        .map_err(|_| "invalid proof encoding")?
        .map_err(|e| e.to_string())?;
    if proof.trace_info() != &TraceInfo::new(WIDTH, claim.len())
        || proof.options() != &opts
        || proof.to_bytes() != bytes
    {
        return Err("unexpected proof parameters".into());
    }
    let grid = claim.grid;
    winterfell::verify::<Forced, Hash, Coin, Tree>(
        proof,
        claim,
        &AcceptableOptions::OptionSet(vec![opts]),
    )
    .map_err(|e| e.to_string())?;
    if prove {
        let mut data = grid.to_vec();
        data.extend_from_slice(&bytes);
        fs::write(&args[3], data).map_err(err)?;
    }
    println!("verified unique solution, {} bytes", bytes.len() + 81);
    Ok(())
}
