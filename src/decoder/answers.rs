//! Finite control for comparing derivation mass with observed support.
//! This table belongs to the whole walk, independent of checkpoint retention.
use super::{Decoder, Draw, Tape, Walk};
use crate::frontend::{Program, Query};
use crate::lf::{Id, Kernel, Node};
use crate::number::Digits;
use std::collections::BTreeMap;

// Structural order suffices for a reproducible rank. Copy actual magnitudes
// before the LF trial rewinds its private integer pool.
#[derive(Eq, PartialEq, Ord, PartialOrd)]
enum Scalar {
    Nat(Vec<u32>),
    Int(bool, Vec<u32>),
}

fn read(k: &mut Kernel, mut goal: Id, program: &Program) -> Result<(Vec<Scalar>, String), String> {
    let mut args = Vec::new();
    while let Node::App(f, x) = k.node(goal) {
        let v = k.whnf(x)?;
        args.push(match k.node(v) {
            Node::Num(n) => (false, n),
            Node::Integer(n) => (true, n),
            _ => return Err("--draw-answers requires nat or int arguments".into()),
        });
        goal = f;
    }
    let head = k.spelling(goal).ok_or("expected a predicate")?;
    let mut name = head.to_owned();
    let p = k.pool();
    let mut key = Vec::with_capacity(args.len());
    for (i, (signed, n)) in args.into_iter().rev().enumerate() {
        let limbs = match p.digits(n) {
            Digits::Pooled(xs) => xs.to_vec(),
            Digits::Inline(xs) => {
                let mut v: Vec<_> = xs
                    .into_iter()
                    .flat_map(|x| [x as u32, (x >> 32) as u32])
                    .collect();
                while v.last() == Some(&0) {
                    v.pop();
                }
                v
            }
        };
        key.push(if signed {
            Scalar::Int(p.negative(n), limbs)
        } else {
            Scalar::Nat(limbs)
        });
        name.push(' ');
        if program.implicit(head, i) {
            name.push_str(&format!("{{{}}}", p.show(n)));
        } else if p.negative(n) {
            name.push_str(&format!("({})", p.show(n)));
        } else {
            name.push_str(&p.show(n));
        }
    }
    Ok((key, name))
}

// Entry i has weight 2^-i. Paths may be much narrower than f64 or u64.
#[derive(Default)]
struct Mass(Vec<u8>);

impl Mass {
    fn is_one(&self) -> bool {
        matches!(self.0.split_first(), Some((1, rest)) if rest.iter().all(|&v| v == 0))
    }

    fn add(&mut self, (mut width, depth): (u64, usize)) -> Result<(), String> {
        if self.0.len() <= depth {
            self.0.resize(depth + 1, 0);
        }
        for digit in self.0[..=depth].iter_mut().rev() {
            width += u64::from(*digit);
            *digit = (width & 1) as u8;
            width >>= 1;
            if width == 0 {
                return Ok(());
            }
        }
        Err("path mass overflow".into())
    }

    fn binary(&self) -> String {
        match self.0.iter().rposition(|&bit| bit == 1) {
            None => "0b0".into(),
            Some(0) => "0b1".into(),
            Some(i) => {
                let bits: String = self.0[1..=i].iter().map(|v| char::from(b'0' + v)).collect();
                format!("0b{}.{bits}", self.0[0])
            }
        }
    }
}

#[derive(Default)]
struct Count {
    paths: usize,
    mass: Mass,
}

struct Class {
    count: Count,
    answer: String,
    evidence: Option<String>,
}

#[derive(Default)]
pub(super) struct Table {
    covered: Mass,
    failed: Count,
    classes: BTreeMap<Vec<Scalar>, Class>,
}

impl Table {
    pub(super) fn observe(
        &mut self,
        d: &Decoder,
        k: &mut Kernel,
        q: &Query,
        program: &Program,
        path: &str,
        proof: bool,
    ) -> Result<(), String> {
        if d.pending != 0 || d.too_wide || path == "budget_exhausted\n" {
            return Ok(()); // The scheduler still owns this interval.
        }
        let count = match path {
            "unresolved\n" => return Err("unresolved branch in answer enumeration".into()),
            "no_answer\n" => &mut self.failed,
            _ => {
                let (key, answer) =
                    crate::lf_parse::read_answer(k, q, path, |k, goal| read(k, goal, program))?;
                let class = self.classes.entry(key).or_insert_with(|| Class {
                    count: Count::default(),
                    answer,
                    evidence: proof.then(|| path.to_owned()),
                });
                &mut class.count
            }
        };
        let mass = d.range.as_ref().unwrap().mass();
        count.paths += 1;
        count.mass.add(mass)?;
        self.covered.add(mass)
    }

    pub(super) fn draw(self, mode: &Walk, all: bool) -> Result<String, String> {
        if !self.covered.is_one() {
            return Err("incomplete path coverage".into());
        }
        let live: Vec<_> = self.classes.into_values().collect();
        if mode.log {
            eprintln!(
                "support={} failed={} failed_mass={}",
                live.len(),
                self.failed.paths,
                self.failed.mass.binary()
            );
            for class in &live {
                eprintln!(
                    "class paths={} mass={} {}",
                    class.count.paths,
                    class.count.mass.binary(),
                    class.answer
                );
            }
        }
        if live.is_empty() {
            return Ok("no_answer\n".into());
        }
        let mut out = String::new();
        for (n, class) in permutation(live, Tape::new(), Draw(mode.seed)) {
            if mode.log {
                eprintln!("probability=1/{n} {}", class.answer);
            }
            if let Some(proof) = class.evidence {
                return Ok(proof);
            }
            out.push_str(&class.answer);
            out.push('\n');
            if !all {
                break;
            }
        }
        Ok(out)
    }
}

// Each step chooses one of n live keys with probability 1/n under
// independent fair bits. swap_remove leaves every other key exactly once.
fn permutation<T>(
    mut live: Vec<T>,
    mut tape: Tape,
    mut rng: Draw,
) -> impl Iterator<Item = (usize, T)> {
    std::iter::from_fn(move || {
        let n = live.len();
        (n != 0).then(|| (n, live.swap_remove(tape.below(n, &mut rng))))
    })
}

#[test]
fn three_keys_six_equiprobable_orders() {
    // The first choice accepts three of four two-bit blocks. Rejection
    // repeats the same experiment. The next bit orders the remaining pair.
    for rejected in 0..=2 {
        let mut orders = std::collections::BTreeSet::new();
        for i in 0..6 {
            let mut tape = Tape::new();
            tape.bits = vec![true; 2 * rejected];
            tape.bits.extend([i & 4 != 0, i & 2 != 0, i & 1 != 0]);
            let order = permutation(vec![0, 1, 2], tape, Draw(0))
                .map(|(_, key)| key)
                .collect::<Vec<_>>();
            assert!(orders.insert(order));
        }
    }
}
