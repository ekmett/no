//! Finite control for comparing derivation mass with observed support.
//! This table belongs to the whole walk, independent of checkpoint retention.
use super::{solver, Decoder, Draw, Tape};
use crate::frontend::{Program, Query, Term};
use crate::lf::{Id, Kernel, Node};
use crate::number::{decimal_limbs, Digits, Pool};
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

// Each key owns its typed arguments in a single allocation. Keep the
// pool's limb order for rendering, separate from the mathematical rank.
#[derive(Eq, PartialEq, Ord, PartialOrd)]
enum Part {
    Nat,
    Negative,
    Nonnegative,
    Limb(u32),
}

#[derive(Eq, PartialEq)]
pub(super) struct Key(Box<[Part]>);

fn arguments(parts: &[Part]) -> impl Iterator<Item = &[Part]> {
    parts.chunk_by(|_, b| matches!(b, Part::Limb(_)))
}

impl Ord for Key {
    fn cmp(&self, other: &Self) -> Ordering {
        for (a, b) in arguments(&self.0).zip(arguments(&other.0)) {
            let tag = a[0].cmp(&b[0]);
            if tag != Ordering::Equal {
                return tag;
            }
            // Magnitudes have no leading zero limbs. Compare by length,
            // then from the most significant limb. Negation reverses both.
            let magnitude = a
                .len()
                .cmp(&b.len())
                .then_with(|| a[1..].iter().rev().cmp(b[1..].iter().rev()));
            if magnitude != Ordering::Equal {
                return if matches!(a[0], Part::Negative) {
                    magnitude.reverse()
                } else {
                    magnitude
                };
            }
        }
        // Every shared argument has the same representation length.
        self.0.len().cmp(&other.0.len())
    }
}

impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn append(key: &mut Vec<Part>, pool: &Pool, value: Node) -> Result<(), String> {
    let (tag, n) = match value {
        Node::Num(n) => (Part::Nat, n),
        Node::Integer(n) if pool.negative(n) => (Part::Negative, n),
        Node::Integer(n) => (Part::Nonnegative, n),
        _ => return Err("--draw-answers requires nat or int arguments".into()),
    };
    match pool.digits(n) {
        Digits::Pooled(xs) => key.extend(xs.iter().rev().copied().map(Part::Limb)),
        Digits::Inline(xs) => key.extend(
            xs.into_iter()
                .rev()
                .flat_map(|x| [(x >> 32) as u32, x as u32])
                .skip_while(|&x| x == 0)
                .map(Part::Limb),
        ),
    }
    key.push(tag);
    Ok(())
}

fn read(k: &mut Kernel, goal: Id, key: &mut Vec<Part>) -> Result<(), String> {
    key.clear();
    // The spine visits arguments from right to left. Reverse their limbs
    // too, then restore source order before the LF trial rewinds its pool.
    k.visit_arguments(goal, |pool, value| append(key, pool, value))?;
    key.reverse();
    Ok(())
}

fn render(key: &Key, head: &str, program: &Program) -> String {
    let mut name = String::new();
    write_key(&mut name, &key.0, head, program);
    name
}

fn write_key(name: &mut String, key: &[Part], head: &str, program: &Program) {
    name.push_str(head);
    for (i, arg) in arguments(key).enumerate() {
        let negative = matches!(arg[0], Part::Negative);
        let (open, close) = if program.implicit(head, i) {
            (" {", "}")
        } else if negative {
            (" (", ")")
        } else {
            (" ", "")
        };
        name.push_str(open);
        if negative {
            name.push('-');
        }
        match &arg[1..] {
            [] => name.push('0'),
            [Part::Limb(x)] => write!(name, "{x}").unwrap(),
            limbs => {
                let mut digits = Vec::with_capacity(limbs.len());
                for part in limbs {
                    let Part::Limb(x) = part else { unreachable!() };
                    digits.push(*x);
                }
                name.push_str(&decimal_limbs(digits));
            }
        }
        name.push_str(close);
    }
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

impl Count {
    fn add(&mut self, mass: (u64, usize)) -> Result<(), String> {
        self.paths += 1;
        self.mass.add(mass)
    }
}

#[derive(Default)]
struct Trace {
    failed: Count,
    counts: Vec<Count>,
}

pub(super) struct Table {
    covered: Mass,
    // First occurrence numbers index optional diagnostics and proof text.
    // Only the ordered keys determine answer ranks.
    classes: BTreeMap<Key, usize>,
    trace: Option<Trace>,
    evidence: Option<Vec<String>>,
}

fn checked(k: &mut Kernel, q: &Query, path: &str, key: &mut Vec<Part>) -> Result<usize, String> {
    #[cfg(all(test, feature = "bench"))]
    let _timer = crate::solver::validation();
    crate::lf_parse::measured_numeric(k, q, path, |k, g| read(k, g, key)).map(|((), cost)| cost)
}

// A projected tuple and a checked claim live in different number pools.
// Reuse the same two buffers across the whole deck, comparing full
// typed keys including repeated and implicit arguments.
#[derive(Default)]
struct Readback {
    key: Vec<Part>,
    expected: Vec<Part>,
}

impl Readback {
    fn check(
        &mut self,
        k: &mut Kernel,
        q: &Query,
        p: &Pool,
        path: &str,
        expected: &[Node],
    ) -> Result<usize, String> {
        let cost = checked(k, q, path, &mut self.key)?;
        self.expected.clear();
        for &x in expected.iter().rev() {
            append(&mut self.expected, p, x)?;
        }
        if !self.key.iter().eq(self.expected.iter().rev()) {
            return Err("checked answer disagrees with its projected key".into());
        }
        Ok(cost)
    }
}

pub(super) enum First {
    Key(Key),
    Proof(String),
}

pub(super) fn projected(
    k: &mut Kernel,
    q: &Query,
    p: &Pool,
    path: String,
    expected: &[Node],
    proof: bool,
) -> Result<(First, usize), String> {
    let mut read = Readback::default();
    let cost = read.check(k, q, p, &path, expected)?;
    let result = if proof {
        First::Proof(path)
    } else {
        First::Key(Key(read.key.into_boxed_slice()))
    };
    Ok((result, cost))
}

impl First {
    pub(super) fn output(self, q: &Query, program: &Program) -> Result<String, String> {
        match self {
            Self::Proof(claim) => Ok(claim),
            Self::Key(key) => {
                let Term::Call(head, _) = &q.nodes[q.root] else {
                    return Err("expected a predicate".into());
                };
                Ok(format!("{}\n", render(&key, head, program)))
            }
        }
    }
}

// Replay each full private completion before retaining its displayed
// text. Nothing escapes unless the entire permutation succeeds.
pub(super) fn all(
    k: &mut Kernel,
    q: &Query,
    program: &Program,
    p: &mut Pool,
    seed: u64,
    size: usize,
    mut row: impl FnMut(&mut Pool, usize, &mut Vec<Node>) -> Result<String, String>,
) -> Result<Option<String>, String> {
    let Term::Call(head, _) = &q.nodes[q.root] else {
        return Err("expected a predicate".into());
    };
    let mut out = String::new();
    let mut read = Readback::default();
    let mut expected = Vec::new();
    let mut swaps = HashMap::new();
    let mut left = size;
    for (_, slot) in slots(size, Tape::new(), Draw(seed)) {
        let i = remove_rank(&mut left, &mut swaps, slot);
        let mark = p.mark();
        let result = row(p, i, &mut expected).map(|claim| read.check(k, q, p, &claim, &expected));
        p.rewind(mark);
        let Ok(checked) = result else { return Ok(None) };
        checked?;
        write_key(&mut out, &read.key, head, program);
        out.push('\n');
    }
    Ok(Some(out))
}

impl Table {
    pub(super) fn new(proof: bool, log: bool) -> Self {
        // The range comparison can retain the single-proof payloads
        // alongside an ordinary all-answers walk.
        #[cfg(all(test, feature = "bench"))]
        let proof = proof || super::range_law::retaining();
        Self {
            covered: Mass::default(),
            classes: BTreeMap::new(),
            trace: log.then(Trace::default),
            evidence: proof.then(Vec::new),
        }
    }

    fn insert(&mut self, k: &mut Kernel, q: &Query, path: &str) -> Result<usize, String> {
        let mut parts = Vec::new();
        checked(k, q, path, &mut parts)?;
        let key = Key(parts.into_boxed_slice());
        let next = self.classes.len();
        let index = *self.classes.entry(key).or_insert_with(|| {
            if let Some(evidence) = &mut self.evidence {
                evidence.push(path.to_owned());
            }
            if let Some(trace) = &mut self.trace {
                trace.counts.push(Count::default());
            }
            next
        });
        Ok(index)
    }

    // No path masses are requested. Only exhaustion of the solver stack
    // authorizes the draw, even for a single answer or an empty table.
    pub(super) fn exhaust(
        mut self,
        k: &mut Kernel,
        q: &Query,
        program: &Program,
        pool: &mut crate::number::Pool,
        mut budget: usize,
        seed: u64,
    ) -> Result<Option<String>, String> {
        solver::solve(
            program,
            q,
            pool,
            false,
            solver::Output::Census(k, &mut |k, path| self.insert(k, q, path).map(|_| ())),
            &mut budget,
        )?;
        self.emit(seed, q, program)
    }

    pub(super) fn observe(
        &mut self,
        d: &Decoder,
        k: &mut Kernel,
        q: &Query,
        path: &str,
    ) -> Result<(), String> {
        if d.pending != 0 || d.too_wide || path == "budget_exhausted\n" {
            return Ok(()); // The scheduler still owns this interval.
        }
        let mass = d.range.as_ref().unwrap().mass();
        match path {
            "unresolved\n" => return Err("unresolved branch in answer enumeration".into()),
            "no_answer\n" => {
                if let Some(trace) = &mut self.trace {
                    trace.failed.add(mass)?;
                }
            }
            _ => {
                let index = self.insert(k, q, path)?;
                if let Some(trace) = &mut self.trace {
                    trace.counts[index].add(mass)?;
                }
            }
        }
        self.covered.add(mass)
    }

    pub(super) fn draw(
        self,
        seed: u64,
        q: &Query,
        program: &Program,
    ) -> Result<Option<String>, String> {
        if !self.covered.is_one() {
            return Err("incomplete path coverage".into());
        }
        self.emit(seed, q, program)
    }

    fn emit(self, seed: u64, q: &Query, program: &Program) -> Result<Option<String>, String> {
        let Term::Call(head, _) = &q.nodes[q.root] else {
            return Err("expected a predicate".into());
        };
        let n = self.classes.len();
        let log = self.trace.is_some();
        if let Some(trace) = self.trace {
            eprintln!(
                "support={n} failed={} failed_mass={}",
                trace.failed.paths,
                trace.failed.mass.binary()
            );
            for (key, &index) in &self.classes {
                let count = &trace.counts[index];
                eprintln!(
                    "class paths={} mass={} {}",
                    count.paths,
                    count.mass.binary(),
                    render(key, head, program)
                );
            }
        }
        if n == 0 {
            return Ok(None);
        }
        let mut out = String::new();
        let mut emit = |n: usize, key: &Key| {
            let name = render(key, head, program);
            if log {
                eprintln!("probability=1/{n} {name}");
            }
            out.push_str(&name);
            out.push('\n');
        };
        let mut tape = Tape::new();
        let mut rng = Draw(seed);
        if !q.all {
            // The same first rank as permutation(), without a second
            // collection of all keys. Coverage is already complete.
            let rank = tape.below(n, &mut rng);
            let (key, index) = self.classes.into_iter().nth(rank).unwrap();
            #[cfg(all(test, feature = "bench"))]
            super::range_law::selected(seed, n, rank, index, &tape);
            if log || self.evidence.is_none() {
                emit(n, &key);
            }
            if let Some(mut evidence) = self.evidence {
                return Ok(Some(evidence.swap_remove(index)));
            }
        } else {
            #[cfg(all(test, feature = "bench"))]
            if let Some(saved) = self.evidence {
                super::range_law::retained(
                    self.classes
                        .iter()
                        .map(|(k, &i)| (render(k, head, program), i)),
                    saved,
                );
            }
            for (left, key) in permutation(self.classes.into_keys().collect(), tape, rng) {
                emit(left, &key);
            }
        }
        Ok(Some(out))
    }
}

// The implicit initial vector is [0, ..., n-1]. Only the selected
// slot can acquire a new mapping when the last rank moves into it.
pub(crate) fn remove_rank(
    left: &mut usize,
    swaps: &mut HashMap<usize, usize>,
    slot: usize,
) -> usize {
    *left -= 1;
    let rank = swaps.remove(&slot).unwrap_or(slot);
    if slot != *left {
        let tail = swaps.remove(left).unwrap_or(*left);
        swaps.insert(slot, tail);
    }
    rank
}

// Use one tape for the entire permutation. A permutation never
// restarts, so the consumed prefix can be discarded while preserving
// any unconsumed bits and the suffix of the current random word.
fn slots(count: usize, mut tape: Tape, mut rng: Draw) -> impl Iterator<Item = (usize, usize)> {
    (1..=count).rev().map(move |n| {
        let slot = tape.below(n, &mut rng);
        #[cfg(all(test, feature = "bench"))]
        super::range_law::step(n, slot, &tape);
        if tape.used == tape.bits.len() {
            tape.bits.clear();
            tape.used = 0;
        }
        (n, slot)
    })
}

// Each step chooses one of n live keys with probability 1/n under
// independent fair bits. swap_remove leaves every other key exactly once.
fn permutation<T>(mut live: Vec<T>, tape: Tape, rng: Draw) -> impl Iterator<Item = (usize, T)> {
    slots(live.len(), tape, rng).map(move |(n, slot)| (n, live.swap_remove(slot)))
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

#[test]
fn ranks_match_dense_permutation() {
    for size in [0, 1, 3, 17, 129, 257] {
        for seed in [0, 1, 73, u64::MAX] {
            let mut tape = Tape::new();
            let mut draw = Draw(seed);
            let mut dense = (0..size).collect::<Vec<_>>();
            let mut left = size;
            let mut swaps = HashMap::new();
            for (n, slot) in slots(size, Tape::new(), Draw(seed)) {
                assert_eq!(n, dense.len());
                assert_eq!(slot, tape.below(n, &mut draw));
                assert_eq!(
                    remove_rank(&mut left, &mut swaps, slot),
                    dense.swap_remove(slot)
                );
            }
            assert!(dense.is_empty() && swaps.is_empty());
        }
    }
}

#[test]
fn late_replay_failure() {
    let mut k = Kernel::new(1_000_000);
    let mut parser = crate::discovery::parser(
        "p : int -> int -> type\n\
        c : pi (0 x h : int).
          lt -3 x -> lt x 3 -> lt -2 h -> lt h 2 -> p x x\n\
        %query all p X X",
    )
    .unwrap();
    parser.run(&mut k, false).unwrap();
    let program = parser.into_program().0;
    let q = &program.queries[0];
    let mut p = k.pool().clone();
    let solver::Census::Ranked(mut plan) =
        solver::census_plan(&program, q, &mut p, false, Some((&k, 1000)))
    else {
        panic!("expected complete ranks")
    };
    assert_eq!(plan.size(), 5);
    for refusal in [true, false] {
        let mut calls = 0;
        let out = all(
            &mut k,
            q,
            &program,
            &mut p,
            19,
            plan.size(),
            |p, i, expected| {
                calls += 1;
                let (claim, _) = plan.row(&program, q, p, i, expected)?;
                assert!(matches!(
                    expected.as_slice(),
                    [Node::Integer(_), Node::Integer(_)]
                ));
                if calls == plan.size() {
                    if refusal {
                        return Err("incomplete projection".into());
                    }
                    expected.pop();
                }
                Ok(claim)
            },
        );
        assert_eq!(calls, plan.size());
        if refusal {
            assert_eq!(out, Ok(None));
        } else {
            assert_eq!(
                out.unwrap_err(),
                "checked answer disagrees with its projected key"
            );
        }
    }
}

// Replay the actual generator words in Lean. No particular word or
// seed is part of the agreement, only the way the tape consumes bits.
#[cfg(all(test, feature = "bench"))]
#[test]
#[ignore = "compare finite bit tapes with Lean"]
fn bit_tape() -> std::io::Result<()> {
    use std::fmt::Write as _;
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    let mut input = String::new();
    let mut expected = String::new();
    for (count, cache, used, word, left) in [
        (0, "", 0, 0, 0),
        (1, "010", 1, 5, 3),
        (3, "11111010", 0, 0, 0), // two rejections, one bit left
        (5, "0011", 2, 0b11, 2),
        (33, "10", 2, u64::MAX, 63),
        (129, "", 0, 0, 0),
    ] {
        let tape = || Tape {
            bits: cache.bytes().map(|b| b == b'1').collect(),
            used,
            word,
            left,
        };
        let mut retained = tape();
        let seed = word ^ count as u64;
        let mut actual = Draw(seed);
        for (n, slot) in slots(count, tape(), Draw(seed)) {
            let before = retained.used;
            assert_eq!(slot, retained.below(n, &mut actual));
            writeln!(
                expected,
                "{n} {slot} {} {} {} {}",
                retained.used - before,
                retained.bits.len() - retained.used,
                retained.word,
                retained.left,
            )
            .unwrap();
        }
        let supplied = (retained.used - used).saturating_sub(cache.len() - used + left as usize);
        write!(input, "{count} {used} {word} {left} b{cache}").unwrap();
        let mut source = Draw(seed);
        for _ in 0..supplied.div_ceil(64) {
            write!(input, " {}", source.word()).unwrap();
        }
        assert_eq!(source.0, actual.0);
        input.push('\n');
    }
    let mut lean = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "TapeCases.lean",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    lean.stdin.take().unwrap().write_all(input.as_bytes())?;
    let reply = lean.wait_with_output()?;
    assert!(reply.status.success());
    assert_eq!(String::from_utf8(reply.stdout).unwrap(), expected);
    Ok(())
}
