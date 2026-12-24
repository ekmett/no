//! An address is a finite prefix of a number in [0,1). Decode a choice
//! only if the entire dyadic prefix lies inside a single child. Uniform
//! paths can use exact rationals. Weighted paths use a 32-bit range coder.
use crate::frontend::{Program, Query};
use crate::number::{one, zero, Pool, Word};
use crate::solver;
use std::collections::{HashMap, VecDeque};

pub struct Walk {
    pub mode: Mode,
    pub finite: bool,
    pub weights: HashMap<String, u32>,
    pub seed: u64,
}
pub enum Mode {
    Luby(usize),
    Address(String),
    Tree(usize),
}

// SplitMix64 supplies reproducible search bits. No cryptographic use.
struct Draw(u64);
impl Draw {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
}

pub struct Decoder {
    range: Option<crate::range::Range>,
    weights: HashMap<String, u32>,
    random: Option<Draw>,
    too_wide: bool,
    history: Vec<Branch>,
    cursor: Option<usize>,
    bits: Vec<u8>,
    used: usize,
    left: Word,
    scale: Word,
    // The residual dyadic window is [lo/den, (lo+scale)/den).
    lo: Word,
    den: Word,
    path: Vec<(usize, usize)>,
    pub pending: usize,
}

impl Decoder {
    fn new(prefix: &str, walk: &Walk) -> Result<Self, String> {
        if !prefix.bytes().all(|b| matches!(b, b'0' | b'1')) {
            return Err("expected a binary prefix".to_string());
        }
        Ok(Self {
            range: walk.finite.then(crate::range::Range::new),
            weights: walk.weights.clone(),
            random: None,
            too_wide: false,
            history: Vec::new(),
            cursor: None,
            bits: prefix.as_bytes().to_vec(),
            used: 0,
            left: zero(),
            scale: one(),
            lo: zero(),
            den: one(),
            path: Vec::new(),
            pending: 0,
        })
    }

    // Preserve the original distribution and choice numbers. A decoded
    // edge into an exhausted subtree stops the probe at that edge.
    fn descend(&mut self, n: usize, i: usize) -> Option<usize> {
        self.path.push((n, i));
        if let Some(parent) = self.cursor {
            self.cursor = self.history[parent].children.get(&i).copied();
            if self.cursor.is_some_and(|j| self.history[j].done) {
                self.pending = n;
                return None;
            }
        }
        Some(i)
    }

    pub fn select(
        &mut self,
        n: usize,
        p: &mut Pool,
        label: impl Fn(usize) -> String,
    ) -> Option<usize> {
        if n == 1 {
            return Some(0);
        }
        if let Some(range) = &mut self.range {
            if n > 1 << 30 {
                self.too_wide = true;
                return None;
            }
            let mut w = Vec::new();
            if !self.weights.is_empty() {
                for i in 0..n {
                    w.push(*self.weights.get(&label(i)).unwrap_or(&1));
                }
            }
            let choice = range.select(n, &w, || {
                if self.used == self.bits.len() {
                    let x = self.random.as_mut()?.word();
                    for j in (0..64).rev() {
                        self.bits.push(if x & (1 << j) == 0 { b'0' } else { b'1' });
                    }
                }
                let one = self.bits[self.used] == b'1';
                self.used += 1;
                Some(one)
            });
            if let Some(i) = choice {
                return self.descend(n, i);
            }
            self.pending = n;
            return None;
        }
        let radix = Word::small(n);
        let mut width = self.scale;
        p.mul(&mut width, radix);
        loop {
            let mut y = self.lo;
            p.mul(&mut y, radix);
            let (child, start) = p.divide(y, self.den)?;
            let mut end = start;
            p.add(&mut end, width);
            if !p.less(self.den, end) {
                let i = child.index_value()?;
                self.lo = start;
                p.mul(&mut self.left, radix);
                p.add(&mut self.left, child);
                self.scale = width;
                return self.descend(n, i);
            }
            if self.used == self.bits.len() {
                self.pending = n;
                return None;
            }
            p.mul(&mut self.lo, Word::small(2));
            if self.bits[self.used] == b'1' {
                p.add(&mut self.lo, self.scale);
            }
            p.mul(&mut self.den, Word::small(2));
            self.used += 1;
        }
    }
    fn report(&self, p: &mut Pool, answer: &str) -> String {
        let prefix = if self.used == 0 {
            "-".to_string()
        } else {
            String::from_utf8(self.bits[..self.used].to_vec()).unwrap()
        };
        let detail = if self.pending > 0 {
            format!("need_bit {}", self.pending)
        } else {
            answer.trim().to_string()
        };
        if let Some(range) = &self.range {
            return format!(
                "{} [{}, {}) {}\n",
                prefix,
                range.endpoint(&self.bits, false),
                range.endpoint(&self.bits, true),
                detail
            );
        }
        let mut end = self.left;
        p.add(&mut end, one());
        let n = p.show(self.scale);
        format!(
            "{} [{}/{}, {}/{}) {}\n",
            prefix,
            p.show(self.left),
            n,
            p.show(end),
            n,
            detail
        )
    }
}

// Reluctant doubling, 1 1 2 1 1 2 4 ...
struct Luby {
    u: usize,
    v: usize,
}
impl Luby {
    fn new() -> Self {
        Self { u: 1, v: 1 }
    }
    fn next(&mut self) -> usize {
        let out = self.v;
        if self.u & self.u.wrapping_neg() == self.v {
            self.u += 1;
            self.v = 1;
        } else {
            self.v *= 2;
        }
        out
    }
}

#[derive(Default)]
struct Branch {
    arity: usize,
    children: HashMap<usize, usize>,
    finished: usize,
    done: bool,
}
// Several disjoint dyadic prefixes may decode to the same derivation.
// Keep a trie of semantic choices. Close a parent once every child closes.
fn visit(nodes: &mut Vec<Branch>, path: &[(usize, usize)], terminal: bool) -> Result<bool, String> {
    let mut i = 0;
    let mut route = Vec::new();
    for &(arity, child) in path {
        if nodes[i].done {
            return Ok(false);
        }
        if nodes[i].arity != 0 && nodes[i].arity != arity {
            return Err("choice order changed during replay".to_string());
        }
        nodes[i].arity = arity;
        route.push(i);
        let fresh = nodes.len();
        let j = *nodes[i].children.entry(child).or_insert(fresh);
        if j == fresh {
            nodes.push(Branch::default());
        }
        i = j;
    }
    if nodes[i].done {
        return Ok(false);
    }
    if terminal {
        nodes[i].done = true;
        while let Some(j) = route.pop() {
            nodes[j].finished += 1;
            if nodes[j].finished < nodes[j].arity {
                break;
            }
            nodes[j].done = true;
        }
    }
    Ok(true)
}

pub fn walk(
    mode: &Walk,
    program: &Program,
    q: &Query,
    p: &mut Pool,
    budget: usize,
    proof: bool,
) -> Result<String, String> {
    if proof && q.all {
        return Err("bit proof expects a single-answer query".to_string());
    }
    explore(
        mode,
        p,
        budget,
        q.all,
        proof.then_some("%check "),
        |d, p, left| solver::probe(program, q, p, d, left, proof),
    )
}

// Only decoded semantic choices are shared across restarts. Both LF
// synthesis and relational search supply a single path interpreter.
pub fn explore(
    mode: &Walk,
    p: &mut Pool,
    mut budget: usize,
    all: bool,
    certificate: Option<&str>,
    mut probe: impl FnMut(&mut Decoder, &mut Pool, &mut usize) -> Result<String, String>,
) -> Result<String, String> {
    let mut checked = |d: &mut Decoder, p: &mut Pool, left: &mut usize| {
        let result = probe(d, p, left)?;
        if d.too_wide {
            return Err("range decoder supports up to 2^30 choices".to_string());
        }
        Ok(result)
    };
    match &mode.mode {
        Mode::Address(s) => {
            let mut d = Decoder::new(if s == "-" { "" } else { s }, mode)?;
            let result = checked(&mut d, p, &mut budget)?;
            if let Some(prefix) = certificate {
                if result.starts_with(prefix) {
                    return Ok(result);
                }
                return Err(d.report(p, &result).trim().to_string());
            }
            Ok(d.report(p, &result))
        }
        Mode::Luby(unit) => {
            let mut seeds = Draw(mode.seed);
            let mut step = Luby::new();
            let mut nodes = vec![Branch::default()];
            let mut out = String::new();
            while budget != 0 {
                let cutoff = unit.saturating_mul(step.next()).min(budget);
                let mut left = cutoff;
                let mut d = Decoder::new("", mode)?;
                d.random = Some(Draw(seeds.word()));
                d.history = std::mem::take(&mut nodes);
                d.cursor = Some(0);
                let answer = checked(&mut d, p, &mut left)?;
                nodes = std::mem::take(&mut d.history);
                budget -= (cutoff - left).max(1);
                if answer == "budget_exhausted\n" {
                    if left != 0 {
                        out.push_str("resource_limit\n");
                        return Ok(out);
                    }
                    continue;
                }
                if visit(&mut nodes, &d.path, true)? && answer != "no_answer\n" {
                    if certificate.is_some_and(|prefix| answer.starts_with(prefix)) {
                        return Ok(answer);
                    }
                    out.push_str(&d.report(p, &answer));
                    if !all && answer != "unresolved\n" {
                        return Ok(out);
                    }
                }
                if nodes[0].done {
                    if out.is_empty() {
                        out.push_str("no_answer\n");
                    }
                    return Ok(out);
                }
            }
            out.push_str("budget_exhausted\n");
            Ok(out)
        }
        Mode::Tree(limit) => {
            // Restart using just the prefix. Solver state is private to a
            // probe. Grow the quantum for long deterministic stretches.
            let mut todo = VecDeque::new();
            todo.push_back((String::new(), 256usize));
            let mut nodes = vec![Branch::default()];
            let mut out = String::new();
            let mut incomplete = false;
            while let Some((prefix, quantum)) = todo.pop_front() {
                if nodes[0].done {
                    break;
                }
                if budget == 0 {
                    out.push_str("budget_exhausted\n");
                    return Ok(out);
                }
                let fuel = quantum.min(budget);
                let mut left = fuel;
                let mut d = Decoder::new(&prefix, mode)?;
                d.history = std::mem::take(&mut nodes);
                d.cursor = Some(0);
                let answer = checked(&mut d, p, &mut left)?;
                nodes = std::mem::take(&mut d.history);
                budget -= fuel - left;
                let timeout = answer == "budget_exhausted\n";
                let terminal = d.pending == 0 && !timeout;
                if !visit(&mut nodes, &d.path, terminal)? {
                    continue;
                }
                if timeout {
                    if left != 0 {
                        out.push_str("resource_limit\n");
                        return Ok(out);
                    }
                    todo.push_back((prefix, quantum.saturating_mul(2)));
                } else if terminal {
                    if certificate.is_some_and(|prefix| answer.starts_with(prefix)) {
                        return Ok(answer);
                    }
                    if answer == "unresolved\n" {
                        incomplete = true;
                    }
                    if answer != "no_answer\n" {
                        out.push_str(&d.report(p, &answer));
                        if !all && answer != "unresolved\n" {
                            return Ok(out);
                        }
                    }
                } else if prefix.len() < *limit {
                    todo.push_back((format!("{}0", prefix), quantum));
                    todo.push_back((format!("{}1", prefix), quantum));
                }
            }
            if !nodes[0].done {
                out.push_str("depth_exhausted\n");
            } else if incomplete {
                out.push_str("unresolved\n");
            } else if out.is_empty() {
                out.push_str("no_answer\n");
            }
            Ok(out)
        }
    }
}
