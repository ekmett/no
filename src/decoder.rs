//! An address is a finite prefix of a number in [0,1). Decode a choice
//! only if the entire dyadic prefix lies inside a single child. Each path
//! occupies [left/scale, (left+1)/scale), where scale is a product of arities.
use crate::frontend::{Program, Query};
use crate::number::{one, zero, Pool, Word};
use crate::solver;
use std::collections::{HashMap, VecDeque};

pub enum Walk {
    Address(String),
    Tree(usize),
}

pub struct Decoder {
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
    pub fn new(prefix: &str) -> Result<Self, String> {
        if !prefix.bytes().all(|b| matches!(b, b'0' | b'1')) {
            return Err("expected a binary prefix".to_string());
        }
        Ok(Self {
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

    pub fn select(&mut self, n: usize, p: &mut Pool) -> Option<usize> {
        if n == 1 {
            return Some(0);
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
                self.path.push((n, i));
                return Some(i);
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
        let mut end = self.left;
        p.add(&mut end, one());
        let n = p.show(self.scale);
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
    match mode {
        Walk::Address(s) => {
            let mut d = Decoder::new(if s == "-" { "" } else { s })?;
            let result = probe(&mut d, p, &mut budget)?;
            if let Some(prefix) = certificate {
                if result.starts_with(prefix) {
                    return Ok(result);
                }
                return Err(d.report(p, &result).trim().to_string());
            }
            Ok(d.report(p, &result))
        }
        Walk::Tree(limit) => {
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
                let mut d = Decoder::new(&prefix)?;
                let answer = probe(&mut d, p, &mut left)?;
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
