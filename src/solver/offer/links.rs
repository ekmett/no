//! Extra arithmetic proposals for direct comparisons. Named LF proofs
//! can establish a comparison independently of the order on integers.
//! No existing proposal, including any earlier literal, can be removed.
use super::*;
use crate::number::one;
use std::collections::HashSet;

#[derive(Default)]
struct Vertex {
    domain: Domain,
    holes: HashSet<Word>,
    outgoing: Vec<usize>,
    incoming: usize,
    linked: bool,
}

pub(super) struct Window {
    pub bounds: (Option<Word>, Option<Word>),
    pub exclusions: Vec<Word>,
}

// Each endpoint is advanced once per excluded value at most. The
// pool interns big words, so membership uses the same signed equality.
impl Vertex {
    fn adjust(&mut self, k: &mut Kernel, p: &mut Pool, low: bool) -> Result<(), String> {
        let (lo, hi) = self.domain.limits();
        let Some(mut n) = (if low { lo } else { hi }) else {
            return Ok(());
        };
        if !self.holes.contains(&n) {
            return Ok(());
        }
        while self.holes.contains(&n) {
            charge(k, p, n)?;
            if low {
                p.add(&mut n, one());
            } else {
                p.sub(&mut n, one());
            }
        }
        if low {
            self.domain.lower(p, n);
        } else {
            self.domain.upper(p, n);
        }
        Ok(())
    }
}

fn charge(k: &mut Kernel, p: &Pool, n: Word) -> Result<(), String> {
    k.charge(width_of(p, n));
    k.check_budget()
}

pub(super) fn project(
    k: &mut Kernel,
    pool: &mut Pool,
    rows: &mut [(Id, Vec<ScalarTest>)],
) -> Result<Vec<Option<Window>>, String> {
    // Reserve traversal and sparse adjacency storage before building
    // them. Each strict edge is visited once in each direction.
    let size = rows
        .iter()
        .fold(rows.len(), |n, (_, xs)| n.saturating_add(xs.len()));
    k.charge(size.saturating_mul(6));
    k.check_budget()?;
    let mut nodes: Vec<_> = (0..rows.len()).map(|_| Vertex::default()).collect();
    let mut unequal = Vec::new();
    for (i, (ty, tests)) in rows.iter_mut().enumerate() {
        let vertex = &mut nodes[i];
        if *ty == crate::lf::NAT {
            vertex.domain.lower(pool, zero());
        } else {
            vertex.domain.signed();
        }
        let mut w = 1;
        for test in tests.iter_mut() {
            match test {
                LessThan(j) => vertex.outgoing.push(*j),
                Apart(j) => unequal.push((i, *j)),
                Above(n) | Below(n) | Different(n) | Equal(n) => {
                    *n = copy(k, pool, None, &mut w, *n)?;
                    let value = *n;
                    if !impose(&mut vertex.domain, pool, *test, value) {
                        vertex.holes.insert(value);
                    }
                }
            }
        }
        tests.retain(|t| !matches!(t, LessThan(_) | Apart(_)));
    }
    // A grounded singleton can contribute one exclusion to its peer.
    // Snapshot first, so disequalities never trigger iterative closure.
    let mut extra = vec![Vec::new(); nodes.len()];
    for (a, b) in unequal {
        for (i, j) in [(a, b), (b, a)] {
            if let Some((lo, hi)) = nodes[i].domain.endpoints() {
                if lo == hi && !nodes[i].holes.contains(&lo) {
                    extra[j].push(lo);
                    nodes[j].linked = true;
                }
            }
        }
    }
    for i in 0..nodes.len() {
        nodes[i].holes.extend(&extra[i]);
        for m in 0..nodes[i].outgoing.len() {
            let j = nodes[i].outgoing[m];
            nodes[i].linked = true;
            nodes[j].linked = true;
            nodes[j].incoming += 1;
        }
    }
    // Forward: x<y gives y.low >= x.low+1. A cycle has no arithmetic
    // solution. Leave its blocked vertices at their original offers.
    let mut order: Vec<_> = (0..nodes.len())
        .filter(|&i| nodes[i].linked && nodes[i].incoming == 0)
        .collect();
    let mut pos = 0;
    while pos < order.len() {
        let i = order[pos];
        pos += 1;
        nodes[i].adjust(k, pool, true)?;
        let low = nodes[i].domain.limits().0;
        for m in 0..nodes[i].outgoing.len() {
            let j = nodes[i].outgoing[m];
            if let Some(lo) = low {
                charge(k, pool, lo)?;
                nodes[j].domain.compare(pool, "<", true, lo);
            }
            nodes[j].incoming -= 1;
            if nodes[j].incoming == 0 {
                order.push(j);
            }
        }
    }
    // Reverse: x.high <= y.high-1. Ignore edges into components
    // that could not be processed. Never infer a proof of failure.
    let mut result: Vec<_> = (0..nodes.len()).map(|_| None).collect();
    for i in order.into_iter().rev() {
        for m in 0..nodes[i].outgoing.len() {
            let j = nodes[i].outgoing[m];
            if nodes[j].incoming == 0 {
                if let Some(hi) = nodes[j].domain.limits().1 {
                    charge(k, pool, hi)?;
                    nodes[i].domain.compare(pool, "<", false, hi);
                }
            }
        }
        nodes[i].adjust(k, pool, false)?;
        let bounds = nodes[i].domain.limits();
        if !nodes[i].domain.empty(pool) && (bounds != (None, None) || !extra[i].is_empty()) {
            result[i] = Some(Window {
                bounds,
                exclusions: std::mem::take(&mut extra[i]),
            });
        }
    }
    Ok(result)
}
