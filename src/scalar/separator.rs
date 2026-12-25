//! At a fixed separator value, the assignment set is the product of the
//! component assignment sets. No other private coordinate may be shared.
//! Approximate projections only exclude values; every survivor goes through
//! the exact component solvers and full reconstruction on the original graph.
use super::*;
use crate::solver;
use std::fmt;
use std::ops::ControlFlow;

pub struct Stats {
    components: usize,
    interval: usize,
    residues: usize,
    exclusions: usize,
    deductions: usize,
    searches: usize,
    witnesses: usize,
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f,"components={} interval={} residues={} exclusions={} deductions={} searches={} witnesses={}",
           self.components,self.interval,self.residues,self.exclusions,self.deductions,self.searches,self.witnesses)
    }
}

impl Graph<'_> {
    // Traverse the bipartite graph without the literal and separator
    // vertices. A factor with no remaining ports is a guard on the
    // separator and constants alone. Preserve each occurrence exactly once.
    fn partition(&self, cut: Id) -> Result<Vec<Vec<usize>>, String> {
        let local = |id: Id| id != cut && !matches!(self.wires[id].source, Source::Constant(_));
        let mut seen = vec![false; self.wires.len()];
        let mut owner = vec![None; self.factors.len()];
        let mut count = 0;
        let mut touching = 0;
        for start in 0..self.wires.len() {
            if !local(start) || seen[start] {
                continue;
            }
            if self.wires[start].incident.is_empty() {
                return Err("unresolved isolated choice".into());
            }
            let mut adjacent = false;
            seen[start] = true;
            let mut stack = vec![start];
            while let Some(id) = stack.pop() {
                for &i in &self.wires[id].incident {
                    if owner[i].is_some() {
                        continue;
                    }
                    owner[i] = Some(count);
                    for &v in self.factors[i].relation.ports() {
                        adjacent |= v == cut;
                        if local(v) && !seen[v] {
                            seen[v] = true;
                            stack.push(v);
                        }
                    }
                }
            }
            touching += usize::from(adjacent);
            count += 1;
        }
        if touching < 2 {
            return Err("argument does not separate two components".into());
        }
        let mut parts = vec![Vec::new(); count + 1];
        for (i, part) in owner.into_iter().enumerate() {
            parts[part.unwrap_or(count)].push(i);
        }
        Ok(parts)
    }

    // A factor with no local port is checked directly for each boundary
    // value. It is neither a new component nor a witness choice.
    fn permits(&self, p: &mut Pool, guards: &[usize], s: Word) -> bool {
        guards.iter().all(|&i| {
            let r = self.factors[i].relation;
            let mut values = [zero(); 3];
            for (&id, x) in r.ports().iter().zip(&mut values) {
                *x = match self.wires[id].source {
                    Source::Constant(k) => k,
                    _ => s,
                };
            }
            r.holds(p, values)
        })
    }

    pub fn separate(
        &self,
        p: &mut Pool,
        bits: usize,
        arg: usize,
        mut budget: usize,
        mut visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        let &cut = self
            .boundary
            .get(arg)
            .ok_or("separator argument out of range")?;
        if matches!(self.wires[cut].source, Source::Constant(_)) {
            return Err("separator must be a variable".into());
        }
        spend(&mut budget, self.wires.len() + self.factors.len())?;
        let parts = self.partition(cut)?;
        let projection = projection::project(self, p, bits, cut, &parts, &mut budget)?;
        let (guards, factors) = parts.split_last().unwrap();
        let mut pieces = factors
            .iter()
            .map(|part| Piece::new(self, part, cut))
            .collect::<Vec<_>>();
        let mut stats = Stats {
            components: pieces.len(),
            interval: projection.interval,
            residues: projection.residues,
            exclusions: projection.candidates.len(),
            deductions: projection.steps,
            searches: 0,
            witnesses: 0,
        };
        'next_value: for &s in &projection.candidates {
            spend(&mut budget, guards.len())?;
            if !self.permits(p, guards, s) {
                continue;
            }
            for piece in &mut pieces {
                // A disconnected component is independent of the cut.
                if piece.cut.is_none() && !piece.rows.is_empty() {
                    continue;
                }
                piece.solve(p, s, bits, &mut budget)?;
                stats.searches += 1;
                if piece.rows.is_empty() {
                    if piece.cut.is_none() {
                        break 'next_value;
                    }
                    continue 'next_value;
                }
            }
            let mut cursor = vec![0; pieces.len()];
            let mut values = Vec::new();
            loop {
                spend(&mut budget, self.wires.len() + self.factors.len())?;
                values.clear();
                if matches!(self.wires[cut].source, Source::Choice) {
                    values.push((cut, s));
                }
                for (part, &row) in pieces.iter().zip(&cursor) {
                    values.extend_from_slice(&part.rows[row]);
                }
                let cells = self
                    .reconstruct(p, values.iter().copied(), bits)
                    .ok_or("invalid separator join")?;
                if cells[cut] != s {
                    return Err("separator result mismatch".into());
                }
                visit(p, &cells);
                stats.witnesses += 1;
                if !cursor.iter_mut().zip(&pieces).rev().any(|(at, part)| {
                    *at += 1;
                    if *at < part.rows.len() {
                        true
                    } else {
                        *at = 0;
                        false
                    }
                }) {
                    break;
                }
            }
        }
        Ok(stats)
    }
}

// Small local heaps name only the wires used by this component. Choice
// tuples, including hidden ones, are always returned in original wire IDs.
struct Piece {
    query: Query,
    cut: Option<Id>,
    choices: Vec<(Id, Id)>,
    rows: Vec<Vec<(Id, Word)>>,
}

impl Piece {
    fn new(graph: &Graph, factors: &[usize], cut: Id) -> Self {
        let mut original = Vec::new();
        let mut local = HashMap::new();
        let mut nodes = Vec::new();
        let mut all = Vec::new();
        for &i in factors {
            for &v in graph.factors[i].relation.ports() {
                local.entry(v).or_insert_with(|| {
                    let id = nodes.len();
                    nodes.push(match graph.wires[v].source {
                        Source::Constant(k) => Term::Num(k),
                        source => {
                            if v != cut {
                                if matches!(source, Source::Choice) {
                                    original.push((all.len(), v));
                                }
                                all.push(id);
                            }
                            Term::Free
                        }
                    });
                    id
                });
            }
        }
        let mut setup = Vec::new();
        for &i in factors {
            let term = graph.factors[i].relation.goal(&mut nodes, |v| local[&v]);
            setup.push(nodes.len());
            nodes.push(term);
        }
        let root = nodes.len();
        nodes.push(Term::Call("$values".into(), all));
        Self {
            query: Query {
                nodes,
                setup,
                root,
                bindings: Vec::new(),
                all: true,
            },
            cut: local.get(&cut).copied(),
            choices: original,
            rows: Vec::new(),
        }
    }
    fn solve(
        &mut self,
        p: &mut Pool,
        s: Word,
        bits: usize,
        budget: &mut usize,
    ) -> Result<(), String> {
        spend(budget, self.query.nodes.len())?;
        if let Some(i) = self.cut {
            self.query.nodes[i] = Term::Num(s);
        }
        self.rows.clear();
        solver::assignments(&self.query, p, budget, |pool, values| {
            if values.iter().all(|&(_, v)| pool.fits_bits(v, bits)) {
                self.rows.push(
                    self.choices
                        .iter()
                        .map(|&(i, id)| (id, values[i].1))
                        .collect(),
                );
            }
            Ok(ControlFlow::Continue(()))
        })
    }
}
