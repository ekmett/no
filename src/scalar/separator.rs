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
    work: projection::Work,
    searches: usize,
    witnesses: usize,
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "components={} interval={} residues={} exclusions={} searches={} witnesses={} {}",
            self.components,
            self.interval,
            self.residues,
            self.exclusions,
            self.searches,
            self.witnesses,
            self.work
        )
    }
}

pub struct Plan<'g, 'a> {
    pieces: Vec<Piece>,
    cache: projection::Cache<'g, 'a>,
}

impl<'a> Graph<'a> {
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

    pub fn separator(
        &self,
        bits: usize,
        arg: usize,
        budget: &mut usize,
    ) -> Result<Plan<'_, 'a>, String> {
        let &cut = self
            .boundary
            .get(arg)
            .ok_or("separator argument out of range")?;
        if matches!(self.wires[cut].source, Source::Constant(_)) {
            return Err("separator must be a variable".into());
        }
        spend(budget, self.wires.len() + self.factors.len())?;
        let parts = self.partition(cut)?;
        let (_, factors) = parts.split_last().unwrap();
        let pieces = factors
            .iter()
            .map(|part| Piece::new(self, part, cut))
            .collect::<Vec<_>>();
        let cache = projection::Cache::new(self, bits, cut, parts);
        Ok(Plan { pieces, cache })
    }
}

impl Plan<'_, '_> {
    pub fn enumerate(
        &mut self,
        p: &mut Pool,
        bindings: &[(usize, Word)],
        cold: bool,
        budget: &mut usize,
        visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        let (graph, bits, cut) = self.cache.scope();
        spend(
            budget,
            graph.wires.len() + graph.factors.len() + bindings.len(),
        )?;
        let mut pins = vec![None; graph.wires.len()];
        for &(arg, value) in bindings {
            let &v = graph
                .boundary
                .get(arg)
                .ok_or("case argument out of range")?;
            if v == cut || !matches!(graph.wires[v].source, Source::Choice) {
                return Err(
                    "case argument must be a free coordinate distinct from the separator".into(),
                );
            }
            if p.negative(value) || !p.fits_bits(value, bits) {
                return Err("case value outside wire range".into());
            }
            if pins[v].replace(value).is_some() {
                return Err("duplicate or aliased case argument".into());
            }
        }
        if cold {
            self.cache.clear();
        }
        let result = self.solve(p, &pins, budget, visit);
        if result.is_err() {
            self.cache.clear();
        }
        result
    }

    fn solve(
        &mut self,
        p: &mut Pool,
        pins: &[Option<Word>],
        budget: &mut usize,
        mut visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        let (graph, bits, cut) = self.cache.scope();
        let projection = self.cache.project(p, pins, budget)?;
        let guards = self.cache.guards();
        let pieces = &mut self.pieces;
        for piece in pieces.iter_mut() {
            piece.condition(pins);
        }
        let mut stats = Stats {
            components: pieces.len(),
            interval: projection.interval,
            residues: projection.residues,
            exclusions: projection.candidates.len(),
            work: projection.work,
            searches: 0,
            witnesses: 0,
        };
        'next_value: for &s in &projection.candidates {
            spend(budget, guards.len())?;
            if !graph.permits(p, guards, s) {
                continue;
            }
            for piece in pieces.iter_mut() {
                // A disconnected component is independent of the cut.
                if piece.cut.is_none() && !piece.rows.is_empty() {
                    continue;
                }
                piece.solve(p, s, bits, budget)?;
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
                spend(budget, graph.wires.len() + graph.factors.len())?;
                values.clear();
                if matches!(graph.wires[cut].source, Source::Choice) {
                    values.push((cut, s));
                }
                for (part, &row) in pieces.iter().zip(&cursor) {
                    values.extend_from_slice(&part.rows[row]);
                }
                let cells = graph
                    .reconstruct(p, values.iter().copied(), bits)
                    .ok_or("invalid separator join")?;
                if cells[cut] != s
                    || pins
                        .iter()
                        .zip(&cells)
                        .any(|(pin, &v)| pin.is_some_and(|n| n != v))
                {
                    return Err("separator result mismatch".into());
                }
                visit(p, &cells);
                stats.witnesses += 1;
                if !cursor
                    .iter_mut()
                    .zip(pieces.iter())
                    .rev()
                    .any(|(at, part)| {
                        *at += 1;
                        if *at < part.rows.len() {
                            true
                        } else {
                            *at = 0;
                            false
                        }
                    })
                {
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
    choices: Vec<(usize, Id, Id)>,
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
                                    original.push((all.len(), id, v));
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
    fn condition(&mut self, pins: &[Option<Word>]) {
        self.rows.clear();
        for &(_, local, v) in &self.choices {
            self.query.nodes[local] = pins[v].map_or(Term::Free, Term::Num);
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
                        .map(|&(i, _, id)| (id, values[i].1))
                        .collect(),
                );
            }
            Ok(ControlFlow::Continue(()))
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        discovery,
        lf::Kernel,
        scalar::{Graph, Word},
    };

    #[test]
    fn unresolved_case_cannot_populate_the_cache() {
        let text = "%rule r : between 0 3 X -> between 0 3 Y -> S=X -> S=Y -> P*Q=0 -> pair S P. %query pair _ _.";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut p = kernel.pool().clone();
        let mut budget = 100_000;
        let mut plan = graph.separator(16, 0, &mut budget).unwrap();
        let mut run = |value| {
            plan.enumerate(
                &mut p,
                &[(1, Word::small(value))],
                false,
                &mut budget,
                |_, _| {},
            )
        };
        assert_eq!(run(1).unwrap().witnesses, 4);
        assert!(run(0).is_err());
        let restored = run(1).unwrap();
        assert_eq!(restored.witnesses, 4);
        assert_eq!(restored.work.reuses, 0);
    }
}
