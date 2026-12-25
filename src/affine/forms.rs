//! Combine residual additive equalities and order observations. Every
//! traversal works on the original equation graph, so sharing and cycles
//! cannot cause recursive expansion of a source expression.
use super::*;

#[path = "scales.rs"]
mod scales;

#[derive(Clone, Copy)]
struct Atom {
    variable: Option<(Id, bool)>,
    offset: Word,
}

#[derive(Clone, Copy)]
struct Coefficient {
    square: Word,
    linear: Word,
}

// c + Σ (aᵢ*rᵢ² + bᵢ*rᵢ) equals zero or is at most zero.
struct Row {
    constant: Word,
    terms: Vec<(Id, Coefficient)>,
    upper: bool,
    target: Option<Id>,
}

fn accumulate(p: &mut Pool, dst: &mut Word, n: Word, minus: bool) {
    if minus {
        p.sub(dst, n)
    } else {
        p.add(dst, n)
    }
}

impl Row {
    fn new(upper: bool) -> Self {
        Self {
            constant: zero(),
            terms: vec![],
            upper,
            target: None,
        }
    }

    // Raw rows have at most three ports. The reverse pass appends
    // whole rows and coalesces repeated addresses once per region.
    fn term(&mut self, id: Id) -> &mut Coefficient {
        if let Some(i) = self.terms.iter().position(|entry| entry.0 == id) {
            return &mut self.terms[i].1;
        }
        self.terms.push((
            id,
            Coefficient {
                square: zero(),
                linear: zero(),
            },
        ));
        &mut self.terms.last_mut().unwrap().1
    }

    fn add(&mut self, p: &mut Pool, x: Atom, negative: bool) {
        accumulate(p, &mut self.constant, x.offset, negative);
        if let Some((root, sign)) = x.variable {
            accumulate(p, &mut self.term(root).linear, one(), sign != negative);
        }
    }

    fn multiply(&mut self, p: &mut Pool, x: Atom, y: Atom) -> bool {
        if let (Some((r, f)), Some((s, g))) = (x.variable, y.variable) {
            if r != s {
                return false;
            }
            accumulate(p, &mut self.term(r).square, one(), f != g);
        }
        for (a, b) in [(x, y), (y, x)] {
            if let Some((root, sign)) = a.variable {
                accumulate(p, &mut self.term(root).linear, b.offset, sign);
            }
        }
        let mut c = x.offset;
        p.mul(&mut c, y.offset);
        p.add(&mut self.constant, c);
        true
    }

    fn extend(&mut self, p: &mut Pool, row: &Row, k: Word) {
        let mut c = row.constant;
        p.mul(&mut c, k);
        p.add(&mut self.constant, c);
        for &(id, mut q) in &row.terms {
            p.mul(&mut q.square, k);
            p.mul(&mut q.linear, k);
            self.terms.push((id, q));
        }
    }

    fn simplify(&mut self, p: &mut Pool) {
        self.terms.sort_unstable_by_key(|entry| entry.0);
        self.terms.dedup_by(|(left, a), (right, b)| {
            if left != right {
                return false;
            }
            p.add(&mut b.square, a.square);
            p.add(&mut b.linear, a.linear);
            true
        });
        self.terms
            .retain(|(_, c)| c.square != zero() || c.linear != zero());
    }

    // Every aggregate contains at most one inequality, always with
    // coefficient +1. Other rows are equalities at any signed scale.
    fn project(
        &self,
        p: &mut Pool,
        seeds: &Domains,
        derived: &mut Domains,
        groups: &mut RootCuts,
    ) -> Result<(), ()> {
        let rhs = negate(p, self.constant);
        let mut out = Domain::default();
        if !self.upper {
            out.lower(p, rhs);
        }
        out.upper(p, rhs);
        if self.terms.is_empty() {
            return out.allows(p, zero()).then_some(()).ok_or(());
        }

        // Prefix and suffix sums give the enclosure of all terms
        // except one in linear work. No interval is subtracted from itself.
        let mut terms = Vec::with_capacity(self.terms.len());
        let mut total = Domain::point(zero());
        for &(id, q) in &self.terms {
            let range = seeds
                .get(&id)
                .unwrap_or(&Domain::default())
                .polynomial(p, q.square, q.linear);
            let next = Domain::sum(p, &total, &range);
            terms.push((id, q, total, range));
            total = next;
        }
        let mut suffix = Domain::point(zero());
        for (id, q, before, range) in terms.into_iter().rev() {
            let others = Domain::sum(p, &before, &suffix);
            let [target, _, _] = Domain::addition(p, &range, &others, &out);
            let d = derived
                .entry(id)
                .or_insert_with(|| seeds.get(&id).cloned().unwrap_or_default());
            let cut = d.restrict_polynomial(p, q.square, q.linear, target)?;
            if d.empty(p) {
                return Err(());
            }
            groups
                .entry(id)
                .or_insert_with(|| (id, vec![]))
                .1
                .extend(cut);
            suffix = Domain::sum(p, &range, &suffix);
        }
        Ok(())
    }
}

// A consumer adds its signed coefficient to the producer's demand.
// A producer referenced by distinct observations stays a boundary
// coordinate in those rows and starts its own independent observation.
#[derive(Clone, Copy)]
enum Demand {
    New,
    From(usize, Word),
    Boundary,
}

impl Demand {
    fn add(&mut self, p: &mut Pool, owner: usize, mut k: Word, limit: usize) {
        if k == zero() {
            return;
        }
        match *self {
            Self::New => {}
            Self::From(from, n) if from == owner => p.add(&mut k, n),
            _ => {
                *self = Self::Boundary;
                return;
            }
        }
        *self = if Domain::fits(p, k, limit) {
            Self::From(owner, k)
        } else {
            Self::Boundary
        };
    }
}

struct Regions {
    rows: Vec<Row>,
    offsets: Vec<usize>,
    edges: Vec<(usize, Word)>,
    remaining: Vec<usize>,
}

impl Regions {
    fn build(p: &mut Pool, rows: Vec<Row>) -> Self {
        let mut producers = BTreeMap::new();
        let minus = negate(p, one());
        for (i, row) in rows.iter().enumerate() {
            if let Some(id) = row.target {
                if let Some((_, c)) = row.terms.iter().find(|entry| entry.0 == id) {
                    if c.square == zero() && (c.linear == one() || c.linear == minus) {
                        producers.entry(id).or_insert((i, c.linear));
                    }
                }
            }
        }
        let mut offsets = vec![0];
        let mut edges = vec![];
        let mut remaining = vec![0; rows.len()];
        for (i, row) in rows.iter().enumerate() {
            for &(id, c) in &row.terms {
                let Some(&(j, sign)) = producers.get(&id) else {
                    continue;
                };
                if i == j || c.square != zero() {
                    continue;
                }
                // Add k times equation j to cancel the linear occurrence
                // in i. Each edge is visited once regardless of fanout.
                let k = if sign == minus {
                    c.linear
                } else {
                    negate(p, c.linear)
                };
                edges.push((j, k));
                remaining[j] += 1;
            }
            offsets.push(edges.len());
        }
        Self {
            rows,
            offsets,
            edges,
            remaining,
        }
    }

    fn visit(
        mut self,
        p: &mut Pool,
        limit: usize,
        mut apply: impl FnMut(&mut Pool, &Row) -> Result<(), ()>,
    ) -> Result<(), ()> {
        let mut todo: Vec<_> = self
            .remaining
            .iter()
            .enumerate()
            .filter_map(|(i, &n)| (n == 0).then_some(i))
            .collect();
        let mut demands = vec![Demand::New; self.rows.len()];
        let mut aggregates = Vec::new();
        while let Some(i) = todo.pop() {
            let (owner, weight) = match demands[i] {
                Demand::From(owner, weight) => (owner, weight),
                Demand::New | Demand::Boundary => {
                    let owner = aggregates.len();
                    aggregates.push(Row::new(self.rows[i].upper));
                    (owner, one())
                }
            };
            aggregates[owner].extend(p, &self.rows[i], weight);
            for &(j, mut k) in &self.edges[self.offsets[i]..self.offsets[i + 1]] {
                p.mul(&mut k, weight);
                demands[j].add(p, owner, k, limit);
                self.remaining[j] -= 1;
                if self.remaining[j] == 0 {
                    todo.push(j);
                }
            }
        }
        // Cycles and their predecessors remain original equations.
        for (row, uses) in self.rows.iter().zip(self.remaining) {
            if uses > 0 {
                apply(p, row)?;
            }
        }
        for mut row in aggregates {
            row.simplify(p);
            apply(p, &row)?;
        }
        Ok(())
    }
}

impl Projection {
    fn atom(&self, s: &State, p: &mut Pool, id: Id) -> Option<Atom> {
        if s.free(id) {
            let (root, view) = self.forest.find(p, id);
            Some(Atom {
                variable: Some((root, view.reflected)),
                offset: view.offset,
            })
        } else {
            Some(Atom {
                variable: None,
                offset: s.num(id, p)?,
            })
        }
    }

    // Convert a delayed ANF definition to a signed row once per pass.
    // Coalesce the original ports after reading their views, so
    // repeated factors and cancellation affect the actual arity.
    fn definition(&self, s: &State, p: &mut Pool, e: &Equation) -> Option<Row> {
        let [Some(x), Some(y), Some(z)] = e.ports.map(|id| self.atom(s, p, id)) else {
            return None;
        };
        let mut row = Row::new(false);
        row.target = z.variable.map(|(root, _)| root);
        if e.op == Op::Mul {
            if !row.multiply(p, x, y) {
                return None;
            }
        } else {
            row.add(p, x, false);
            row.add(p, y, e.op == Op::Sub);
        }
        row.add(p, z, true);
        row.simplify(p);
        (!row.terms.is_empty() || row.constant != zero()).then_some(row)
    }

    pub(super) fn additive_choice(
        &mut self,
        s: &State,
        p: &mut Pool,
        equations: &[Equation],
        guards: &[Comparison<'_>],
    ) -> Result<Option<(Id, Candidates)>, ()> {
        let mut rows = vec![];
        for guard in guards {
            if guard.op == "!=" {
                continue;
            }
            let [Some(a), Some(b)] = guard.ports.map(|id| self.atom(s, p, id)) else {
                continue;
            };
            let reverse = matches!(guard.op, ">" | ">=");
            let mut row = Row::new(true);
            row.add(p, a, reverse);
            row.add(p, b, !reverse);
            if matches!(guard.op, "<" | ">") {
                p.add(&mut row.constant, one());
            }
            row.simplify(p);
            rows.push(row);
        }
        rows.extend(equations.iter().filter_map(|e| self.definition(s, p, e)));
        if rows.is_empty() {
            return Ok(None);
        }
        let seeds = rows.iter().flat_map(|r| {
            std::iter::once(r.constant)
                .chain(r.terms.iter().flat_map(|(_, q)| [q.square, q.linear]))
        });
        let limit = Domain::limb_limit(p, seeds, self.roots.values());
        let graph = Regions::build(p, rows);
        let mut groups = BTreeMap::new();
        // One simultaneous round. Each row reads the same original
        // bounds. A derived endpoint never feeds another squaring here.
        let mut derived = Domains::new();
        graph.visit(p, limit, |p, row| {
            row.project(p, &self.roots, &mut derived, &mut groups)
        })?;
        self.roots.extend(derived);
        self.ranked_choice(s, p, groups)
    }
}
