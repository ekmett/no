//! At a fixed separator value, the assignment set is the product of the
//! component assignment sets. No other private coordinate may be shared.
//! Approximate projections only exclude values; every survivor goes through
//! the exact component solvers and full reconstruction on the original graph.
use super::*;
use crate::solver;
use std::fmt;
use std::mem::size_of;
use std::num::NonZeroUsize;
use std::ops::ControlFlow;
use std::rc::Rc;

#[path = "guard.rs"]
mod guard;
#[path = "pair.rs"]
pub(super) mod pair;

#[derive(Default)]
pub struct Stats {
    components: usize,
    pub(super) interval: projection::Cardinality,
    residues: projection::Cardinality,
    pub(super) exclusions: usize,
    pub(super) work: projection::Work,
    pub(super) searches: usize,
    hits: usize,
    empty_hits: usize,
    order_hits: usize,
    evictions: usize,
    retained: usize,
    table_peak: usize,
    witnesses: usize,
}

impl Stats {
    pub(crate) fn is_direct(&self) -> bool {
        self.components == 0
    }
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_direct() {
            return write!(f, "witnesses={}", self.witnesses);
        }
        write!(
            f,
            "components={} interval={} residues={} exclusions={} searches={} hits={} empty_hits={} order_hits={} evictions={} retained={} table_peak={} witnesses={} {}",
            self.components,
            self.interval,
            self.residues,
            self.exclusions,
            self.searches,
            self.hits,
            self.empty_hits,
            self.order_hits,
            self.evictions,
            self.retained,
            self.table_peak,
            self.witnesses,
            self.work
        )
    }
}

pub struct Plan<'g, 'a> {
    // Escaped Words are interned. Neither cache may span a pool rewind.
    pool: &'g mut Pool,
    graph: &'g Graph<'a>,
    bits: usize,
    method: cuts::Plan<Join<'g, 'a>>,
}

// One entry per shared wire, even for a guard with no consumer.
// Each destination names a piece and its local input node.
type Shared = HashMap<Id, Vec<(usize, Id)>>;

struct Join<'g, 'a> {
    required: Shared,
    pieces: Vec<Piece>,
    cache: projection::Cache<'g, 'a>,
    answers: Answers,
}

pub(super) type Parts = Vec<Vec<usize>>;

impl<'a> Graph<'a> {
    pub(super) fn partition(&self, cut: Id) -> Result<Parts, String> {
        self.partition_under(cut, |_| false)
    }

    // Delete just the boundary vertices. Keep every original factor
    // occurrence, including guards reading only the boundary.
    pub(super) fn partition_under(
        &self,
        cut: Id,
        fixed: impl Fn(Id) -> bool,
    ) -> Result<Parts, String> {
        let local = |id: Id| {
            id != cut && !fixed(id) && !matches!(self.wires[id].source, Source::Constant(_))
        };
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
    fn permits(
        &self,
        p: &mut Pool,
        guards: &[usize],
        cut: Id,
        s: Word,
        pins: &[Option<Word>],
    ) -> bool {
        guards.iter().all(|&i| {
            let r = self.factors[i].relation;
            let mut values = [zero(); 3];
            for (&id, x) in r.ports().iter().zip(&mut values) {
                *x = match self.wires[id].source {
                    Source::Constant(k) => k,
                    _ if id == cut => s,
                    _ => pins[id].expect("boundary value required by the partition"),
                };
            }
            r.holds(p, values)
        })
    }

    pub fn separator<'g>(
        &'g self,
        pool: &'g mut Pool,
        bits: usize,
        arg: usize,
        budget: &mut usize,
    ) -> Result<Plan<'g, 'a>, String> {
        let &cut = self
            .boundary
            .get(arg)
            .ok_or("separator argument out of range")?;
        self.separator_at(pool, bits, cut, budget)
    }

    pub(super) fn separator_at<'g>(
        &'g self,
        pool: &'g mut Pool,
        bits: usize,
        cut: Id,
        budget: &mut usize,
    ) -> Result<Plan<'g, 'a>, String> {
        if matches!(self.wires[cut].source, Source::Constant(_)) {
            return Err("separator must be a variable".into());
        }
        spend(budget, self.wires.len() + self.factors.len())?;
        let parts = self.partition(cut)?;
        let join = self.join(pool, bits, cut, parts, Shared::new());
        Ok(Plan {
            graph: self,
            pool,
            bits,
            method: cuts::Plan::Cut(join),
        })
    }

    fn join<'g>(
        &'g self,
        pool: &mut Pool,
        bits: usize,
        cut: Id,
        parts: Parts,
        mut required: Shared,
    ) -> Join<'g, 'a> {
        let (_, factors) = parts.split_last().unwrap();
        let pieces = factors
            .iter()
            .enumerate()
            .map(|(piece, part)| {
                Piece::new(self, part, cut, |wire, local| {
                    if let Some(destinations) = required.get_mut(&wire) {
                        destinations.push((piece, local));
                        true
                    } else {
                        false
                    }
                })
            })
            .collect::<Vec<_>>();
        let cache = projection::Cache::new(self, pool, bits, cut, parts);
        let answers = Answers::new(&pieces);
        Join {
            required,
            pieces,
            cache,
            answers,
        }
    }

    // Choose once across the batch. A coordinate supplied through any
    // argument position in any case cannot serve as the separator.
    pub fn automatic<'g>(
        &'g self,
        pool: &'g mut Pool,
        bits: usize,
        cases: &[Vec<(usize, &str)>],
        budget: &mut usize,
    ) -> Result<Plan<'g, 'a>, String> {
        spend(budget, self.wires.len() + self.factors.len())?;
        // Count original wire IDs, including repeated argument names.
        // A wire pinned anywhere cannot be the cut. Only a wire pinned
        // everywhere is unavailable as a private choice in every case.
        // Duplicate bindings within one case are rejected by enumerate.
        let mut pinned = vec![0; self.wires.len()];
        for &(arg, _) in cases.iter().flatten() {
            let &id = self.boundary.get(arg).ok_or("case argument out of range")?;
            spend(budget, 1)?;
            pinned[id] += 1;
        }
        let mark = pool.mark();
        let choice = cuts::reuse_cut(self, pool, bits, &pinned, cases.len().max(1), budget);
        pool.rewind(mark);
        let method = match choice? {
            cuts::Plan::Cut(cuts::Candidate { wire, parts, aim }) => {
                let mut required = Shared::new();
                if matches!(aim, cuts::Aim::Conditioned) {
                    for (i, n) in pinned.into_iter().enumerate() {
                        if n == cases.len().max(1) {
                            required.insert(i, Vec::new());
                        }
                    }
                }
                let mut join = self.join(pool, bits, wire, parts, required);
                let accepted = match aim {
                    cuts::Aim::Join | cuts::Aim::Conditioned => true,
                    cuts::Aim::Probe(limit) => join.cache.verify_width(pool, limit, budget)?,
                };
                if accepted {
                    cuts::Plan::Cut(join)
                } else {
                    drop(join);
                    pool.rewind(mark);
                    cuts::Plan::Direct(quotient::Filter::None)
                }
            }
            cuts::Plan::Direct(filter) => cuts::Plan::Direct(filter),
            cuts::Plan::Pair(pair) => cuts::Plan::Pair(pair),
        };
        Ok(Plan {
            graph: self,
            pool,
            bits,
            method,
        })
    }

    // Use ordinary exhaustive DFS when splitting offers no credible
    // benefit. A callback sees checked records only. The traversal
    // certifies exhaustion only when its final result is successful.
    pub(super) fn complete(
        &self,
        p: &mut Pool,
        bits: usize,
        query: &Query,
        budget: &mut usize,
        mut visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        let mut stats = Stats::default();
        solver::assignments(query, p, budget, |pool, choices, remaining| {
            spend(remaining, self.wires.len() + self.factors.len())?;
            if let Some(cells) = self.reconstruct(pool, choices.iter().copied(), bits) {
                visit(pool, &cells);
                stats.witnesses += 1;
            }
            Ok(ControlFlow::Continue(()))
        })?;
        Ok(stats)
    }
}

impl Plan<'_, '_> {
    pub(super) fn wire(&self) -> Option<Id> {
        match &self.method {
            cuts::Plan::Direct(_) => None,
            cuts::Plan::Cut(join) => Some(join.cache.scope().2),
            cuts::Plan::Pair(pair) => Some(pair.wires()[1]),
        }
    }

    pub fn description(&self) -> String {
        let Some(cut) = self.wire() else {
            return "direct ".into();
        };
        let outer = match &self.method {
            cuts::Plan::Pair(pair) => format!("outer={} ", pair.wires()[0]),
            _ => String::new(),
        };
        if let Some(arg) = self.graph.boundary.iter().position(|&id| id == cut) {
            format!("separator argument={} {outer}", arg + 1)
        } else {
            format!("separator hidden wire={cut} {outer}")
        }
    }

    pub fn enumerate(
        &mut self,
        bindings: &[(usize, &str)],
        cold: bool,
        budget: &mut usize,
        mut visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        // A pair retains no state across cases. Roll back failed scratch
        // and rejected pins only until a visitor could have kept a Word.
        let mark = self.pool.mark();
        let mut exposed = false;
        let result = self.run_case(bindings, cold, budget, |p, cells| {
            exposed = true;
            visit(p, cells)
        });
        if !exposed && matches!(self.method, cuts::Plan::Pair(_)) {
            self.pool.rewind(mark);
        }
        result
    }

    fn run_case(
        &mut self,
        bindings: &[(usize, &str)],
        cold: bool,
        budget: &mut usize,
        visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        let graph = self.graph;
        let cut = match &self.method {
            cuts::Plan::Cut(join) => Some(join.cache.scope().2),
            _ => None,
        };
        spend(
            budget,
            graph.wires.len() + graph.factors.len() + bindings.len(),
        )?;
        let mut pins = vec![None; graph.wires.len()];
        for &(arg, digits) in bindings {
            let &v = graph
                .boundary
                .get(arg)
                .ok_or("case argument out of range")?;
            if Some(v) == cut || !matches!(graph.wires[v].source, Source::Choice) {
                return Err(
                    "case argument must be a free coordinate distinct from the separator".into(),
                );
            }
            if digits.is_empty() || !digits.bytes().all(|x| x.is_ascii_digit()) {
                return Err("expected decimal ARG=VALUE".into());
            }
            let digits = digits.trim_start_matches('0');
            if digits.len() > self.bits {
                return Err("case value too wide".into());
            }
            let value = self
                .pool
                .integer(if digits.is_empty() { "0" } else { digits });
            if !self.pool.fits_bits(value, self.bits) {
                return Err("case value outside wire range".into());
            }
            if pins[v].replace(value).is_some() {
                return Err("duplicate or aliased case argument".into());
            }
        }
        match &mut self.method {
            cuts::Plan::Direct(filter) => {
                if filter.rejects(self.pool, &pins) {
                    return Ok(Stats::default());
                }
            }
            cuts::Plan::Pair(pair) => {
                if pair.accepts(graph, self.pool, &pins, bindings.len(), budget)? {
                    return pair.solve(graph, self.pool, self.bits, &pins, budget, visit);
                }
            }
            cuts::Plan::Cut(join) if join.required.keys().all(|&i| pins[i].is_some()) => {
                if cold {
                    join.cache.clear();
                    join.answers.clear();
                }
                let result = join.solve(self.pool, &pins, cold, budget, visit);
                if result.is_err() {
                    join.cache.clear();
                    join.answers.clear();
                }
                return result;
            }
            cuts::Plan::Cut(_) => (),
        }
        // A missing required input or an unforecast binding can disable
        // the split. Keep every actual pin on the ordinary search path.
        let mut query = graph.query();
        for (node, n) in query.nodes.iter_mut().zip(pins) {
            if let Some(value) = n {
                *node = Term::Num(value);
            }
        }
        graph.complete(self.pool, self.bits, &query, budget, visit)
    }
}

impl Join<'_, '_> {
    fn solve(
        &mut self,
        p: &mut Pool,
        pins: &[Option<Word>],
        cold: bool,
        budget: &mut usize,
        mut visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        let (graph, bits, cut) = self.cache.scope();
        let projection = self.cache.project(p, pins, budget)?;
        let guards = self.cache.guards();
        let pieces = &mut self.pieces;
        spend(budget, self.answers.entries.len())?;
        let inputs = observe(graph, cut, p, pins, budget)?;
        let (evictions, table_peak) =
            self.answers
                .advance(pieces, &inputs, (graph, cut), &self.required, p, budget)?;
        let mut stats = Stats {
            components: pieces.len(),
            interval: projection.interval,
            residues: projection.residues,
            exclusions: projection.candidates.len(),
            work: projection.work,
            searches: 0,
            order_hits: 0,
            hits: 0,
            empty_hits: 0,
            evictions,
            retained: 0,
            table_peak,
            witnesses: 0,
        };
        let blank = Rc::new(Rows::default());
        let mut active = vec![blank; pieces.len()];
        // A case owns its live pins. No local row needs to store a copy
        // or substitute a possibly clamped representative at the join.
        let mut values: Vec<_> = pins
            .iter()
            .enumerate()
            .filter_map(|(i, n)| n.map(|v| (i, v)))
            .collect();
        let fixed = values.len();
        'next_value: for &s in &projection.candidates {
            spend(budget, guards.len())?;
            if !graph.permits(p, guards, cut, s, pins) {
                continue;
            }
            for (id, piece) in pieces.iter_mut().enumerate() {
                // A disconnected component is independent of the cut.
                if piece.cut.is_none() && active[id].count != 0 {
                    continue;
                }
                let key = (id, piece.cut.map(|_| s));
                spend(budget, 1)?;
                let resident = self.answers.used;
                let rows = match self.answers.get(key) {
                    Lookup::Ordered(saved) => {
                        stats.hits += 1;
                        stats.empty_hits += usize::from(saved.count == 0);
                        saved
                    }
                    Lookup::Search(prior) => {
                        let pending = prior.is_some();
                        let (rows, check) = piece.solve(p, s, bits, budget, prior)?;
                        // The candidate still occupies its original storage
                        // during the order check, even if that check fails.
                        stats.table_peak = stats.table_peak.max(resident + check.scratch);
                        let rows = Rc::new(rows);
                        if check.accepted {
                            stats.order_hits += 1;
                            stats.hits += 1;
                        } else {
                            stats.evictions += usize::from(pending);
                            stats.searches += 1;
                        }
                        if !cold {
                            self.answers.save(key, &rows);
                        }
                        rows
                    }
                };
                if rows.count == 0 {
                    if piece.cut.is_none() {
                        break 'next_value;
                    }
                    continue 'next_value;
                }
                active[id] = rows;
            }
            let mut cursor = vec![0; pieces.len()];
            loop {
                spend(budget, graph.wires.len() + graph.factors.len())?;
                values.truncate(fixed);
                if matches!(graph.wires[cut].source, Source::Choice) {
                    values.push((cut, s));
                }
                for ((part, rows), &row) in pieces.iter().zip(&active).zip(&cursor) {
                    let start = row * part.width;
                    for (j, &(_, _, original)) in part.choices[..part.width].iter().enumerate() {
                        values.push((original, rows.values[start + j]));
                    }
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
                if !advance(&mut cursor, active.iter().map(|rows| rows.count)) {
                    break;
                }
            }
        }
        stats.retained = self.answers.used;
        stats.table_peak = stats.table_peak.max(stats.retained);
        Ok(stats)
    }
}

// Advance in a product of nonempty components. Last varies fastest.
fn advance(
    cursor: &mut [usize],
    counts: impl DoubleEndedIterator<Item = usize> + ExactSizeIterator,
) -> bool {
    cursor.iter_mut().zip(counts).rev().any(|(at, count)| {
        *at += 1;
        if *at < count {
            true
        } else {
            *at = 0;
            false
        }
    })
}

// The exact solver sees a guard parameter only through its comparisons.
// If all compared values lie in [lo,hi], replacing an outside parameter
// by the nearest outside value preserves every comparison in both
// directions. Keep the supplied value separately for reconstruction.
fn observe<'a>(
    graph: &Graph,
    cut: Id,
    p: &mut Pool,
    pins: &'a [Option<Word>],
    budget: &mut usize,
) -> Result<std::borrow::Cow<'a, [Option<Word>]>, String> {
    use std::borrow::Cow;
    use std::collections::hash_map::Entry;

    let mut observed = Cow::Borrowed(pins);
    let mut ranges = HashMap::new();
    'pin: for (id, &value) in pins.iter().enumerate() {
        let Some(n) = value else { continue };
        let mut hull = None;
        for &i in &graph.wires[id].incident {
            spend(budget, 1)?;
            let peer = match graph.factors[i].relation {
                Relation::Domain(..) => continue,
                Relation::Less(_, [a, b])
                | Relation::AtMost([a, b])
                | Relation::Different(_, [a, b]) => {
                    if a == id {
                        b
                    } else {
                        a
                    }
                }
                _ => continue 'pin,
            };
            // Local literal guards justify the range independently of
            // every mutable pin. The cut can read guards from other pieces.
            if peer == cut || pins[peer].is_some() {
                continue 'pin;
            }
            let range = match ranges.entry(peer) {
                Entry::Occupied(e) => *e.get(),
                Entry::Vacant(e) => {
                    if !matches!(graph.wires[peer].source, Source::Constant(_)) {
                        spend(budget, graph.wires[peer].incident.len())?;
                    }
                    let d = cuts::domain(graph, p, peer, |v| match graph.wires[v].source {
                        Source::Constant(k) => Some(k),
                        _ => None,
                    });
                    *e.insert(d.endpoints().filter(|_| !d.empty(p)))
                }
            };
            let Some((l, h)) = range else { continue 'pin };
            hull = Some(match hull {
                None => (l, h),
                Some((lo, hi)) => (
                    if p.less(l, lo) { l } else { lo },
                    if p.less(hi, h) { h } else { hi },
                ),
            });
        }
        let Some((mut lo, mut hi)) = hull else {
            continue;
        };
        let read = if p.less(n, lo) {
            p.sub(&mut lo, crate::number::one());
            lo
        } else if p.less(hi, n) {
            p.add(&mut hi, crate::number::one());
            hi
        } else {
            continue;
        };
        if n != read {
            if matches!(observed, Cow::Borrowed(_)) {
                spend(budget, pins.len())?;
            }
            observed.to_mut()[id] = Some(read);
        }
    }
    Ok(observed)
}

// Compare the new local bindings to the previous ones. New pins
// restrict the old search. Replacing a pin can do so too, but only
// when every incident factor permits restoring the old value.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Change {
    Same,
    Narrower,
    MorePins,
    Compare,
    Other,
}

// Small local heaps name only the wires used by this component. Choice
// tuples, including hidden ones, are always returned in original wire IDs.
struct Piece {
    query: Query,
    cut: Option<Id>,
    choices: Vec<(usize, Id, Id)>,
    width: usize,
    change: Change,
}

fn evaluate(p: &mut Pool, op: Op, x: Word, y: Word) -> Option<Word> {
    if op == Op::Sub && p.less(x, y) {
        return None;
    }
    Some(op.eval(p, x, y))
}

impl Piece {
    fn new(
        graph: &Graph,
        factors: &[usize],
        cut: Id,
        mut shared: impl FnMut(Id, Id) -> bool,
    ) -> Self {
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
                            if v != cut && !shared(v, id) {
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
            query: Query::new(nodes, setup, root, true),
            cut: local.get(&cut).copied(),
            width: original.len(),
            choices: original,
            change: Change::Same,
        }
    }

    fn classify(
        &mut self,
        pins: &[Option<Word>],
        graph: &Graph,
        p: &Pool,
        reuse: bool,
        budget: &mut usize,
    ) -> Result<(), String> {
        // Finish checking the edit before touching the query or row shape.
        self.change = Change::Same;
        for &(_, local, v) in &self.choices {
            let old = match self.query.nodes[local] {
                Term::Free => None,
                Term::Num(n) => Some(n),
                _ => unreachable!(),
            };
            if old != pins[v] {
                self.change = if reuse {
                    guard::classify(graph, p, v, old, pins[v], self.change, budget)?
                } else {
                    Change::Other
                };
                if self.change == Change::Other {
                    break;
                }
            }
        }
        Ok(())
    }

    fn condition(&mut self, pins: &[Option<Word>]) {
        if self.change == Change::Narrower {
            // Only the values of prior pins change. Keep the stored columns.
            for &(_, local, v) in &self.choices[self.width..] {
                self.query.nodes[local] = Term::Num(pins[v].unwrap());
            }
        } else if self.change != Change::Same {
            self.width = self.choices.len();
            for at in (0..self.width).rev() {
                let (_, local, v) = self.choices[at];
                self.query.nodes[local] = pins[v].map_or(Term::Free, Term::Num);
                if pins[v].is_some() {
                    self.width -= 1;
                    self.choices.swap(at, self.width);
                }
            }
        }
    }

    // Sort the current block by the actual candidate order. Empty
    // branches contribute nothing and a single row is already ordered.
    fn certify(
        &self,
        p: &mut Pool,
        split: &mut solver::Split<'_>,
        rows: &Rows,
        left: &mut usize,
        order: &mut Order,
    ) -> Result<Block, String> {
        spend(left, self.width)?;
        let col = self.choices[..self.width]
            .iter()
            .position(|&(_, id, _)| id == split.wire);
        let range = split.rows.clone().unwrap_or(0..rows.count);
        let n = range.len();
        let mut slice = Slice::default();
        order.slice_bytes = 0;
        if col.is_none() {
            let ready = slice.prepare(self, split.wire, n, left)?;
            order.slice_bytes = slice.bytes();
            if !ready {
                return Ok(Block::Search);
            }
        }
        let levels = usize::BITS - (n - 1).leading_zeros();
        spend(
            left,
            n.checked_mul(1 + levels as usize)
                .ok_or("separator budget exhausted")?,
        )?;
        if order.slots.is_empty() {
            order.slots = (0..n).map(|i| (0, i)).collect();
        }
        for (rank, i) in &mut order.slots[range.clone()] {
            let row = &rows.values[*i * self.width..][..self.width];
            let value = match col {
                Some(j) => Some(row[j]),
                None => slice.value(p, &self.query, row),
            };
            let Some(k) = value.and_then(|v| split.rank(p, v)) else {
                return Ok(Block::Search);
            };
            *rank = k;
        }
        order.slots[range.clone()].sort_unstable();
        let mut start = range.start;
        let mut outcome = Block::Done;
        for block in order.slots[range].chunk_by(|a, b| a.0 == b.0) {
            let end = start + block.len();
            if block.len() == 1 {
                order.done += 1;
            } else {
                spend(left, 1)?;
                split.follow(p, block[0].0, start..end);
                outcome = Block::Follow;
            }
            start = end;
        }
        Ok(outcome)
    }

    fn solve(
        &mut self,
        p: &mut Pool,
        s: Word,
        bits: usize,
        budget: &mut usize,
        prior: Option<Rows>,
    ) -> Result<(Rows, OrderCheck), String> {
        spend(budget, self.query.nodes.len())?;
        if let Some(i) = self.cut {
            self.query.nodes[i] = Term::Num(s);
        }
        let mut rows = Rows::default();
        let mut order = Order::default();
        let mut check = OrderCheck::default();
        let mut pending = prior;
        solver::inspect_assignments(&self.query, p, budget, |pool, event, left| {
            match event {
                solver::Assignment::Split(mut split) => {
                    if let Some(old) = pending.as_ref() {
                        if !order.refill.is_empty() {
                            return Err("incomplete component block".into());
                        }
                        let block = self.certify(pool, &mut split, old, left, &mut order)?;
                        let slots = order.slots.capacity() * size_of::<(usize, usize)>();
                        check.scratch = check
                            .scratch
                            .max(slots + split.scratch() + order.slice_bytes);
                        if split.rows.is_none() {
                            check.accepted = true;
                        }
                        match block {
                            Block::Done => return Ok(ControlFlow::Break(())),
                            Block::Follow => {}
                            Block::Search => {
                                // Continue from this exact split, filling only
                                // the affected child in fresh traversal order.
                                check.accepted = false;
                                if let Some(group) = split.rows {
                                    order.refill = group;
                                } else {
                                    pending = None;
                                    order.slots = Vec::new();
                                }
                            }
                        }
                    }
                }
                solver::Assignment::Row(values) => {
                    if order.slots.is_empty() {
                        pending = None;
                    }
                    if values
                        .iter()
                        .all(|&(_, v)| !pool.negative(v) && pool.fits_bits(v, bits))
                    {
                        let row = self.choices[..self.width]
                            .iter()
                            .map(|&(i, _, _)| values[i].1);
                        if let Some(old) = pending.as_mut() {
                            let at = order.refill.next().ok_or("excess component row")?;
                            let start = order.slots[at].1 * self.width;
                            for (dest, x) in
                                old.values[start..start + self.width].iter_mut().zip(row)
                            {
                                *dest = x;
                            }
                            order.done += 1;
                        } else {
                            if rows.count == 0 {
                                rows.values.reserve_exact(self.width);
                            }
                            rows.count += 1;
                            rows.values.extend(row);
                        }
                    }
                }
            }
            Ok(ControlFlow::Continue(()))
        })?;
        if let Some(mut old) = pending {
            if old.count != order.done {
                return Err("incomplete component order".into());
            }
            // Every destination names its old row. Apply the final
            // permutation after all child blocks are resolved.
            for start in 0..old.count {
                let mut at = start;
                loop {
                    let from = std::mem::replace(&mut order.slots[at].1, at);
                    if from == start {
                        break;
                    }
                    spend(budget, 2 * self.width)?;
                    for j in 0..self.width {
                        old.values.swap(at * self.width + j, from * self.width + j);
                    }
                    at = from;
                }
            }
            rows = old;
        }
        Ok((rows, check))
    }
}

// An exact table can omit an intermediate definition. Recover only
// ancestors of the selected wire, identified by local declaration IDs.
#[derive(Clone, Copy)]
enum Read {
    Unused,
    Column(usize),
    Pending,
    Result(usize),
}

#[derive(Default)]
struct Slice {
    reads: Vec<Read>,
    steps: Vec<(Equation, Word)>,
}

impl Slice {
    fn bytes(&self) -> usize {
        self.reads.capacity() * size_of::<Read>()
            + self.steps.capacity() * size_of::<(Equation, Word)>()
    }

    fn prepare(
        &mut self,
        piece: &Piece,
        target: Id,
        n: usize,
        left: &mut usize,
    ) -> Result<bool, String> {
        let q = &piece.query;
        // The piece allocates all local wire IDs before its first goal.
        // Budget two passes over the local query. Reserve the map and
        // scan first. Charge row operations only for a complete slice.
        let Some(&wires) = q.setup.first() else {
            return Ok(false);
        };
        let scan = wires + piece.width + q.setup.len();
        let limit = (2 * q.nodes.len()).saturating_sub(scan) / n;
        if limit == 0 {
            return Ok(false);
        }
        spend(left, scan)?;
        self.reads.resize(wires, Read::Unused);
        if self.collect(piece, target, limit).is_none() {
            return Ok(false);
        }
        spend(left, n * self.steps.len())?;
        Ok(true)
    }

    fn collect(&mut self, piece: &Piece, target: Id, limit: usize) -> Option<()> {
        let q = &piece.query;
        if !matches!(q.nodes.get(target), Some(Term::Free)) {
            return None;
        }
        for (col, &(_, local, _)) in piece.choices[..piece.width].iter().enumerate() {
            *self.reads.get_mut(local)? = Read::Column(col);
        }
        *self.reads.get_mut(target)? = Read::Pending;
        let mut pending = 1usize;
        // A fresh ANF result follows its dependencies. Select it once
        // even if both operand ports or several consumers demand it.
        for &g in q.setup.iter().rev() {
            let Term::Define(id, rhs) = q.nodes[g] else {
                continue;
            };
            match self.reads.get(id)? {
                Read::Column(_) | Read::Unused => continue,
                Read::Result(_) => return None, // ambiguous destination
                Read::Pending => {}
            }
            if self.steps.len() == limit {
                return None;
            }
            let eq = Equation::from_anf(&q.nodes, id, rhs)?;
            self.reads[id] = Read::Result(self.steps.len());
            if self.steps.is_empty() {
                self.steps.reserve_exact(1);
            }
            self.steps.push((eq, zero()));
            pending -= 1;
            for &x in &eq.ports[..2] {
                match self.reads.get(x)? {
                    Read::Unused if !matches!(q.nodes[x], Term::Num(_)) => {
                        self.reads[x] = Read::Pending;
                        pending += 1;
                    }
                    Read::Result(_) => return None,
                    _ => {}
                }
            }
        }
        (pending == 0).then_some(())
    }

    fn value(&mut self, p: &mut Pool, q: &Query, row: &[Word]) -> Option<Word> {
        for i in (0..self.steps.len()).rev() {
            let read = |id: usize| match self.reads[id] {
                Read::Result(k) => Some(self.steps[k].1),
                Read::Column(k) => Some(row[k]),
                _ => match q.nodes[id] {
                    Term::Num(n) => Some(n),
                    _ => None,
                },
            };
            let eq = self.steps[i].0;
            let x = read(eq.ports[0])?;
            let y = read(eq.ports[1])?;
            self.steps[i].1 = evaluate(p, eq.op, x, y)?;
        }
        Some(self.steps[0].1)
    }
}

enum Block {
    Done,
    Follow,
    Search,
}

#[derive(Default)]
struct Order {
    // Positions in the final stream point into the old table. Never
    // move a tuple until every disjoint block has been resolved.
    slots: Vec<(usize, usize)>,
    refill: std::ops::Range<usize>,
    done: usize,
    slice_bytes: usize,
}

#[derive(Default)]
struct OrderCheck {
    accepted: bool,
    scratch: usize,
}

// The component owns the column order. A successful zero-column row
// contributes one choice to the product, unlike an empty answer.
#[derive(Default)]
struct Rows {
    count: usize,
    values: Vec<Word>,
}

type Key = (usize, Option<Word>);

struct Saved {
    // Ordered tables carry their last use. Filtering can preserve
    // membership but invalidate order, even for a key skipped this case.
    observed: Option<NonZeroUsize>,
    rows: Rc<Rows>,
}

enum Lookup {
    Ordered(Rc<Rows>),
    Search(Option<Rows>),
}

impl Saved {
    fn bytes(&self) -> usize {
        size_of::<Key>()
            + size_of::<Self>()
            + size_of::<Rows>()
            + 2 * size_of::<usize>()
            + self.rows.values.capacity() * size_of::<Word>()
    }
}

struct Answers {
    entries: HashMap<Key, Saved>,
    revision: usize,
    full: bool,
    used: usize,
    limit: usize,
}

impl Answers {
    fn new(pieces: &[Piece]) -> Self {
        // Budget two compiled layouts (see RELATIONS.md for sensitivity).
        // Allocator and hash table slack are extra.
        let mut limit = 0;
        for piece in pieces {
            limit += size_of::<Piece>()
                + piece.query.nodes.len() * size_of::<Term>()
                + piece.query.setup.len() * size_of::<Id>()
                + piece.choices.len() * size_of::<(usize, Id, Id)>();
        }
        Self {
            entries: HashMap::new(),
            revision: 0,
            full: false,
            used: 0,
            limit: 2 * limit,
        }
    }

    fn clear(&mut self) {
        self.entries.clear();
        self.full = false;
        self.used = 0;
    }

    fn advance(
        &mut self,
        pieces: &mut [Piece],
        pins: &[Option<Word>],
        (graph, cut): (&Graph, Id),
        required: &Shared,
        p: &mut Pool,
        budget: &mut usize,
    ) -> Result<(usize, usize), String> {
        // Use a deterministic bound independent of hash iteration order.
        let resident = self.used;
        let mut scratch = 0;
        let last = self.revision;
        self.revision += 1;
        for piece in pieces.iter_mut() {
            piece.classify(pins, graph, p, !self.entries.is_empty(), budget)?;
        }
        // A shared port is an input, never a stored choice. Its
        // incidence can extend beyond one piece, so a local filter
        // must not try to justify a change by checking sibling rows.
        for (&wire, uses) in required {
            let value = pins[wire].expect("missing shared input");
            for &(id, node) in uses {
                let piece = &mut pieces[id];
                if !matches!(piece.query.nodes[node], Term::Num(old) if old == value) {
                    piece.query.nodes[node] = Term::Num(value);
                    piece.change = Change::Other;
                }
            }
        }
        // Revalidate every table, including those skipped this time. Under
        // pressure also retire keys untouched in the preceding case. A long
        // ascending scan cannot evict the keys it will use again next time.
        let before = self.entries.len();
        let mut paid = Ok(());
        self.entries.retain(|&(id, key), saved| {
            let size = saved.bytes();
            let piece = &pieces[id];
            let keep = paid.is_ok()
                && (!self.full || saved.observed == NonZeroUsize::new(last))
                && match piece.change {
                    Change::Same => true,
                    Change::MorePins | Change::Narrower if saved.rows.count == 0 => true,
                    Change::Narrower | Change::MorePins | Change::Compare => {
                        let kept = Rc::get_mut(&mut saved.rows).is_some_and(|rows| {
                            let check = guard::filter(piece, graph, pins, (cut, key), p, rows);
                            scratch = scratch.max(check.scratch);
                            paid = spend(budget, check.spent);
                            check.complete
                        });
                        if saved.rows.count > 1 {
                            saved.observed = None;
                        }
                        kept
                    }
                    Change::Other => false,
                };
            self.used -= size;
            if keep {
                self.used += saved.bytes();
            }
            keep
        });
        paid?;
        for piece in pieces {
            piece.condition(pins);
        }
        self.full = false;
        Ok((before - self.entries.len(), resident + scratch))
    }

    fn get(&mut self, key: Key) -> Lookup {
        use std::collections::hash_map::Entry;
        let Entry::Occupied(mut item) = self.entries.entry(key) else {
            return Lookup::Search(None);
        };
        let entry = item.get_mut();
        if entry.observed.is_none() && entry.rows.count > 1 {
            let saved = item.remove();
            self.used -= saved.bytes();
            return Lookup::Search(Rc::try_unwrap(saved.rows).ok());
        }
        entry.observed = NonZeroUsize::new(self.revision);
        Lookup::Ordered(Rc::clone(&entry.rows))
    }

    fn save(&mut self, key: Key, rows: &Rc<Rows>) {
        let entry = Saved {
            observed: NonZeroUsize::new(self.revision),
            rows: Rc::clone(rows),
        };
        let cost = entry.bytes();
        if cost <= self.limit - self.used {
            self.entries.insert(key, entry);
            self.used += cost;
        } else if cost <= self.limit {
            self.full = true;
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{discovery, lf::Kernel, scalar::Graph};

    #[test]
    fn order_work_is_reserved_before_sorting() {
        use super::*;
        let text = "%rule p : between 11 200 X -> between 11 40 Y -> S=X*Y ->
              between 288 288 K -> K=S -> pair S\n\
            %query pair _";
        let mut k = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut k, false).unwrap();
        let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let cut = g.boundary[0];
        let mut piece = g
            .partition(cut)
            .unwrap()
            .iter()
            .map(|part| Piece::new(&g, part, cut, |_, _| false))
            .find(|p| p.width == 2)
            .unwrap();
        let mut p = k.pool().clone();
        let (rows, _) = piece
            .solve(&mut p, Word::small(288), 16, &mut 100_000, None)
            .unwrap();
        assert_eq!(rows.count, 4);
        let mut checked = false;
        solver::inspect_assignments(&piece.query, &mut p, &mut 100_000, |p, event, _| {
            let solver::Assignment::Split(mut split) = event else {
                panic!("expected a split")
            };
            let mut order = Order::default();
            let mut short = piece.width + rows.count;
            assert!(piece
                .certify(p, &mut split, &rows, &mut short, &mut order)
                .is_err());
            assert_eq!(order.slots.capacity(), 0);
            checked = true;
            Ok(ControlFlow::Break(()))
        })
        .unwrap();
        assert!(checked);
    }

    #[test]
    fn an_expensive_child_column_resumes_only_that_block() {
        use super::*;

        // A, B and C each place one row. Recovering the remaining
        // block's nonlinear column exceeds the local allowance. Reverse
        // the previous rows to expose a stale or misdirected write.
        let text = "%rule p : between 0 1 A -> between 0 1 B -> between 0 1 C ->
              between 0 12 Y -> between 0 8 Z ->
              between 0 2 (2-(Y+Z)*(Y+Z+1)) ->
              between 0 9 X -> between 0 10 V ->
              S=6*A+6*B+6*C+Y+Z+X+V ->
              between 6 6 K -> K=S -> cell S\n\
            %query cell _";
        let mut k = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut k, false).unwrap();
        let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let cut = g.boundary[0];
        let mut piece = g
            .partition(cut)
            .unwrap()
            .iter()
            .map(|part| Piece::new(&g, part, cut, |_, _| false))
            .find(|p| p.width == 7)
            .unwrap();
        let mut p = k.pool().clone();
        let mut cold = 100_000;
        let (rows, _) = piece
            .solve(&mut p, Word::small(6), 16, &mut cold, None)
            .unwrap();
        assert_eq!(rows.count, 22);
        let mut run = |left: &mut usize| {
            let old = Rows {
                count: rows.count,
                values: rows
                    .values
                    .chunks_exact(piece.width)
                    .rev()
                    .flatten()
                    .copied()
                    .collect(),
            };
            piece.solve(&mut p, Word::small(6), 16, left, Some(old))
        };
        let mut remaining = 100_000;
        let (actual, check) = run(&mut remaining).unwrap();
        assert!(rows.values == actual.values);
        assert!(!check.accepted && check.scratch > 0);
        assert!(
            remaining > cold,
            "a full restart would cost at least the cold traversal"
        );
        let mut short = 100_000 - remaining - 1;
        assert!(matches!(run(&mut short), Err(e) if e.contains("budget")));
    }

    #[test]
    fn guard_revisions_preserve_complete_records() {
        let edits: &[&[(usize, &str)]] = &[
            &[(1, "0")],
            &[(3, "1")],
            &[(1, "2")],
            &[(1, "4")],
            &[(3, "5")],
            &[(1, "65535")],
            &[(1, "1"), (2, "2")],
            &[(3, "0")],
        ];
        for body in [
            "between 2 4 X -> H<X -> S=X",
            "between 0 3 X -> X<H -> X!=H -> S=X*(3-X)",
            "between 0 3 X -> X<=H -> S=X+H",
            "between 0 3 X -> H<=X -> H!=0 -> S=X",
            "between 0 3 X -> H<S -> S=X",
            "between 65532 65535 X -> H!=X -> S=65535-X",
        ] {
            // H is named through either original argument. A simultaneously
            // fixed peer and all arithmetic uses must keep the actual pin.
            let text = format!(
                "%rule p : {body} -> between 0 4 Y -> S=Y -> join S H X H\n%query join _ P _ P"
            );
            let mut k = Kernel::new(100_000);
            let mut parser = discovery::parser(&text).unwrap();
            parser.run(&mut k, false).unwrap();
            let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
            let (a, b, c) = (
                &mut k.pool().clone(),
                &mut k.pool().clone(),
                &mut k.pool().clone(),
            );
            let mut hot = g.separator(a, 16, 0, &mut 100_000).unwrap();
            let mut cold = g.separator(b, 16, 0, &mut 100_000).unwrap();
            let mut direct = super::Plan {
                graph: &g,
                pool: c,
                bits: 16,
                method: super::cuts::Plan::Direct(Default::default()),
            };
            // Interrupt the first solve. The next pin can have the same
            // observed value, but a partial table proves no exclusion.
            let mut left = 100_000;
            cold.enumerate(edits[1], true, &mut left, |_, _| {})
                .unwrap();
            let mut short = 100_000 - left - 1;
            assert!(matches!(
                hot.enumerate(edits[1], false, &mut short, |_, _| {}),
                Err(e) if e.contains("budget")
            ));
            for &bindings in edits {
                let run = |plan: &mut super::Plan, fresh| {
                    let mut rows = vec![];
                    plan.enumerate(bindings, fresh, &mut 100_000, |p, row| {
                        rows.push(row.iter().map(|&w| p.show(w)).collect::<Vec<_>>())
                    })
                    .unwrap();
                    rows
                };
                let mut got = run(&mut hot, false);
                assert_eq!(got, run(&mut cold, true), "{body} {bindings:?}");
                let mut expected = run(&mut direct, true);
                expected.sort_unstable();
                got.sort_unstable();
                assert_eq!(got, expected, "{body} {bindings:?}");
            }
        }
    }

    #[test]
    fn stored_rows_skip_bound_choices_across_pin_layouts() {
        // H and K each have one possible value. Pinning either one
        // changes storage, even when the full records stay the same.
        let text = "%rule part : between 0 3 S -> between 0 3 X -> X<=S ->
              between 4 4 H -> X<H -> between 5 5 K -> X<K ->
              between 0 3 Y -> S=Y -> join S X H K\n\
            %query join _ _ _ _";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut pool = kernel.pool().clone();
        let mut plan = graph.separator(&mut pool, 16, 0, &mut 100_000).unwrap();
        // Compare the same complete set of keys without eviction.
        let super::cuts::Plan::Cut(join) = &mut plan.method else {
            unreachable!()
        };
        join.answers.limit = usize::MAX;
        let mut run = |pins: &[(usize, &str)]| {
            let mut records = Vec::new();
            let stats = plan
                .enumerate(pins, false, &mut 100_000, |_, row| {
                    records.push(row.to_vec())
                })
                .unwrap();
            (records, stats.retained)
        };
        let (rows, all) = run(&[]);
        assert_eq!(rows.len(), 10);
        for pin in [(2, "4"), (3, "5"), (2, "4")] {
            let (restored, used) = run(&[pin]);
            assert!(restored == rows);
            assert!(used < all);
        }
        let (both, used) = run(&[(2, "4"), (3, "5")]);
        assert!(both == rows);
        assert!(used < all);
        // The left table now has no unpinned choices.
        let (fixed, _) = run(&[(1, "0"), (2, "4"), (3, "5")]);
        assert_eq!(fixed.len(), 4);
        assert!(run(&[]).0 == rows);
    }

    #[test]
    fn projected_keys_keep_every_private_witness() {
        // The square guard has no private choices. At S=1 it contributes
        // no row, elsewhere one empty row. The two sums contribute all
        // ordered pairs independently, even when only S and H are visible.
        let text = "%rule split : between 0 3 S -> S*S!=1 ->
              between 0 3 I -> between 0 3 U -> I<H -> S=I+U ->
              between 0 3 J -> between 0 3 V -> S=J+V -> pair S H\n\
            %query pair _ _";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut p = kernel.pool().clone();
        let mut plan = graph.separator(&mut p, 16, 0, &mut 100_000).unwrap();
        for h in [4usize, 5, 1, 0, 6] {
            let mut records = std::collections::HashSet::new();
            let mut counts = [0; 4];
            plan.enumerate(&[(1, &h.to_string())], false, &mut 100_000, |_, row| {
                assert!(records.insert(row.to_vec()));
                assert_eq!(row[graph.boundary[1]].index_value(), Some(h));
                counts[row[graph.boundary[0]].index_value().unwrap()] += 1;
            })
            .unwrap();
            for (s, &count) in counts.iter().enumerate() {
                let expected = if s == 1 { 0 } else { h.min(s + 1) * (s + 1) };
                assert_eq!(count, expected, "s={s} h={h}");
            }
        }
    }

    #[test]
    fn shared_residues_follow_live_pins_without_operand_bounds() {
        // X+Y is 8 and 11-H modulo 6. Neither A nor U has a direct bound.
        let text = "%rule r : between 0 12 X -> between 0 12 Y -> between 2 3 H ->
              D=6-H -> I=1+X -> J=12-Y -> X+6*A=8-Y -> I+6*U=J-H ->
              r X Y A U I J H D\n\
            %query r _ _ _ _ _ _ _ _";
        let mut k = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut k, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut pool = k.pool().clone();
        let cases = [vec![(7, "4")], vec![(6, "3")], vec![(6, "2")]];
        let mut plan = graph
            .automatic(&mut pool, 16, &cases, &mut 100_000)
            .unwrap();
        let mut baseline = k.pool().clone();
        let mut direct = graph
            .automatic(&mut baseline, 16, &[], &mut 100_000)
            .unwrap();
        let run = |plan: &mut super::Plan, pins: &[(usize, &str)]| {
            let mut budget = 100_000;
            let mut rows = vec![];
            plan.enumerate(pins, false, &mut budget, |_, row| rows.push(row.to_vec()))
                .unwrap();
            (rows, 100_000 - budget)
        };
        for (i, pins) in cases.iter().enumerate() {
            let (expected, cost) = run(&mut direct, pins);
            let (rows, spent) = run(&mut plan, pins);
            assert!(rows == expected);
            if i == 1 {
                assert_eq!(rows.len(), 12);
                assert_eq!(spent, cost);
            } else {
                assert!(rows.is_empty());
                assert!(spent < cost, "no pruning at {pins:?}");
            }
        }
        // Reusing a plan past its batch must fall back even on a previous
        // contradiction. Dropping the pin restores the full witness stream.
        for pins in [&cases[0][..], &[], &cases[1]] {
            assert!(run(&mut plan, pins) == run(&mut direct, pins));
        }

        // More calls than the absolute component credit, even at one unit
        // per check. Funding must run out *within* this declared batch.
        let repeats = vec![cases[0].clone(); 16 * 64 + 1];
        let mut pool = k.pool().clone();
        let mut long = graph
            .automatic(&mut pool, 16, &repeats, &mut 100_000)
            .unwrap();
        let dead = run(&mut direct, &cases[0]);
        assert!(run(&mut long, &cases[0]).1 < dead.1);
        // No current pin, despite the forecast. Never reuse a prior value.
        assert!(run(&mut long, &[]) == run(&mut direct, &[]));
        assert!(repeats[2..].iter().any(|pins| run(&mut long, pins) == dead));
        assert!(run(&mut long, &cases[0]) == dead);
        assert!(run(&mut long, &cases[1]) == run(&mut direct, &cases[1]));
    }

    #[test]
    fn fuel_bounds_one_traversal() {
        // A literal equality settles S early. The product admits a private
        // split, including many different partitions with the same support.
        for (auto, expected, body) in [
            (true, 1, "between 0 14 S -> X<=S -> Y<=S -> S=0"),
            (true, 30, "between 0 3 S -> X<=S -> Y<=S"),
            (
                true,
                50,
                "between 0 1 S -> between 0 1 T ->
                between 0 4 X -> X!=S -> X!=T -> between 0 4 Y -> Y!=S -> Y!=T",
            ),
            (
                false,
                1,
                "between 31 62 X -> S=X*(62-X) -> S=31*X -> S=Y -> between 961 1115 Y",
            ),
        ] {
            let text = format!("%rule p : {body} -> join S\n%query join _");
            let mut k = Kernel::new(100_000);
            let mut parser = discovery::parser(&text).unwrap();
            parser.run(&mut k, false).unwrap();
            let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
            let run = |cap, cases| -> Result<_, String> {
                let p = &mut k.pool().clone();
                let mut left = cap;
                let mut plan = if auto {
                    graph.automatic(p, 16, &[], &mut left)?
                } else {
                    graph.separator(p, 16, 0, &mut left)?
                };
                let mut rows = vec![];
                for _ in 0..cases {
                    plan.enumerate(&[], false, &mut left, |_, row| rows.push(row.to_vec()))?;
                }
                Ok((cap - left, plan.wire(), rows))
            };
            let full = run(usize::MAX, 1).unwrap();
            assert_eq!(full.2.len(), expected);
            assert!(run(full.0, 1).unwrap() == full);
            for cap in 0..full.0 {
                assert!(run(cap, 1).is_err(), "cheaper plan at {cap} for {body}");
            }
            let twice = run(usize::MAX, 2).unwrap();
            assert!(run(twice.0, 2).unwrap() == twice);
        }
    }

    #[test]
    fn exhaustion_drops_partial_answers_and_eviction_preserves_the_join() {
        // Values outside the inline representation exercise the lifetime
        // of the pool used by the keys as well as the pinned coordinates.
        let base = format!("1{}", "0".repeat(80));
        let text = format!(
            "%rule r : between 0 3 X -> S=X*X+{base} -> between 0 6 Y -> S=Y+K -> pair S K\n\
            %query pair _ _"
        );
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(&text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut p = kernel.pool().clone();
        let mut plan = graph.separator(&mut p, 320, 0, &mut 100_000).unwrap();
        let pins = [(1, base.as_str())];
        let mut expected = Vec::new();
        let mut remaining = 100_000;
        plan.enumerate(&pins, true, &mut remaining, |_, row| {
            expected.push(row.to_vec())
        })
        .unwrap();
        assert_eq!(expected.len(), 3);
        let mut plan = graph.separator(&mut p, 320, 0, &mut 100_000).unwrap();
        let mut prefix = 0;
        let mut short = 100_000 - remaining - 1;
        assert!(plan
            .enumerate(&pins, false, &mut short, |_, _| prefix += 1)
            .is_err());
        assert!(prefix > 0);

        fn answers<'p>(plan: &'p mut super::Plan) -> &'p mut super::Answers {
            let super::cuts::Plan::Cut(join) = &mut plan.method else {
                unreachable!()
            };
            &mut join.answers
        }
        let allowance = answers(&mut plan).limit;
        for limit in [allowance, allowance / 2, 0] {
            answers(&mut plan).limit = limit;
            for repeated in [false, true] {
                let mut actual = Vec::new();
                let report = plan
                    .enumerate(&pins, false, &mut 100_000, |_, row| {
                        actual.push(row.to_vec())
                    })
                    .unwrap();
                assert!(actual == expected);
                assert!(report.retained <= limit);
                if !repeated || limit == 0 {
                    assert_eq!(report.hits, 0);
                } else if limit == allowance && report.exclusions > expected.len() {
                    assert!(report.empty_hits > 0);
                }
            }
            answers(&mut plan).clear();
        }
    }

    #[test]
    fn unresolved_case_cannot_populate_the_cache() {
        let text = "%rule r : between 0 3 X -> between 0 3 Y -> S=X -> S=Y -> P*Q=0 -> pair S P\n%query pair _ _";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut p = kernel.pool().clone();
        let mut budget = 100_000;
        let mut plan = graph.separator(&mut p, 16, 0, &mut budget).unwrap();
        let mut run = |value| plan.enumerate(&[(1, value)], false, &mut budget, |_, _| {});
        assert_eq!(run("1").unwrap().witnesses, 4);
        assert!(run("0").is_err());
        let restored = run("1").unwrap();
        assert_eq!(restored.witnesses, 4);
        assert_eq!(restored.work.reuses, 0);
        assert_eq!(restored.hits, 0);
    }
}

#[cfg(test)]
#[path = "columns.rs"]
mod columns;
