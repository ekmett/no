//! At a fixed separator value, the assignment set is the product of the
//! component assignment sets. No other private coordinate may be shared.
//! Approximate projections only exclude values; every survivor goes through
//! the exact component solvers and full reconstruction on the original graph.
use super::*;
use crate::solver;
use std::fmt;
use std::mem::size_of;
use std::ops::ControlFlow;
use std::rc::Rc;

#[derive(Default)]
pub struct Stats {
    components: usize,
    pub(super) interval: usize,
    residues: usize,
    pub(super) exclusions: usize,
    pub(super) work: projection::Work,
    pub(super) searches: usize,
    hits: usize,
    empty_hits: usize,
    evictions: usize,
    retained: usize,
    witnesses: usize,
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.components == 0 {
            return write!(f, "witnesses={}", self.witnesses);
        }
        write!(
            f,
            "components={} interval={} residues={} exclusions={} searches={} hits={} empty_hits={} evictions={} retained={} witnesses={} {}",
            self.components,
            self.interval,
            self.residues,
            self.exclusions,
            self.searches,
            self.hits,
            self.empty_hits,
            self.evictions,
            self.retained,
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
    join: Option<Join<'g, 'a>>,
}

struct Join<'g, 'a> {
    pieces: Vec<Piece>,
    cache: projection::Cache<'g, 'a>,
    answers: Answers,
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
        let (_, factors) = parts.split_last().unwrap();
        let pieces = factors
            .iter()
            .map(|part| Piece::new(self, part, cut))
            .collect::<Vec<_>>();
        let cache = projection::Cache::new(self, pool, bits, cut, parts);
        let answers = Answers::new(&pieces);
        Ok(Plan {
            pool,
            graph: self,
            bits,
            join: Some(Join {
                pieces,
                cache,
                answers,
            }),
        })
    }

    // Choose once across the batch. A coordinate supplied through any
    // argument position in any case cannot serve as the separator.
    pub fn automatic<'g>(
        &'g self,
        pool: &'g mut Pool,
        bits: usize,
        arguments: impl Iterator<Item = usize>,
        budget: &mut usize,
    ) -> Result<Plan<'g, 'a>, String> {
        spend(budget, self.wires.len() + self.factors.len())?;
        let mut pinned = vec![false; self.wires.len()];
        for arg in arguments {
            let &id = self.boundary.get(arg).ok_or("case argument out of range")?;
            pinned[id] = true;
        }
        match cuts::reuse_cut(self, pool, &pinned) {
            Some(cut) => self.separator_at(pool, bits, cut, budget),
            None => Ok(Plan {
                graph: self,
                pool,
                bits,
                join: None,
            }),
        }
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
        self.join.as_ref().map(|j| j.cache.scope().2)
    }

    pub fn description(&self) -> String {
        let Some(cut) = self.wire() else {
            return "direct ".into();
        };
        if let Some(arg) = self.graph.boundary.iter().position(|&id| id == cut) {
            format!("separator argument={} ", arg + 1)
        } else {
            format!("separator hidden wire={cut} ")
        }
    }

    pub fn enumerate(
        &mut self,
        bindings: &[(usize, &str)],
        cold: bool,
        budget: &mut usize,
        visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        let graph = self.graph;
        let cut = self.wire();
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
        let Some(join) = &mut self.join else {
            let mut query = graph.query();
            for (node, n) in query.nodes.iter_mut().zip(pins) {
                if let Some(value) = n {
                    *node = Term::Num(value);
                }
            }
            return graph.complete(self.pool, self.bits, &query, budget, visit);
        };
        if cold {
            join.cache.clear();
            join.answers.clear();
        }
        let result = join.solve(self.pool, &pins, cold, budget, visit);
        if result.is_err() {
            join.cache.clear();
            join.answers.clear();
        }
        result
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
        let evictions = self
            .answers
            .advance(pieces, &inputs, graph, cut, p, budget)?;
        let mut stats = Stats {
            components: pieces.len(),
            interval: projection.interval,
            residues: projection.residues,
            exclusions: projection.candidates.len(),
            work: projection.work,
            searches: 0,
            hits: 0,
            empty_hits: 0,
            evictions,
            retained: 0,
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
            if !graph.permits(p, guards, s) {
                continue;
            }
            for (id, piece) in pieces.iter_mut().enumerate() {
                // A disconnected component is independent of the cut.
                if piece.cut.is_none() && active[id].count != 0 {
                    continue;
                }
                let key = (id, piece.cut.map(|_| s));
                spend(budget, 1)?;
                let rows = if let Some(saved) = self.answers.get(key) {
                    stats.hits += 1;
                    stats.empty_hits += usize::from(saved.count == 0);
                    saved
                } else {
                    let rows = Rc::new(piece.solve(p, s, bits, budget)?);
                    stats.searches += 1;
                    if !cold {
                        self.answers.save(key, &rows);
                    }
                    rows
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
                if !cursor
                    .iter_mut()
                    .zip(active.iter())
                    .rev()
                    .any(|(at, part)| {
                        *at += 1;
                        if *at < part.count {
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
        stats.retained = self.answers.used;
        Ok(stats)
    }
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
    Other,
}

fn narrows(
    graph: &Graph,
    p: &Pool,
    v: Id,
    old: Option<Word>,
    new: Option<Word>,
    budget: &mut usize,
) -> Result<bool, String> {
    let Some(a) = old else { return Ok(true) };
    let Some(b) = new else { return Ok(false) };
    // For either x < y or x ≤ y, tightening can only raise x or lower y.
    let rises = p.less(a, b);
    let tighter = |x, y| (x != v || rises) && (y != v || !rises);
    let edges = &graph.wires[v].incident;
    spend(budget, edges.len())?;
    Ok(edges.iter().all(|&i| match graph.factors[i].relation {
        Relation::Domain(..) => true,
        Relation::Less(_, [x, y]) | Relation::AtMost([x, y]) => tighter(x, y),
        Relation::Between([lo, hi, x]) => tighter(lo, x) && tighter(x, hi),
        _ => false,
    }))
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
                if !reuse || !narrows(graph, p, v, old, pins[v], budget)? {
                    self.change = Change::Other;
                    break;
                }
                if old.is_none() {
                    self.change = Change::MorePins;
                } else if self.change == Change::Same {
                    self.change = Change::Narrower;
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

    // Stable guard positions allow rechecking the complete table in
    // its old layout. Unknown reads and a second survivor both require
    // a new traversal. The order of two survivors can depend on the pin.
    fn filter(
        &self,
        pins: &[Option<Word>],
        graph: &Graph,
        boundary: (Id, Option<Word>),
        p: &mut Pool,
        rows: &mut Rows,
        work: &mut usize,
    ) -> Option<()> {
        let mut survivor = None;
        let pinned = &self.choices[self.width..];
        'row: for index in 0..rows.count {
            let base = index * self.width;
            *work = work.checked_sub(pinned.len())?;
            for &(_, local, v) in pinned {
                if matches!(self.query.nodes[local], Term::Num(old) if pins[v] == Some(old)) {
                    continue;
                }
                for &i in &graph.wires[v].incident {
                    let r = graph.factors[i].relation;
                    let mut args = [zero(); 3];
                    *work = work.checked_sub(r.ports().len())?;
                    for (&id, x) in r.ports().iter().zip(&mut args) {
                        *x = if id == boundary.0 {
                            boundary.1?
                        } else if let Some(n) = pins[id] {
                            n
                        } else if let Source::Constant(n) = graph.wires[id].source {
                            n
                        } else {
                            *work = work.checked_sub(self.width)?;
                            let column = self.choices[..self.width]
                                .iter()
                                .position(|&(_, _, w)| w == id)?;
                            rows.values[base + column]
                        };
                    }
                    if !r.holds(p, args) {
                        continue 'row;
                    }
                }
            }
            if survivor.replace(base).is_some() {
                return None;
            }
        }
        if let Some(base) = survivor {
            if rows.count > 1 {
                *work = work.checked_sub(self.width)?;
                // Release the wider table before accounting for the survivor.
                rows.values = rows.values[base..base + self.width].to_vec();
                rows.count = 1;
            }
        } else {
            *rows = Rows::default();
        }
        Some(())
    }

    fn solve(
        &mut self,
        p: &mut Pool,
        s: Word,
        bits: usize,
        budget: &mut usize,
    ) -> Result<Rows, String> {
        spend(budget, self.query.nodes.len())?;
        if let Some(i) = self.cut {
            self.query.nodes[i] = Term::Num(s);
        }
        let mut rows = Rows::default();
        solver::assignments(&self.query, p, budget, |pool, values, _| {
            if values
                .iter()
                .all(|&(_, v)| !pool.negative(v) && pool.fits_bits(v, bits))
            {
                if rows.count == 0 {
                    rows.values.reserve_exact(self.width);
                }
                rows.count += 1;
                rows.values.extend(
                    self.choices[..self.width]
                        .iter()
                        .map(|&(i, _, _)| values[i].1),
                );
            }
            Ok(ControlFlow::Continue(()))
        })?;
        // Only exhaustion certifies even an empty result.
        Ok(rows)
    }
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
    observed: usize,
    rows: Rc<Rows>,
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
        graph: &Graph,
        cut: Id,
        p: &mut Pool,
        budget: &mut usize,
    ) -> Result<usize, String> {
        let last = self.revision;
        self.revision += 1;
        for piece in pieces.iter_mut() {
            piece.classify(pins, graph, p, !self.entries.is_empty(), budget)?;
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
                && (!self.full || saved.observed == last)
                && match piece.change {
                    Change::Same => true,
                    Change::Narrower if saved.rows.count != 0 => {
                        // Cap the probe at the cost of instantiating a fresh
                        // query. The caller's remaining fuel cannot pick a path.
                        let setup = piece.query.nodes.len();
                        let mut work = setup;
                        let kept = Rc::get_mut(&mut saved.rows).and_then(|rows| {
                            piece.filter(pins, graph, (cut, key), p, rows, &mut work)
                        });
                        paid = spend(budget, setup - work);
                        kept.is_some()
                    }
                    Change::MorePins | Change::Narrower => saved.rows.count == 0,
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
        Ok(before - self.entries.len())
    }

    fn get(&mut self, key: Key) -> Option<Rc<Rows>> {
        let entry = self.entries.get_mut(&key)?;
        entry.observed = self.revision;
        Some(Rc::clone(&entry.rows))
    }

    fn save(&mut self, key: Key, rows: &Rc<Rows>) {
        let entry = Saved {
            observed: self.revision,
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
                "%rule p : {body} -> between 0 4 Y -> S=Y -> join S H X H. %query join _ P _ P."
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
                join: None,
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
                    between 0 3 Y -> S=Y -> join S X H K. %query join _ _ _ _.";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut pool = kernel.pool().clone();
        let mut plan = graph.separator(&mut pool, 16, 0, &mut 100_000).unwrap();
        // Compare the same complete set of keys without eviction.
        plan.join.as_mut().unwrap().answers.limit = usize::MAX;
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
                    between 0 3 J -> between 0 3 V -> S=J+V -> pair S H.
                    %query pair _ _.";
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
    fn fuel_bounds_one_traversal() {
        // A literal equality settles S early. The product admits a private
        // split, including many different partitions with the same support.
        for (auto, expected, body) in [
            (true, 1, "between 0 14 S -> X<=S -> Y<=S -> S=0"),
            (true, 30, "between 0 3 S -> X<=S -> Y<=S"),
            (
                false,
                1,
                "between 31 62 X -> S=X*(62-X) -> S=31*X -> S=Y -> between 961 1115 Y",
            ),
        ] {
            let text = format!("%rule p : {body} -> join S. %query join _.");
            let mut k = Kernel::new(100_000);
            let mut parser = discovery::parser(&text).unwrap();
            parser.run(&mut k, false).unwrap();
            let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
            let run = |cap, cases| -> Result<_, String> {
                let p = &mut k.pool().clone();
                let mut left = cap;
                let mut plan = if auto {
                    graph.automatic(p, 16, std::iter::empty(), &mut left)?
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
        let text = format!("%rule r : between 0 3 X -> S=X*X+{base} -> between 0 6 Y -> S=Y+K -> pair S K. %query pair _ _.");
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

        let allowance = plan.join.as_ref().unwrap().answers.limit;
        for limit in [allowance, allowance / 2, 0] {
            plan.join.as_mut().unwrap().answers.limit = limit;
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
            plan.join.as_mut().unwrap().answers.clear();
        }
    }

    #[test]
    fn unresolved_case_cannot_populate_the_cache() {
        let text = "%rule r : between 0 3 X -> between 0 3 Y -> S=X -> S=Y -> P*Q=0 -> pair S P. %query pair _ _.";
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
