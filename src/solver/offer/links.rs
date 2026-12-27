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
    needs_shift: bool,
}

#[derive(Default)]
pub(super) struct Window {
    pub bounds: (Option<Word>, Option<Word>),
    pub exclusions: Vec<Word>,
    pub anchor: Option<Word>,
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
    touched: &[bool],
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
    let mut may_shift = false;
    for (i, (ty, tests)) in rows.iter_mut().enumerate() {
        let vertex = &mut nodes[i];
        vertex.linked = touched.get(i).copied().unwrap_or(false);
        if *ty == crate::lf::NAT {
            vertex.domain.lower(pool, zero());
        } else {
            vertex.domain.signed();
        }
        let mut w = 1;
        for test in tests.iter_mut() {
            match test {
                Point(n, _) => *n = copy(k, pool, None, &mut w, *n)?,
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
        may_shift |= !vertex.domain.bounded_below();
    }
    // A grounded singleton can contribute one exclusion to its peer.
    // Snapshot first, so disequalities never trigger iterative closure.
    let mut extra = vec![Vec::new(); nodes.len()];
    let mut peer_checks = Vec::new();
    for &(a, b) in &unequal {
        if rows[a].0 == crate::lf::INT
            && (nodes[a].domain.endpoints().is_none() || nodes[b].domain.endpoints().is_none())
        {
            nodes[a].linked = true;
            nodes[b].linked = true;
            peer_checks.push((a, b));
        }
        for (i, j) in [(a, b), (b, a)] {
            if let Some((lo, hi)) = nodes[i].domain.endpoints() {
                if lo == hi && !nodes[i].holes.contains(&lo) {
                    extra[j].push(lo);
                    nodes[j].linked = true;
                }
            }
        }
    }
    let may_shift = may_shift || !peer_checks.is_empty();
    for i in 0..nodes.len() {
        nodes[i].holes.extend(&extra[i]);
        // Mixed signed components use topological positions as literal
        // proposals. Keep equal-priority successors in source order.
        let degree = nodes[i].outgoing.len();
        if may_shift && rows[i].0 == crate::lf::INT && degree > 1 {
            k.charge(degree.saturating_mul(degree.ilog2() as usize + 2));
            k.check_budget()?;
            nodes[i].outgoing.sort_unstable();
        }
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
    let mut needs_shift = false;
    for &i in order.iter().rev() {
        let mut next_low = None;
        for m in 0..nodes[i].outgoing.len() {
            let j = nodes[i].outgoing[m];
            if nodes[j].incoming == 0 {
                if !nodes[i].domain.bounded_below() {
                    if let Some(lo) = nodes[j].domain.limits().0 {
                        charge(k, pool, lo)?;
                        if next_low.is_none_or(|n| pool.less(lo, n)) {
                            next_low = Some(lo);
                        }
                    }
                }
                if let Some(hi) = nodes[j].domain.limits().1 {
                    charge(k, pool, hi)?;
                    nodes[i].domain.compare(pool, "<", false, hi);
                }
            }
        }
        nodes[i].adjust(k, pool, false)?;
        let bounds = nodes[i].domain.limits();
        // Lower endpoints already agree along every strict edge.
        // With no lower endpoint the old proposal uses the upper.
        // Only a missing value or a clash needs a common translation.
        if bounds.0.is_none()
            && bounds
                .1
                .is_none_or(|hi| next_low.is_some_and(|lo| !pool.less(hi, lo)))
        {
            nodes[i].needs_shift = true;
            needs_shift = true;
        }
        if !nodes[i].domain.empty(pool) && (bounds != (None, None) || !extra[i].is_empty()) {
            result[i] = Some(Window {
                bounds,
                exclusions: std::mem::take(&mut extra[i]),
                anchor: None,
            });
        }
    }
    // A one-sided disequality can start both requests on the
    // same endpoint. Full finite windows already contain every rank.
    for (a, b) in peer_checks {
        if a == b || nodes[a].needs_shift || nodes[b].needs_shift {
            continue;
        }
        let (l, h) = nodes[a].domain.limits();
        let (r, t) = nodes[b].domain.limits();
        if l.is_some() && h.is_some() && r.is_some() && t.is_some() {
            continue;
        }
        k.tick()?;
        if l.or(h) == r.or(t) {
            nodes[a].needs_shift = true;
            needs_shift = true;
        }
    }
    if needs_shift {
        translate(k, pool, &nodes, &order, &unequal, &mut result)?;
    }
    Ok(result)
}

// Assigning distinct topological positions within a signed component
// satisfies every strict edge and every non-reflexive disequality. Each
// literal hole rules out at most one common shift of those positions.
fn translate(
    k: &mut Kernel,
    pool: &mut Pool,
    nodes: &[Vertex],
    order: &[usize],
    unequal: &[(usize, usize)],
    result: &mut [Option<Window>],
) -> Result<(), String> {
    let size = nodes
        .len()
        .saturating_add(unequal.len())
        .saturating_add(nodes.iter().map(|v| v.outgoing.len()).sum::<usize>());
    k.charge(size.saturating_mul(5));
    k.check_budget()?;
    let mut adjacent = vec![Vec::new(); nodes.len()];
    for (i, v) in nodes.iter().enumerate() {
        for &j in &v.outgoing {
            adjacent[j].push(i);
        }
    }
    for &(i, j) in unequal {
        adjacent[i].push(j);
        adjacent[j].push(i);
    }
    // Group by weak connectivity, then retain the order of the
    // existing forward pass. Cycles cannot supply arithmetic anchors.
    let mut owner = vec![None; nodes.len()];
    let mut groups: Vec<Option<Vec<usize>>> = vec![None; nodes.len()];
    let mut todo = Vec::new();
    for &root in order {
        if owner[root].is_some() || !nodes[root].needs_shift {
            continue;
        }
        owner[root] = Some(root);
        groups[root] = Some(Vec::new());
        todo.push(root);
        while let Some(i) = todo.pop() {
            let v = &nodes[i];
            if v.incoming != 0 || v.domain.empty(pool) {
                groups[root] = None;
            }
            for &j in v.outgoing.iter().chain(&adjacent[i]) {
                if i == j {
                    groups[root] = None;
                }
                if owner[j].is_none() {
                    owner[j] = Some(root);
                    todo.push(j);
                }
            }
        }
    }
    // Bounded vertices with only disequalities have no strict
    // predecessor or successor. Append such peers in source order.
    let isolated = (0..nodes.len()).filter(|&i| !nodes[i].linked);
    for i in order.iter().copied().chain(isolated) {
        if let Some(group) = owner[i].and_then(|root| groups[root].as_mut()) {
            group.push(i);
        }
    }
    for group in groups.into_iter().flatten() {
        let mut shifts = Domain::default();
        shifts.signed();
        let mut count = 0;
        // A translation s proposes s+i at position i. Transfer the
        // actual bounds to s before choosing any trial value.
        for (pos, &i) in group.iter().enumerate() {
            let (lo, hi) = nodes[i].domain.limits();
            let offset = Word::small(pos);
            if let Some(mut n) = lo {
                charge(k, pool, n)?;
                pool.sub(&mut n, offset);
                shifts.lower(pool, n);
            }
            if let Some(mut n) = hi {
                charge(k, pool, n)?;
                pool.sub(&mut n, offset);
                shifts.upper(pool, n);
            }
            count += nodes[i].holes.len();
        }
        // Shift a centered window of count+1 points inside the legal
        // interval. Each hole forbids at most one shift. If the interval
        // is narrower than that window, inspect the entire interval.
        let mut center = zero();
        pool.sub(&mut center, Word::small(group.len() / 2));
        let span = Word::small(count);
        let (lo, hi) = shifts.limits();
        let mut start = center;
        if let Some(mut h) = hi {
            pool.sub(&mut h, span);
            if pool.less(h, start) {
                start = h;
            }
        }
        if let Some(l) = lo.filter(|&l| pool.less(start, l)) {
            start = l;
        }
        let mut end = start;
        pool.add(&mut end, span);
        if let Some(h) = hi.filter(|&h| pool.less(h, end)) {
            end = h;
        }
        let exact = if shifts.empty(pool) {
            None
        } else {
            free_shift(k, pool, nodes, &group, count, start, end)?
        };
        let mut value = if let Some(n) = exact {
            n
        } else {
            let mut end = center;
            pool.add(&mut end, span);
            let Some(n) = free_shift(k, pool, nodes, &group, count, center, end)? else {
                continue;
            };
            n
        };
        // If no single translation fits, clamping preserves strict
        // edges because both sets of propagated endpoints respect them.
        // Endpoints skip holes. Distinct values may coincide after
        // clamping, so a disequality still needs concrete checking.
        for i in group {
            let (lo, hi) = nodes[i].domain.limits();
            let mut n = value;
            if let Some(l) = lo.filter(|&l| pool.less(n, l)) {
                n = l;
            }
            if let Some(h) = hi.filter(|&h| pool.less(h, n)) {
                n = h;
            }
            result[i].get_or_insert_with(Window::default).anchor = Some(n);
            pool.add(&mut value, one());
        }
    }
    Ok(())
}

fn free_shift(
    k: &mut Kernel,
    pool: &mut Pool,
    nodes: &[Vertex],
    group: &[usize],
    count: usize,
    start: Word,
    end: Word,
) -> Result<Option<Word>, String> {
    let width = width_of(pool, start).max(width_of(pool, end));
    let cost = count
        .saturating_mul(count.max(1).ilog2() as usize + 4)
        .saturating_add(group.len().saturating_mul(3));
    k.charge(cost.saturating_mul(width));
    k.check_budget()?;
    let mut cuts = Vec::with_capacity(count);
    for (pos, &i) in group.iter().enumerate() {
        if nodes[i].holes.is_empty() {
            continue;
        }
        let offset = Word::small(pos);
        let mut lo = start;
        let mut hi = end;
        pool.add(&mut lo, offset);
        pool.add(&mut hi, offset);
        for &n in &nodes[i].holes {
            charge(k, pool, n)?;
            if !pool.less(n, lo) && !pool.less(hi, n) {
                let mut hole = n;
                pool.sub(&mut hole, offset);
                cuts.push((hole, hole));
            }
        }
    }
    Ok(RankedRuns::first_excluding(
        pool,
        (start, end),
        cuts.into_iter(),
    ))
}
