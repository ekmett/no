//! Exact cover of a closed permutation store. One row (wire, value)
//! covers its wire and that value in every group containing the wire.
//! Thus a cover assigns each wire once and uses each missing value once.
//! Conversely every simultaneous solution selects just those rows.
use super::{Constraints, Goal, Id, State, Step};

// The private trial can be discarded even halfway through a splice.
// A failed withdrawal does no work. Only exhausting the whole search
// tree, including all undone rows, establishes infeasibility.
struct Work(usize);

impl Work {
    fn take(&mut self, n: usize) -> Option<()> {
        self.0 = self.0.checked_sub(n)?;
        Some(())
    }
}

pub(super) fn first(s: &State, c: &Constraints, left: &mut usize) -> Option<Step> {
    if c.groups.len() < 2 || c.bounds.is_empty() || c.groups.len() > *left {
        return None;
    }
    // One ordinary choice already scans all delayed cells. Charge one
    // additional step per such volume of matrix work, even on interruption.
    let scan = c.natural_guards + c.groups.iter().map(|g| g.size).sum::<usize>();
    let mut work = Work(*left - c.groups.len());
    let mixed = c.groups.len() + c.natural_guards != s.delayed.len();
    let result = if mixed && !scalar_remainder(s, c, &mut work) {
        None
    } else {
        Matrix::build(c, mixed, &mut work).and_then(|mut matrix| matrix.search(&mut work))
    };
    *left -= (*left - work.0).div_ceil(scan);
    match result? {
        None => Some(Step::Fail),
        // Dropping guards is a relaxation even if they share variables:
        // every joint solution induces a cover. A cover alone need not
        // satisfy a single omitted guard, so keep all ordinary choices.
        Some(_) if mixed => None,
        Some(row) if super::within_limits(s.heap.len() + row.len(), 0) => Some(Step::Cover(row)),
        Some(_) => None,
    }
}

// Collection records complete groups in delayed-goal order. Permit the
// same fixed scalar ports used by scalar search, including aliases. Leave
// open lists, callbacks and unresolved structural equations untouched.
fn scalar_remainder(s: &State, c: &Constraints, work: &mut Work) -> bool {
    let mut groups = c.groups.iter().peekable();
    for &goal in &s.delayed {
        let Goal::Run(id) = goal else { return false };
        if work.take(1).is_none() {
            return false;
        }
        if groups.next_if(|g| g.goal == id).is_none() && !s.scalar_goal(s.get(id)) {
            return false;
        }
    }
    groups.next().is_none()
}

struct Column {
    prev: usize,
    next: usize,
    size: usize,
}

struct Node {
    up: usize,
    down: usize,
    column: usize,
    row: usize,
}

// Rows never move. Only the active column list and the vertical lists
// need dancing links. Header c is also node c in its vertical list.
struct Row {
    nodes: std::ops::Range<usize>,
    choice: (Id, usize),
}

struct Matrix {
    #[cfg(all(test, feature = "bench"))]
    trace: Option<incidence::Trace>,
    columns: Vec<Column>,
    nodes: Vec<Node>,
    rows: Vec<Row>,
}

impl Matrix {
    fn build(c: &Constraints, mixed: bool, work: &mut Work) -> Option<Self> {
        let mut open = 0;
        let mut count = 0;
        for group in &c.groups {
            work.take(1)?;
            if !(1..=64).contains(&group.size) {
                return None;
            }
            let free = group.free.len();
            if free > 1 {
                open += free;
            }
            count += free;
        }
        // A mixed store can also bound unrelated variables. Only the
        // distinct roots of permutation ports get primary wire columns.
        let projected = if mixed {
            if open == 0 || !super::within_limits(count, 0) {
                return None;
            }
            work.take(count * (2 + count.ilog2() as usize))?;
            let mut ids = Vec::with_capacity(count);
            for group in &c.groups {
                ids.extend_from_slice(&group.free);
            }
            ids.sort_unstable();
            ids.dedup();
            Some(ids)
        } else {
            None
        };
        let n = projected.as_ref().map_or(c.bounds.len(), Vec::len);
        count += n;
        // More ports in nontrivial groups than distinct wires guarantees
        // interaction. Independent and nearly finished groups stay cheap.
        if open <= n {
            return None;
        }
        if !super::within_limits(count + 1, 0) {
            return None;
        }
        work.take(count + 1)?;
        let wires = projected.unwrap_or_else(|| c.bounds.keys().copied().collect());
        let mut incident = vec![Vec::new(); n];
        let mut allowed = vec![u64::MAX; n];
        let mut base = n + 1;
        for group in &c.groups {
            work.take(group.size + group.free.len() * (2 + n.ilog2() as usize))?;
            let mut missing = u64::MAX >> (64 - group.size);
            for &v in &group.used {
                missing &= !(1 << (v - 1));
            }
            // State::cells has rejected duplicates and out-of-range pins.
            debug_assert_eq!(missing.count_ones() as usize, group.free.len());
            for &wire in &group.free {
                let i = wires.binary_search(&wire).ok()?;
                allowed[i] &= missing;
                incident[i].push((base, missing));
            }
            base += group.free.len();
        }
        // Every remaining natural guard must be on a permutation wire.
        work.take(n)?;
        let mut rows = 0;
        let mut nodes = count + 1;
        for (groups, mask) in incident.iter().zip(&allowed) {
            if groups.is_empty() {
                return None;
            }
            let choices = mask.count_ones() as usize;
            let links = choices * (1 + groups.len());
            work.take(choices + links)?;
            rows += choices;
            nodes += links;
        }
        if !super::within_limits(nodes, 0) {
            return None;
        }
        // Prepay the actual sparse incidence matrix before allocating it.
        let mut m = Self {
            #[cfg(all(test, feature = "bench"))]
            trace: None,
            columns: Vec::with_capacity(count + 1),
            nodes: Vec::with_capacity(nodes),
            rows: Vec::with_capacity(rows),
        };
        for i in 0..=count {
            m.columns.push(Column {
                prev: if i == 0 { count } else { i - 1 },
                next: if i == count { 0 } else { i + 1 },
                size: 0,
            });
            m.nodes.push(Node {
                up: i,
                down: i,
                column: i,
                row: 0,
            });
        }
        for (i, &wire) in wires.iter().enumerate() {
            let mut values = allowed[i];
            while values != 0 {
                let value = values.trailing_zeros() as usize + 1;
                let lower = (1u64 << (value - 1)) - 1;
                values &= values - 1;
                let start = m.nodes.len();
                m.append(i + 1);
                for &(offset, missing) in &incident[i] {
                    m.append(offset + (missing & lower).count_ones() as usize);
                }
                m.rows.push(Row {
                    nodes: start..m.nodes.len(),
                    choice: (wire, value),
                });
            }
        }
        Some(m)
    }

    fn append(&mut self, column: usize) {
        let up = self.nodes[column].up;
        let i = self.nodes.len();
        self.nodes.push(Node {
            up,
            down: column,
            column,
            row: self.rows.len(),
        });
        self.nodes[up].down = i;
        self.nodes[column].up = i;
        self.columns[column].size += 1;
    }

    fn smallest(&self, work: &mut Work) -> Option<usize> {
        let mut best = self.columns[0].next;
        let mut c = best;
        while c != 0 {
            work.take(1)?;
            if self.columns[c].size < self.columns[best].size {
                best = c;
            }
            if self.columns[best].size == 0 {
                break;
            }
            c = self.columns[c].next;
        }
        Some(best)
    }

    fn cover(&mut self, c: usize, work: &mut Work) -> Option<()> {
        work.take(1)?;
        let (l, r) = (self.columns[c].prev, self.columns[c].next);
        self.columns[l].next = r;
        self.columns[r].prev = l;
        let a = &mut self.nodes;
        let mut i = a[c].down;
        while i != c {
            let row = self.rows[a[i].row].nodes.clone();
            work.take(row.len())?;
            for j in row {
                if j != i {
                    let (u, d) = (a[j].up, a[j].down);
                    a[u].down = d;
                    a[d].up = u;
                    self.columns[a[j].column].size -= 1;
                }
            }
            i = a[i].down;
        }
        Some(())
    }

    // Reverse both nesting orders so each node's saved neighbors are
    // adjacent again when it is restored.
    fn uncover(&mut self, c: usize, work: &mut Work) -> Option<()> {
        work.take(1)?;
        let a = &mut self.nodes;
        let mut i = a[c].up;
        while i != c {
            let row = self.rows[a[i].row].nodes.clone();
            work.take(row.len())?;
            for j in row.rev() {
                if j != i {
                    let (u, d) = (a[j].up, a[j].down);
                    a[u].down = j;
                    a[d].up = j;
                    self.columns[a[j].column].size += 1;
                }
            }
            i = a[i].up;
        }
        let (l, r) = (self.columns[c].prev, self.columns[c].next);
        self.columns[l].next = c;
        self.columns[r].prev = c;
        Some(())
    }

    fn search(&mut self, work: &mut Work) -> Option<Option<Vec<(Id, usize)>>> {
        let mut path = Vec::<usize>::new();
        let mut c = self.smallest(work)?;
        while c != 0 {
            #[cfg(all(test, feature = "bench"))]
            self.observe(incidence::Event::Column(c));
            self.cover(c, work)?;
            let mut i = self.nodes[c].down;
            while i == c {
                self.uncover(c, work)?;
                #[cfg(all(test, feature = "bench"))]
                self.observe(incidence::Event::Close(c));
                let Some(parent) = path.pop() else {
                    return Some(None);
                };
                let row = self.rows[self.nodes[parent].row].nodes.clone();
                work.take(row.len())?;
                for j in row.rev() {
                    if j != parent {
                        self.uncover(self.nodes[j].column, work)?;
                    }
                }
                #[cfg(all(test, feature = "bench"))]
                self.observe(incidence::Event::Restored(parent));
                c = self.nodes[parent].column;
                i = self.nodes[parent].down;
            }
            let row = self.rows[self.nodes[i].row].nodes.clone();
            work.take(row.len())?;
            path.push(i);
            #[cfg(all(test, feature = "bench"))]
            self.observe(incidence::Event::Pick(i));
            for j in row {
                if j != i {
                    self.cover(self.nodes[j].column, work)?;
                }
            }
            c = self.smallest(work)?;
        }
        work.take(path.len())?;
        Some(Some(
            path.into_iter()
                .map(|i| self.rows[self.nodes[i].row].choice)
                .collect(),
        ))
    }
}

#[test]
fn incomplete_is_not_empty() {
    use super::Permutation;

    // Each edge of the triangle requires different colours. Removing
    // the last edge permits two assignments on the very same wires.
    let mut c = Constraints::default();
    for (a, b) in [(8, 2), (2, 15), (15, 8)] {
        c.bounds.entry(a).or_default();
        c.groups.push(Permutation {
            goal: a,
            free: vec![a, b],
            used: vec![2],
            size: 3,
        });
    }
    for possible in [false, true] {
        let mut full = Work(crate::DEFAULT_STEPS);
        let mut matrix = Matrix::build(&c, false, &mut full).unwrap();
        let outcome = matrix.search(&mut full).unwrap();
        assert_eq!(outcome.is_some(), possible);
        if let Some(row) = &outcome {
            let by_id: std::collections::BTreeMap<_, _> = row.iter().copied().collect();
            assert_eq!(by_id.len(), 3);
            assert_eq!(by_id[&8], by_id[&15]);
            assert!(matches!((by_id[&8], by_id[&2]), (1, 3) | (3, 1)));
        }
        // Interrupt setup and traversal, including unwinding a failed row.
        let mut s = State::default();
        s.delayed
            .extend(c.groups.iter().map(|g| super::Goal::Run(g.goal)));
        let required = crate::DEFAULT_STEPS - full.0 + c.groups.len();
        let scan = 3 * c.groups.len();
        for credit in 0..=required {
            let mut left = credit;
            let result = first(&s, &c, &mut left);
            if credit < required {
                assert!(result.is_none());
            } else {
                assert!(matches!(result, Some(Step::Cover(_))) == possible);
                assert!(matches!(result, Some(Step::Fail)) != possible);
                assert_eq!(credit - left, required.div_ceil(scan));
            }
            if credit >= c.groups.len() {
                assert!(left < credit);
            }
        }
        c.groups.pop();
    }
}

#[cfg(all(test, feature = "bench"))]
#[path = "../../tests/bench/cover.rs"]
mod incidence;
