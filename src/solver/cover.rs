//! A permutation row covers its wire and the chosen value in each
//! incident permutation exactly once. A unit resource can forbid a
//! second occurrence of the same value without requiring the first.
use super::{
    builtin, completion::Scan, Aggregate, Constraints, Goal, Id, Program, Query, State, Step, Term,
};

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

pub(super) fn first(
    s: &State,
    c: &Constraints,
    checked: Option<(&Program, &Query)>,
    left: &mut usize,
) -> Option<Step> {
    if c.groups.len() < 2 || c.bounds.is_empty() || c.groups.len() > *left {
        return None;
    }
    // One ordinary choice already scans all delayed cells. Charge one
    // additional step per such volume of matrix work, even on interruption.
    let scan = c.natural_guards + c.groups.iter().map(|g| g.size).sum::<usize>();
    let mut work = Work(*left - c.groups.len());
    let result = attempt(s, c, checked, &mut work);
    *left -= (*left - work.0).div_ceil(scan);
    result
}

fn attempt(
    s: &State,
    c: &Constraints,
    checked: Option<(&Program, &Query)>,
    work: &mut Work,
) -> Option<Step> {
    let mixed = c.groups.len() + c.natural_guards != s.delayed.len();
    let (resources, exact) = if mixed {
        remainder(s, c, checked.map(|(p, _)| p), work)?
    } else {
        (Vec::new(), true)
    };
    let nested = !resources.is_empty();
    let mut matrix = if nested {
        Matrix::with_resources(c, true, resources, work)?
    } else {
        Matrix::build(c, mixed, work)?
    };
    let Some(row) = matrix.search(work)? else {
        return Some(Step::Fail);
    };
    // Dropping a guard only permits refutation. Keep the original
    // primary-only policy for mixed scalar stores without resources.
    if !exact || (mixed && !nested) || !super::within_limits(s.heap.len() + row.len(), 0) {
        return None;
    }
    if nested {
        // Every unary guard registered its root in bounds. Every wire
        // in row is a distinct permutation root, also in bounds.
        if row.len() != c.bounds.len() || s.calls.len() != s.proofs.len() {
            return None;
        }
        work.take(row.len() + s.delayed.len())?;
        Scan::new(s, &mut work.0).closed(checked?.1, row.iter().map(|&(id, _)| id).collect())?;
    }
    Some(Step::Cover(row, nested))
}

// Collection records complete groups in delayed-goal order. Read the
// remaining closed lists in that same order. Only the checked library
// can supply a resource, never an extension with the same spelling.
fn remainder(
    s: &State,
    c: &Constraints,
    prog: Option<&Program>,
    work: &mut Work,
) -> Option<(Vec<Resource>, bool)> {
    let mut exact = true;
    let mut scan = Scan::new(s, &mut work.0);
    let mut groups = c.groups.iter().peekable();
    let mut resources = Vec::new();
    let mut ports = 0;
    for &goal in &s.delayed {
        scan.pay(1)?;
        let Goal::Run(id) = goal else { return None };
        if groups.next_if(|g| g.goal == id).is_some() {
            continue;
        }
        let id = scan.root(id)?;
        let resource = match (&s.heap[id], prog) {
            (Term::Call(name, args), Some(p)) if s.plans.is_none() => {
                match p.aggregate(name, args.len()) {
                    Some(Aggregate::AllDifferent) => Some(args[0]),
                    Some(Aggregate::AtMost) => {
                        let Term::Num(k) = s.heap[scan.root(args[0])?] else {
                            return None;
                        };
                        if k.index_value() != Some(1) {
                            return None;
                        }
                        Some(args[1])
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(mut list) = resource else {
            let mut free = 0;
            if !s.scalar_goal_with(id, |&x| match scan.root(x).map(|i| &s.heap[i]) {
                Some(Term::Free) => {
                    free += 1;
                    true
                }
                Some(Term::Num(_)) => true,
                _ => false,
            }) {
                return None;
            }
            // Exactly one free port: collect_for put this entire guard
            // in that wire's bounds. All other scalars are negative-only.
            exact &= free == 1
                && matches!(&s.heap[id],Term::Call(name,_) if matches!(name.as_str(),builtin::NATURAL | "ne" | "lt"));
            continue;
        };
        // State::cells and capacity::suspend have already rejected a
        // repeated root or equal pins, including pins outside 1..=64.
        let mut free = Vec::new();
        let mut occupied = 0;
        loop {
            let (x, t) = match s.heap[scan.root(list)?] {
                Term::Nil(_) => break,
                Term::Cons(_, x, t) => (x, t),
                _ => return None,
            };
            ports += 1;
            if !super::within_limits(ports, 0) {
                return None;
            }
            list = t;
            let id = scan.root(x)?;
            match s.heap[id] {
                Term::Free => free.push(id),
                Term::Num(w) => {
                    if let Some(v @ 1..=64) = w.index_value() {
                        occupied |= 1 << (v - 1);
                    }
                }
                _ => return None,
            }
        }
        resources.push(Resource { free, occupied });
    }
    groups.next().is_none().then_some((resources, exact))
}

// Resolved wire IDs in the original list. An exterior pin cannot collide
// with a permutation value. Bit v-1 denotes the pin v in 1..=64.
struct Resource {
    free: Vec<Id>,
    occupied: u64,
}

type Incidence = Vec<(usize, u64)>;

// First intersect *all* domains and pins. Only then count which dates
// can collide in each resource. A date with one candidate is optional
// and already unique, so it needs neither a header nor a link.
fn optional(
    c: &Constraints,
    wires: &[Id],
    mut resources: Vec<Resource>,
    allowed: &mut [u64],
    incident: &mut [Incidence],
    count: &mut usize,
    work: &mut Work,
) -> Option<Vec<(usize, usize)>> {
    let n = wires.len();
    work.take(n * (3 + c.bounds.len().ilog2() as usize))?;
    for (&wire, mask) in wires.iter().zip(&mut *allowed) {
        let domain = c.bounds.get(&wire)?;
        work.take(domain.extent().2)?;
        *mask &= domain.exact_mask(1)?;
    }
    for resource in &mut resources {
        work.take(1 + resource.free.len() * (2 + n.ilog2() as usize))?;
        for id in &mut resource.free {
            *id = wires.binary_search(id).ok()?;
            allowed[*id] &= !resource.occupied;
        }
    }

    let mut order = Vec::new();
    for resource in resources {
        work.take(1 + 2 * resource.free.len())?;
        let (mut any, mut shared) = (0, 0);
        for &i in &resource.free {
            shared |= any & allowed[i];
            any |= allowed[i];
        }
        if shared == 0 {
            continue;
        }
        let width = shared.count_ones() as usize;
        work.take(width)?;
        let base = *count + 1;
        *count += width;
        if !super::within_limits(*count + 1, 0) {
            return None;
        }
        if order.is_empty() {
            work.take(n)?;
            order.extend((1..=n).map(|i| (0, i)));
        }
        for i in resource.free {
            if allowed[i] & shared != 0 {
                incident[i].push((base, shared));
                order[i].0 += 1;
            }
        }
    }
    // Among equally small primary columns try the wire whose choice
    // constrains more resources first. Keep numeric order within ties.
    if !order.is_empty() {
        work.take(n)?;
        if order.iter().all(|item| item.0 == order[0].0) {
            return Some(Vec::new());
        }
        work.take(n * (2 + n.ilog2() as usize))?;
        order.sort_unstable_by_key(|&(degree, id)| (std::cmp::Reverse(degree), id));
    }
    Some(order)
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
        Self::with_resources(c, mixed, Vec::new(), work)
    }

    fn with_resources(
        c: &Constraints,
        mixed: bool,
        resources: Vec<Resource>,
        work: &mut Work,
    ) -> Option<Self> {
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
        let primary = count;
        let order = if resources.is_empty() {
            Vec::new()
        } else {
            optional(
                c,
                &wires,
                resources,
                &mut allowed,
                &mut incident,
                &mut count,
                work,
            )?
        };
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
            // Pay for testing every mask but allocate only actual links.
            nodes += if count == primary {
                links
            } else {
                work.take(groups.len())?;
                choices
                    + groups
                        .iter()
                        .map(|&(_, dates)| (dates & mask).count_ones() as usize)
                        .sum::<usize>()
            };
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
            // Optional headers stay off the pivot ring. Splicing one
            // still removes every competing row from its other columns.
            let (prev, next) = if i > primary {
                (i, i)
            } else {
                (
                    if i == 0 { primary } else { i - 1 },
                    if i == primary { 0 } else { i + 1 },
                )
            };
            m.columns.push(Column {
                prev,
                next,
                size: 0,
            });
            m.nodes.push(Node {
                up: i,
                down: i,
                column: i,
                row: 0,
            });
        }
        if !order.is_empty() {
            let mut prev = 0;
            for (_, i) in order {
                m.columns[prev].next = i;
                m.columns[i].prev = prev;
                prev = i;
            }
            m.columns[prev].next = n + 1;
            m.columns[n + 1].prev = prev;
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
                    if missing & (1 << (value - 1)) != 0 {
                        m.append(offset + (missing & lower).count_ones() as usize);
                    }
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
fn resource_trial_is_bounded_and_read_only() {
    use super::{Pool, Word};
    let mut prog = Program::default();
    prog.aggregates
        .extend([Aggregate::Permutation, Aggregate::AtMost]);
    let mut p = Pool::new();
    for possible in [false, true] {
        let mut s = State::default();
        let [a, b, d] = [(); 3].map(|_| s.push(Term::Free));
        let one = s.push(Term::Num(Word::small(1)));
        let three = s.push(Term::Num(Word::small(3)));
        let outside = s.push(Term::Num(p.integer(&"9".repeat(90))));
        let alias = s.push(Term::Link(a));
        // Equal permutation pins force a=d. Changing just one pin
        // permits exactly (1,2,3), even with a large exterior pin.
        for (name, k, ports) in [
            ("permutation", three, vec![a, b, three]),
            (
                "permutation",
                three,
                vec![b, d, if possible { one } else { three }],
            ),
            ("atMost", one, vec![alias, d, outside]),
        ] {
            let xs = s.cons(ports);
            let id = s.push(Term::Call(name.into(), vec![k, xs]));
            assert!(matches!(
                s.call(Goal::Run(id), &prog, &mut p, false, None),
                Step::Wait
            ));
            s.delayed.push(Goal::Run(id));
        }
        let goal = s.push(Term::Call("chain".into(), vec![a, b, d]));
        let q = Query::new(s.heap.clone(), vec![], goal, false);
        let c = Constraints::collect(&s, &mut p, &prog);
        let checked = Some((&prog, &q));
        let mut work = Work(crate::DEFAULT_STEPS);
        match attempt(&s, &c, checked, &mut work).unwrap() {
            Step::Fail => assert!(!possible),
            Step::Cover(mut row, true) => {
                assert!(possible);
                row.sort_unstable();
                assert_eq!(row, [(a, 1), (b, 2), (d, 3)]);
            }
            _ => panic!("unexpected proposal"),
        }
        let cost = crate::DEFAULT_STEPS - work.0 + c.groups.len();
        for credit in c.groups.len()..cost {
            let mut left = credit;
            assert!(first(&s, &c, checked, &mut left).is_none());
            assert!(left < credit);
        }
        assert!(s.heap == q.nodes && s.goals.is_empty());
        // A comparison between free ports can use a refutation only.
        let cmp = s.push(Term::Call("lt".into(), vec![d, a]));
        s.delayed.push(Goal::Run(cmp));
        let c = Constraints::collect(&s, &mut p, &prog);
        let mut left = crate::DEFAULT_STEPS;
        let step = first(&s, &c, checked, &mut left);
        if possible {
            assert!(step.is_none());
        } else {
            assert!(matches!(step, Some(Step::Fail)));
        }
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
            let result = first(&s, &c, None, &mut left);
            if credit < required {
                assert!(result.is_none());
            } else {
                assert!(matches!(result, Some(Step::Cover(_, false))) == possible);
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
