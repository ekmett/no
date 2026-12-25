//! Identify bounded scalar searches in a disposable projection. A
//! rectangle additionally certifies every combination of its fields.
//! The chosen proof goes through ordinary goal execution and LF replay.
use super::*;
use crate::frontend::ScalarFields;
#[path = "line.rs"]
mod line;

impl State {
    fn scalar_goal(&self, g: Id) -> bool {
        let nodes = &self.heap;
        let numeric = |&i: &Id| matches!(nodes[self.get(i)], Term::Free | Term::Num(_));
        match &nodes[g] {
            Term::Define(out, expr) => Equation::from_anf(nodes, *out, *expr)
                .is_some_and(|eq| eq.ports.iter().all(numeric)),
            Term::Call(op, xs) => {
                xs.iter().all(numeric)
                    && matches!(
                        (scalar_op(op), xs.len()),
                        (builtin::NATURAL | "$integer", 1)
                            | ("<" | "<=" | "!=" | "=", 2)
                            | (builtin::BETWEEN, 3)
                    )
            }
            _ => false,
        }
    }

    // Project one first-order clause. A contradiction is distinct from
    // an unsupported guard. All original goals remain for ground checking.
    pub(super) fn project_clause(
        &mut self,
        program: &Program,
        c: &Clause,
        root: Id,
        args: &[Id],
        p: &mut Pool,
        linked: bool,
    ) -> Result<Option<(Constraints, affine::Projection)>, &'static str> {
        let off = self.heap.len();
        self.enter(c, args, root);
        self.project_entered(program, c, off, args, p, linked)
    }

    fn project_entered(
        &mut self,
        program: &Program,
        c: &Clause,
        off: usize,
        args: &[Id],
        p: &mut Pool,
        linked: bool,
    ) -> Result<Option<(Constraints, affine::Projection)>, &'static str> {
        for &(slot, index) in &self.indices {
            if let HeadIndex::Named(n) = index {
                self.heap[slot] = Term::Num(n);
            }
        }
        if !c.body.iter().all(|&g| self.scalar_goal(off + g)) {
            return Err("unsupported guard");
        }
        if !c
            .head
            .iter()
            .all(|&h| matches!(self.heap[off + h], Term::Num(_) | Term::Free))
        {
            return Err("non-scalar head");
        }
        for _ in args {
            let Some(Goal::Equal(a, b)) = self.goals.pop() else {
                return Err("unresolved head");
            };
            match self.equal(a, b, p) {
                Step::Done => (),
                Step::Fail => return Ok(None),
                _ => return Err("unresolved head"),
            }
        }
        if linked {
            for &id in &c.body {
                if let Term::Call(op, xs) = &self.heap[off + id] {
                    if op == "=" {
                        match self.equal(xs[0], xs[1], p) {
                            Step::Done => (),
                            Step::Fail => return Ok(None),
                            _ => return Err("incomplete scalar equality"),
                        }
                    }
                }
            }
        }
        std::mem::swap(&mut self.delayed, &mut self.goals);
        let facts = Constraints::collect(self, p, program);
        std::mem::swap(&mut self.delayed, &mut self.goals);
        let mut projection = affine::Projection::default();
        if linked {
            let Ok(result) = affine::Projection::collect(self, p, &facts.bounds, &facts.equations)
            else {
                return Ok(None);
            };
            projection = result;
        }
        Ok(Some((facts, projection)))
    }
}

// Evidence of finite endpoints suffices for selecting a traversal. We
// never need to multiply bounds or materialize their Cartesian product.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Extent {
    low: bool,
    high: bool,
    nonzero: bool,
}

impl Extent {
    fn image(p: &mut Pool, d: &Domain, view: affine::View) -> Self {
        // For x = f(r), x can vanish only at r = f⁻¹(0). Reflection
        // exchanges the two endpoint roles without changing finiteness.
        let origin = view.inverse(p).eval(p, zero());
        let mut low = d.bounded_below();
        let mut high = d.bounded_above();
        if view.reflected {
            std::mem::swap(&mut low, &mut high);
        }
        Self {
            low,
            high,
            nonzero: !d.allows(p, origin),
        }
    }

    fn bounded(self) -> bool {
        self.low && self.high
    }

    fn close(&mut self) {
        self.low = true;
        self.high = true;
    }

    fn transfer(all: &mut [Self], e: Equation) {
        let [x, y, z] = e.ports;
        if e.op == Op::Mul {
            // A square is nonnegative and bounds both roots, including
            // zero. Other products require a nonvanishing sibling.
            all[z].low |= x == y;
            if all[x].bounded() && all[y].bounded() {
                all[z].close();
            }
            if all[z].bounded() {
                if x == y || all[z].nonzero || all[y].nonzero {
                    all[x].close();
                }
                if x == y || all[z].nonzero || all[x].nonzero {
                    all[y].close();
                }
            }
            return;
        }
        // x - y = z uses the very same implications as z + y = x.
        let (x, z) = if e.op == Op::Sub { (z, x) } else { (x, z) };
        all[z].low |= all[x].low && all[y].low;
        all[z].high |= all[x].high && all[y].high;
        for (a, b) in [(x, y), (y, x)] {
            all[a].low |= all[z].low && (a == b || all[b].high);
            all[a].high |= all[z].high && (a == b || all[b].low);
        }
    }

    // Unlike expression evaluation, bounds may move in both directions
    // through a shared input. Each endpoint becomes known at most once,
    // so the worklist visits only linearly many incident equations.
    fn propagate(all: &mut [Self], equations: &[Equation]) {
        let mut queue = Incidence::new(equations, |e| e.ports, |id| id);
        while let Some(&e) = queue.pop() {
            let previous = e.ports.map(|id| all[id]);
            Self::transfer(all, e);
            for (id, old) in e.ports.into_iter().zip(previous) {
                if all[id] != old {
                    queue.wake(id);
                }
            }
        }
    }
}

// Rank the first occurrence of each free coordinate. A pin or a copy
// cannot be the first difference between two original public tuples.
// Keep the full spine in the heap for LF replay and key extraction.
#[derive(Default)]
pub(super) struct Coordinates {
    slots: Vec<Id>,
    pub(super) positions: BTreeMap<Id, usize>,
}

impl Coordinates {
    pub(super) fn collect(heap: &[Term], slots: impl IntoIterator<Item = Id>) -> Option<Self> {
        let mut order = Self::default();
        for id in slots {
            order.include(heap, id)?;
        }
        Some(order)
    }

    fn include(&mut self, heap: &[Term], id: Id) -> Option<()> {
        match heap[id] {
            Term::Num(_) => (),
            Term::Free => {
                self.positions.entry(id).or_insert_with(|| {
                    self.slots.push(id);
                    self.slots.len() - 1
                });
            }
            _ => return None,
        }
        Some(())
    }
}

// A complete rectangular product has no rejected ranks. Each free
// coordinate is a direct scalar binder. No arithmetic may compute a
// premise argument or relate two distinct binders.
pub(crate) struct Rectangle {
    state: State,
    axes: Vec<(Id, RankedRuns)>,
    crossing: bool,
    size: usize,
}

pub(crate) enum Census {
    Decoder,
    Exhaust,
    Direct(Box<Rectangle>),
    Line(Box<line::Line>),
}

impl Rectangle {
    fn build(
        mut s: State,
        bounds: &Domains,
        program: &Program,
        p: &mut Pool,
        args: &[Id],
        mut left: usize,
    ) -> Option<Self> {
        left = left.checked_sub(args.len())?;
        let mut order = Coordinates::collect(&s.heap, args.iter().map(|&a| s.get(a)))?;
        let shown = order.slots.len();
        let [instance] = s.proofs.as_slice() else {
            return None;
        };
        for &arg in &instance.args {
            if let Argument::Explicit(local) | Argument::Implicit(local) = arg {
                order.include(&s.heap, s.get(local))?;
            }
        }
        // Ordinary DFS appends at most one value and one suspension
        // per field along a path. Retain its resource checks.
        if !within_limits(
            s.heap.len().checked_add(order.slots.len())?,
            order.slots.len(),
        ) {
            return None;
        }
        // A pin can close an entire comparison. Check it before sampling
        // a rank. Each remaining guard must restrict one collected axis.
        for goal in std::mem::take(&mut s.goals) {
            let Goal::Run(i) = goal else { return None };
            let Term::Call(op, xs) = &s.heap[s.get(i)] else {
                return None;
            };
            let input = |x| order.positions.contains_key(&s.get(x));
            let literal = |x| matches!(s.heap[s.get(x)], Term::Num(_));
            let ground = xs.iter().copied().all(literal);
            let supported = match (scalar_op(op), xs.as_slice()) {
                (builtin::NATURAL | "$integer", [x]) => ground || input(*x),
                ("<" | "<=" | "!=", [x, y]) => {
                    ground || input(*x) && literal(*y) || input(*y) && literal(*x)
                }
                (builtin::BETWEEN, [lo, hi, x]) => {
                    ground || literal(*lo) && literal(*hi) && input(*x)
                }
                _ => false,
            };
            if !supported {
                return None;
            }
            left = left.checked_sub(1)?;
            if ground {
                if !matches!(s.call(i, program, p, false), Step::Done) {
                    return None;
                }
            } else {
                s.goals.push(goal);
            }
        }
        let mut axes = Vec::new();
        let mut size = 1usize;
        let mut crossing = false;
        for id in order.slots {
            left = left.checked_sub(1)?;
            let domain = bounds.get(&id)?;
            let (lo, hi) = domain.endpoints()?;
            let window = domain.ranked_window(p)?;
            let last = window.len().checked_sub(1)?;
            if axes.len() == shown {
                // Nonnegative int literals elaborate with an extra of_nat.
                // Use the most expensive legal shape for private evidence.
                s.heap[id] = Term::Num(window.select(p, last));
                continue;
            }
            size = size.checked_mul(window.len())?;
            if !crossing && p.negative(lo) != p.negative(hi) {
                let first = window.select(p, 0);
                let high = window.select(p, last);
                crossing = p.negative(first) != p.negative(high);
            }
            axes.push((id, window));
        }
        // Reserve both replays before drawing if the selected signs
        // might differ from those of the most expensive legal tuple.
        if crossing {
            left = left
                .checked_sub(shown)?
                .checked_sub(s.goals.len())?
                .checked_sub(1)?;
        }
        left.checked_sub(s.goals.len())?.checked_sub(1)?;
        Some(Self {
            state: s,
            axes,
            crossing,
            size,
        })
    }

    pub(crate) fn select(
        mut self,
        program: &Program,
        query: &Query,
        p: &mut Pool,
        draw: impl FnOnce(usize) -> usize,
    ) -> Result<(String, Option<String>), String> {
        let mut index = draw(self.size);
        let mut replay = false;
        for (id, w) in self.axes.iter().rev() {
            let value = w.select(p, index % w.len());
            index /= w.len();
            self.state.heap[*id] = Term::Num(value);
            if self.crossing && !replay && p.negative(value) {
                let high = w.select(p, w.len() - 1);
                replay = !p.negative(high);
            }
        }
        let corner = if replay {
            let mut state = self.state.clone();
            for (id, w) in self.axes {
                state.heap[id] = Term::Num(w.select(p, w.len() - 1));
            }
            Some(state.checked_claim(program, query, p)?)
        } else {
            None
        };
        Ok((self.state.checked_claim(program, query, p)?, corner))
    }
}

impl State {
    fn checked_claim(
        mut self,
        program: &Program,
        query: &Query,
        p: &mut Pool,
    ) -> Result<String, String> {
        while let Some(goal) = self.goals.pop() {
            let Goal::Run(i) = goal else {
                return Err("unresolved answer goal".into());
            };
            if !matches!(self.call(i, program, p, false), Step::Done) {
                return Err("unresolved direct answer".into());
            }
        }
        if !self.ground(query, p) {
            return Err("unresolved answer".into());
        }
        self.claim(query.root, p, program)
    }
}

#[cfg(test)]
pub(crate) fn bounded_census(program: &Program, query: &Query, p: &mut Pool, proof: bool) -> bool {
    !matches!(census_plan(program, query, p, proof, None), Census::Decoder)
}

// One visible answer can depend on several private witnesses. Certify
// finite visible coordinates, computed inputs and proof arguments before
// using DFS. Direct selection needs an exact public rank and a checked
// completion for every rank in the projected support.
pub(crate) fn census_plan(
    program: &Program,
    query: &Query,
    p: &mut Pool,
    proof: bool,
    direct: Option<(&Kernel, usize)>,
) -> Census {
    let Term::Call(name, args) = &query.pattern()[query.root] else {
        return Census::Decoder;
    };
    if program.fused(name, args.len())
        || query.plans().is_some()
        || !query.inferred_fields().is_empty()
    {
        return Census::Decoder;
    }
    let mut clauses = program.clauses.iter().filter(|c| c.name == *name);
    let Some(c) = clauses.next() else {
        return Census::Decoder;
    };
    if clauses.next().is_some()
        || c.constructor.is_none()
        || c.head.len() != args.len()
        || c.indices
            .iter()
            .any(|(_, i)| !matches!(i, HeadIndex::Named(_)))
        || c.spine.iter().any(|a| matches!(a, Argument::Premise(_)))
    {
        return Census::Decoder;
    }
    // Keep the decoder's choice of evidence when several proofs or
    // distinct %inputs could establish the selected key.
    if proof && (!c.spine.is_empty() || !query.inputs().is_empty()) {
        return Census::Decoder;
    }
    let (heap, setup) = query.instantiate();
    let off = heap.len();
    let mut s = State {
        heap,
        ..State::default()
    };
    if !args
        .iter()
        .all(|&i| matches!(s.heap[s.get(i)], Term::Free | Term::Num(_)))
        || !setup.iter().all(|&g| s.scalar_goal(g))
    {
        return Census::Decoder;
    }
    let eligible = direct
        .filter(|_| {
            !proof
                && !query.all
                && !args.is_empty()
                && setup.is_empty()
                && query.inputs().is_empty()
                && c.indices.is_empty()
        })
        .and_then(|(k, n)| Some((n.checked_sub(1)?, c.scalar_fields(k, query)?)));
    // Run the same root dispatch as DFS. A declaration whose head is
    // handled by a primitive (for example lt) does not enter its clause.
    let mut remaining = None;
    if let Some(plan) = eligible {
        let mut root = State {
            heap: s.heap.clone(),
            reconstruct: true,
            ..State::default()
        };
        if matches!(root.call(query.root, program, p, false), Step::Done)
            && root.calls.as_slice() == [(c.line, query.root)]
            && matches!(root.proofs.as_slice(),[x] if x.goal==query.root && Some(&x.name)==c.constructor.as_ref())
        {
            s = root;
            remaining = Some(plan);
        }
    }
    let projected = if remaining.is_some() {
        s.project_entered(program, c, off, args, p, true)
    } else {
        s.goals.extend(setup.into_iter().rev().map(Goal::Run));
        s.project_clause(program, c, query.root, args, p, true)
    };
    let Ok(Some((facts, projection))) = projected else {
        return Census::Decoder;
    };
    let mut all = vec![Extent::default(); s.heap.len()];
    for (id, t) in s.heap.iter().enumerate() {
        match t {
            Term::Num(n) => {
                all[id].close();
                all[id].nonzero = *n != zero();
            }
            Term::Free => {
                let (_, view, root) = projection.coordinate(p, id);
                if let Some(d) = root.or_else(|| facts.bounds.get(&id)) {
                    all[id] = Extent::image(p, d, view);
                }
            }
            _ => (),
        }
    }
    let covered = |all: &[Extent]| {
        let finite = |i| all[s.get(i)].bounded();
        args.iter().chain(query.inputs()).all(|&i| finite(i))
            && c.spine.iter().all(|a| match *a {
                Argument::Explicit(i) | Argument::Implicit(i) => finite(off + i),
                Argument::Decide => true,
                Argument::Premise(_) => false,
            })
    };
    if covered(&all) {
        if let Some((left, fields)) = remaining {
            return match fields {
                ScalarFields::Independent => {
                    Rectangle::build(s, &facts.bounds, program, p, args, left)
                        .map(|r| Census::Direct(Box::new(r)))
                }
                ScalarFields::Additive { signed } => {
                    line::Line::build(s, program, p, &projection, args, signed, left)
                        .map(|r| Census::Line(Box::new(r)))
                }
            }
            .unwrap_or(Census::Exhaust);
        }
        return Census::Exhaust;
    }
    if facts.equations.is_empty() {
        return Census::Decoder;
    }
    Extent::propagate(&mut all, &facts.equations);
    if covered(&all) {
        Census::Exhaust
    } else {
        Census::Decoder
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{discovery, lf::Node, lf_parse};

    fn direct(text: &str, rank: usize) -> Option<(usize, Vec<usize>)> {
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut k, false).unwrap();
        let program = parser.into_program().0;
        let q = &program.queries[0];
        let mut p = k.pool().clone();
        let Census::Direct(r) = census_plan(&program, q, &mut p, false, Some((&k, 128))) else {
            return None;
        };
        let mut count = 0;
        let (cert, corner) = r
            .select(&program, q, &mut p, |n| {
                count = n;
                assert!(rank < n);
                rank
            })
            .unwrap();
        assert!(corner.is_none());
        let values = lf_parse::read_answer(&mut k, q, &cert, |k, g| {
            let mut fields = Vec::new();
            k.visit_arguments(g, |_, value| {
                let Node::Num(n) = value else {
                    panic!("expected a natural")
                };
                fields.push(n.index_value().unwrap());
                Ok(())
            })?;
            fields.reverse();
            Ok(fields)
        })
        .unwrap();
        Some((count, values))
    }

    #[test]
    fn rank_original_spine() {
        // The inserted implicit is the first digit despite its late
        // heap address. X identifies b with d, intersecting their holes.
        // The constructor repeats both a and d in the public spine.
        let src = "p : {0 i : nat} -> nat -> nat -> nat -> nat -> nat -> type.
            c : pi (0 b f d a h : nat). lt a 3 -> lt b 4 -> ne b 1 ->
                lt d 5 -> ne d 2 -> lt f 4 -> lt h 65535 -> p {a} b d f a d.
            %query p X X 2 _ _.";
        for rank in 0..6 {
            let a = rank / 2;
            let x = [0, 3][rank % 2];
            assert_eq!(direct(src, rank), Some((6, vec![a, x, x, 2, a, x])));
        }
        // Pins can reach the first occurrence through a later copy.
        let pinned = |args| direct(&src.replace("2 _ _.", args), 0);
        assert_eq!(pinned("2 0 0."), Some((1, vec![0, 0, 0, 2, 0, 0])));
        assert_eq!(pinned("2 0 2."), None);
        assert_eq!(pinned("(-0) _ _."), None);
        assert_eq!(
            direct(
                "p : nat -> int -> type = x y => lt x 2 & lt y 2. %query p X X.",
                0
            ),
            None
        );
    }

    #[test]
    fn mixed_radix_at_machine_width() {
        let n = usize::BITS / 16;
        let names = (0..n).map(|i| format!("x{i}")).collect::<Vec<_>>();
        let goals = names
            .iter()
            .map(|x| format!("lt {x} 65535"))
            .collect::<Vec<_>>();
        let src = format!(
            "p : {}type = {} => {}. %query p {}.",
            "nat -> ".repeat(names.len()),
            names.join(" "),
            goals.join(" & "),
            vec!["_"; names.len()].join(" ")
        );
        let size = 65535usize.pow(n);
        for rank in [0, 1, 65535, size / 3, size - 1] {
            let (count, fields) = direct(&src, rank).unwrap();
            assert_eq!(count, size);
            assert!(fields.iter().all(|&v| v < 65535));
            assert_eq!(fields.into_iter().fold(0, |acc, v| acc * 65535 + v), rank);
        }
        assert!(direct(&src.replace("65535", "65536"), 0).is_none());
        // The private product exceeds usize. It supplies no public digits.
        let hidden = format!(
            "p : nat -> type. c : pi (0 x {} : nat). lt x 3 -> {} -> p x. %query p _.",
            names.join(" "),
            goals.join(" -> ").replace("65535", "65536")
        );
        assert_eq!(direct(&hidden, 2), Some((3, vec![2])));
    }
}
