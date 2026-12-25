//! Is a plain depth-first census admissible? Work in a disposable
//! projection. The actual search still has to find and check every
//! witness, with its original coordinates and source obligations.
use super::*;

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
            // A bounded product controls either factor if the other
            // cannot vanish. A square also bounds its zero root.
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
        let mut reads = vec![Vec::new(); all.len()];
        for (i, e) in equations.iter().enumerate() {
            for id in e.ports {
                if !all[id].bounded() {
                    reads[id].push(i);
                }
            }
        }
        let mut todo: Vec<_> = (0..equations.len()).collect();
        while let Some(i) = todo.pop() {
            let e = equations[i];
            let previous = e.ports.map(|id| all[id]);
            Self::transfer(all, e);
            for (id, old) in e.ports.into_iter().zip(previous) {
                if all[id] != old {
                    todo.extend_from_slice(&reads[id]);
                }
            }
        }
    }
}

// One visible answer can depend on several private witnesses. Certify
// finite visible coordinates, computed inputs and proof arguments before
// using DFS. Admission never discharges an obligation in the actual walk.
pub(crate) fn bounded_census(program: &Program, query: &Query, p: &mut Pool, proof: bool) -> bool {
    let Term::Call(name, args) = &query.pattern()[query.root] else {
        return false;
    };
    if program.fused(name, args.len())
        || query.plans().is_some()
        || !query.inferred_fields().is_empty()
    {
        return false;
    }
    let mut clauses = program.clauses.iter().filter(|c| c.name == *name);
    let Some(c) = clauses.next() else {
        return false;
    };
    if clauses.next().is_some()
        || c.constructor.is_none()
        || c.head.len() != args.len()
        || c.indices
            .iter()
            .any(|(_, i)| !matches!(i, HeadIndex::Named(_)))
        || c.spine.iter().any(|a| matches!(a, Argument::Premise(_)))
    {
        return false;
    }
    // Keep the decoder's choice of evidence when several proofs or
    // distinct %inputs could establish the selected key.
    if proof && (!c.spine.is_empty() || !query.inputs().is_empty()) {
        return false;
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
        return false;
    }
    s.goals.extend(setup.into_iter().rev().map(Goal::Run));
    let Ok(Some((facts, projection))) = s.project_clause(program, c, query.root, args, p, true)
    else {
        return false;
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
        return true;
    }
    if facts.equations.is_empty() {
        return false;
    }
    Extent::propagate(&mut all, &facts.equations);
    covered(&all)
}
