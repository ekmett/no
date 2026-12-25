//! Identify bounded scalar searches in a disposable projection. A
//! rectangle additionally certifies every combination of its fields.
//! The chosen proof goes through ordinary goal execution and LF replay.
use super::*;
use crate::lf::Node;
#[path = "line.rs"]
mod line;
#[path = "polynomial.rs"]
mod polynomial;
pub(super) use polynomial::suspended;

impl State {
    pub(super) fn scalar_frontier(&self) -> bool {
        self.delayed
            .iter()
            .all(|g| matches!(*g,Goal::Run(i) if self.scalar_goal(i)))
    }

    pub(super) fn scalar_goal(&self, g: Id) -> bool {
        self.scalar_goal_with(g, |&i| {
            matches!(self.heap[self.get(i)], Term::Free | Term::Num(_))
        })
    }

    // The cover probe charges each representative hop against its own balance.
    pub(super) fn scalar_goal_with(&self, g: Id, numeric: impl FnMut(&Id) -> bool) -> bool {
        let nodes = &self.heap;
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
        // The query and every surviving head, guard and equality port
        // are now numbers or free slots. No LF data reduction is needed.
        if !args
            .iter()
            .all(|&i| matches!(self.heap[self.get(i)], Term::Free | Term::Num(_)))
        {
            return Err("non-scalar argument");
        }
        for _ in args {
            let Some(Goal::Equal(a, b)) = self.goals.pop() else {
                return Err("unresolved head");
            };
            match self.structural_equal(a, b, p) {
                Step::Done => (),
                Step::Fail => return Ok(None),
                _ => return Err("unresolved head"),
            }
        }
        if linked {
            for &id in &c.body {
                if let Term::Call(op, xs) = &self.heap[off + id] {
                    if op == "=" {
                        match self.structural_equal(xs[0], xs[1], p) {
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

// Digits follow the first public occurrence of each independent root,
// even when the root itself is a hidden input or a temporary.
struct Axis {
    root: Id,
    runs: RankedRuns,
}
pub(crate) enum Census {
    Decoder,
    Exhaust,
    Empty,
    Ranked(Box<Ranked>),
}

enum Envelope {
    // Complete permutations visit every public profile themselves.
    Full,
    // Independent private fields have already been maximized.
    Corner(bool),
    // Public rank increments for changing one root from the common
    // reference. Include both ends and all realized LF profiles.
    Profiles(Vec<Vec<usize>>),
}

#[derive(Clone, Copy)]
enum Mapping {
    Affine(affine::View),
    Polynomial(polynomial::Form),
}
impl Mapping {
    fn eval(self, p: &mut Pool, root: Word) -> Word {
        match self {
            Self::Affine(v) => v.eval(p, root),
            Self::Polynomial(f) => f.eval(p, root),
        }
    }
}

struct Product {
    axes: Vec<Axis>,
    derived: Vec<(Id, Id, Mapping)>,
    size: usize,
    envelope: Envelope,
}

impl Product {
    fn bind(&self, row: &mut State, p: &mut Pool, mut rank: usize) -> bool {
        let mut replay = false;
        for axis in self.axes.iter().rev() {
            let n = axis.runs.len();
            let value = axis.runs.select(p, rank % n);
            rank /= n;
            row.heap[axis.root] = Term::Num(value);
            if matches!(self.envelope, Envelope::Corner(true)) && !replay && p.negative(value) {
                let high = axis.runs.select(p, n - 1);
                replay = !p.negative(high);
            }
        }
        for &(id, root, view) in &self.derived {
            let Term::Num(x) = row.heap[root] else {
                unreachable!()
            };
            row.heap[id] = Term::Num(view.eval(p, x));
        }
        replay
    }

    fn release(&self, row: &mut State) {
        for axis in &self.axes {
            row.heap[axis.root] = Term::Free;
        }
        for &(id, _, _) in &self.derived {
            row.heap[id] = Term::Free;
        }
    }
}

// Only the query spine supplies projected fields. The original state
// retains every private binder needed to replay its proof.
pub(crate) struct Ranked {
    state: State,
    fields: Vec<(Id, bool)>,
    product: Product,
    // A failed projection must retain the original witness selection.
    pub(crate) fallback_decoder: bool,
}

impl Ranked {
    pub(crate) fn size(&self) -> usize {
        self.product.size
    }

    // The flag requests a separate maximum-cost rectangle check when
    // selecting just one rank. A full run checks every public sign.
    pub(crate) fn row(
        &mut self,
        program: &Program,
        query: &Query,
        p: &mut Pool,
        index: usize,
        expected: &mut Vec<Node>,
    ) -> Result<(String, bool), String> {
        let corner = self.product.bind(&mut self.state, p, index);
        let claim = self.read_row(program, query, p, expected);
        // Wide values belong to the trial's number pool. Clear them
        // before its rewind, even when arithmetic requests a fallback.
        self.product.release(&mut self.state);
        claim.map(|text| (text, corner))
    }

    fn read_row(
        &self,
        program: &Program,
        query: &Query,
        p: &mut Pool,
        expected: &mut Vec<Node>,
    ) -> Result<String, String> {
        let row = &self.state;
        expected.clear();
        for &(id, signed) in &self.fields {
            let Term::Num(value) = row.heap[id] else {
                return Err("missing public value".into());
            };
            expected.push(if signed {
                Node::Integer(value)
            } else {
                Node::Num(value)
            });
        }
        row.checked_claim(program, query, p)
    }

    pub(crate) fn first<T>(
        mut self,
        program: &Program,
        query: &Query,
        p: &mut Pool,
        draw: impl FnOnce(usize) -> usize,
        mut check: impl FnMut(&Pool, String, &[Node]) -> Result<(T, usize), String>,
    ) -> Result<Option<T>, String> {
        let mut expected = Vec::with_capacity(self.fields.len());
        let size = self.size();
        let full = matches!(self.product.envelope, Envelope::Full);
        let profiles = match &mut self.product.envelope {
            Envelope::Profiles(axes) => std::mem::take(axes),
            _ => Vec::new(),
        };
        let mut replay = |rank| {
            let mark = p.mark();
            let result = self
                .row(program, query, p, rank, &mut expected)
                .map(|(claim, _)| check(p, claim, &expected));
            p.rewind(mark);
            result.ok().transpose()
        };
        if full {
            // For a small support the probes would cost at least one
            // read per key. Keep those checked keys in rank order and
            // draw only after every arithmetic and LF check has passed.
            let mut keys = Vec::new();
            for i in 0..size {
                let Some((key, _)) = replay(i)? else {
                    return Ok(None);
                };
                keys.push(key);
            }
            return Ok(Some(keys.swap_remove(draw(size))));
        }
        if !profiles.is_empty()
            && !line::check_profiles(&profiles, |rank| Ok(replay(rank)?.map(|(_, cost)| cost)))?
        {
            return Ok(None);
        }
        let (claim, corner) = self.row(program, query, p, draw(self.size()), &mut expected)?;
        if corner {
            let mut maximum = Vec::with_capacity(self.fields.len());
            let (other, _) = self.row(program, query, p, self.size() - 1, &mut maximum)?;
            check(p, other, &maximum)?;
        }
        check(p, claim, &expected).map(|(value, _)| Some(value))
    }
}

impl Product {
    // A rectangular product also tolerates independently bounded,
    // hidden proof arguments. No arithmetic relates two variables.
    fn rectangle(
        s: &mut State,
        bounds: &Domains,
        program: &Program,
        p: &mut Pool,
        query: &Query,
        proof: bool,
        mut left: usize,
    ) -> Option<Self> {
        let Term::Call(_, args) = &query.pattern()[query.root] else {
            return None;
        };
        let all = query.all;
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
            if program.fused(op, xs.len()) {
                return None;
            }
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
                if !matches!(s.scalar_test(op, xs, p), Some(Step::Done)) {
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
                // An evidence request cannot replace a path-dependent
                // private witness by the most expensive legal completion.
                if proof && last != 0 {
                    return None;
                }
                // Nonnegative int literals elaborate with an extra of_nat.
                // Use the most expensive legal shape for private evidence.
                s.heap[id] = Term::Num(window.select(p, last));
                continue;
            }
            size = size.checked_mul(window.len())?;
            if !all && !crossing && p.negative(lo) != p.negative(hi) {
                let first = window.select(p, 0);
                let high = window.select(p, last);
                crossing = p.negative(first) != p.negative(high);
            }
            axes.push(Axis {
                root: id,
                runs: window,
            });
        }
        // Field collection already charged for the first assignment.
        // Every additional rank replays every visible binder and goal.
        let extra = if all { size - 1 } else { usize::from(crossing) };
        let replay = shown.checked_add(s.goals.len())?.checked_add(1)?;
        left.checked_sub(s.goals.len())?
            .checked_sub(1)?
            .checked_sub(extra.checked_mul(replay)?)?;
        Some(Self {
            axes,
            size,
            derived: Vec::new(),
            envelope: if all {
                Envelope::Full
            } else {
                Envelope::Corner(crossing)
            },
        })
    }
}

impl State {
    fn checked_claim(
        &self,
        program: &Program,
        query: &Query,
        p: &mut Pool,
    ) -> Result<String, String> {
        for &goal in self.goals.iter().rev() {
            let Goal::Run(i) = goal else {
                return Err("unresolved answer goal".into());
            };
            let check = match &self.heap[self.get(i)] {
                Term::Define(out, expr) => self.scalar_test("=", &[*out, *expr], p),
                Term::Call(f, args) => self.scalar_test(f, args, p),
                _ => None,
            };
            if !matches!(check, Some(Step::Done)) {
                return Err("unresolved direct answer".into());
            }
        }
        if !self.ground(query, p) {
            return Err("unresolved answer".into());
        }
        self.claim(&self.proof_index(), query, p, program, false)?
            .ok_or_else(|| "unresolved computed input".into())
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
    if program.incomplete_family(name)
        || program.fused(name, args.len())
        || program.shared_decision(name)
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
    // An exact rank can also return evidence if it determines every
    // private argument. Otherwise retain the decoder's witness choice.
    let fallback_decoder = proof && (!c.spine.is_empty() || !query.inputs().is_empty());
    if fallback_decoder && direct.is_none() {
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
    // Nonempty arithmetic setup belongs to the same affine
    // certificate as the clause, including its arithmetic inputs.
    let computed = !query.inputs().is_empty();
    let eligible = direct
        .filter(|_| !args.is_empty() && (computed || setup.is_empty()) && c.indices.is_empty())
        .and_then(|(k, n)| Some((n.checked_sub(1)?, c.scalar_fields(k, query)?)));
    // Run the same root dispatch as DFS. A declaration whose head is
    // handled by a primitive (for example lt) does not enter its clause.
    let mut remaining = None;
    if let Some(plan) = eligible {
        let mut root = State {
            heap: s.heap.clone(),
            goals: setup.iter().rev().copied().map(Goal::Run).collect(),
            reconstruct: true,
            ..State::default()
        };
        if matches!(
            root.call(Goal::Run(query.root), program, p, false, None),
            Step::Done
        ) && root.calls.as_slice() == [(c.line, query.root)]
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
    if let Some((left, fields)) = remaining {
        let product = if fields.coupled || computed {
            match Product::components(&mut s, program, p, &projection, &facts, query, left) {
                Some(polynomial::Support::Empty) => return Census::Empty,
                Some(polynomial::Support::Finite(product)) => Some(product),
                None => None,
            }
        } else {
            Product::rectangle(&mut s, &facts.bounds, program, p, query, proof, left)
        };
        if let Some(product) = product {
            let fields = args.iter().map(|&i| s.get(i)).zip(fields.signed).collect();
            return Census::Ranked(Box::new(Ranked {
                state: s,
                fields,
                product,
                fallback_decoder,
            }));
        }
    }
    if fallback_decoder {
        return Census::Decoder;
    }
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
    let covered = |s: &State, all: &[Extent]| {
        let finite = |i| all[s.get(i)].bounded();
        args.iter().chain(query.inputs()).all(|&i| finite(i))
            && c.spine.iter().all(|a| match *a {
                Argument::Explicit(i) | Argument::Implicit(i) => finite(off + i),
                Argument::Decide => true,
                Argument::Premise(_) => false,
            })
    };
    if covered(&s, &all) {
        return Census::Exhaust;
    }
    if facts.equations.is_empty() {
        return Census::Decoder;
    }
    Extent::propagate(&mut all, &facts.equations);
    if covered(&s, &all) {
        Census::Exhaust
    } else {
        Census::Decoder
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{discovery, lf::Node, lf_parse};

    #[test]
    fn empty_before_product() {
        // Each earlier interval fits on its own. Their product cannot
        // be ranked in a machine word. The final quadratic has the
        // unique legal value -1 before applying the exclusion.
        for (cut, empty) in [("ne x -1", true), ("ne x 0", false)] {
            let source = format!(
                "p : nat -> nat -> nat -> nat -> int -> type = a b c d x =>
                 lt a 100000 & lt b 100000 & lt c 100000 & lt d 100000 &
                 lt (int_mul (int_add x x) (int_add x 2)) 0 & {cut}.
                 %query all p _ _ _ _ (sub 1 X)."
            );
            let mut k = Kernel::new(1_000_000);
            let mut parser = discovery::parser(&source).unwrap();
            parser.run(&mut k, false).unwrap();
            let program = parser.into_program().0;
            let q = &program.queries[0];
            let mut p = k.pool().clone();
            let plan = census_plan(&program, q, &mut p, false, Some((&k, 1_000_000)));
            assert_eq!(matches!(plan, Census::Empty), empty);
        }
    }

    fn direct(text: &str, rank: usize) -> Option<(usize, Vec<usize>)> {
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut k, false).unwrap();
        let program = parser.into_program().0;
        let q = &program.queries[0];
        let mut p = k.pool().clone();
        let Census::Ranked(r) = census_plan(&program, q, &mut p, false, Some((&k, 128))) else {
            return None;
        };
        let Envelope::Corner(_) = r.product.envelope else {
            return None;
        };
        let mut count = 0;
        let mut reads = 0;
        let cert = r
            .first(
                &program,
                q,
                &mut p,
                |n| {
                    count = n;
                    assert!(rank < n);
                    rank
                },
                |_, path, _| {
                    reads += 1;
                    Ok((path, 0))
                },
            )
            .unwrap()?;
        assert_eq!(reads, 1);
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
