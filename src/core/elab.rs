//! Bidirectional elaboration for implicit LF arguments. Holes exist for one
//! declaration only. Every result goes back through the explicit checker.
//! A hole is an opaque symbol during conversion. The kernel rejects symbols.
#[path = "coverage.rs"]
pub mod coverage;
#[path = "dictionaries.rs"]
mod dictionaries;
#[path = "local_defs.rs"]
mod local_defs;
use crate::lf::{Binder, Id, Kernel, NaturalOp, Node::*, INT, KIND, NAT, TYPE};
use crate::number::{zero, Word};
use crate::scope::{visible, Scope};
use crate::usage::{Qty, Tape, Use};
use dictionaries::Dictionaries;
use local_defs::Expansion;
pub use local_defs::{LocalDef, Locals};
use std::collections::{HashMap, HashSet};

const YOUNGER_HOLE: &str = "implicit argument escapes its scope";
const CAPTURE: &str = "implicit argument captures a younger binder";

#[derive(Clone, Copy)]
struct Hole {
    depth: usize,
    solution: Option<Id>,
}

#[derive(Clone, Copy)]
struct Deferred {
    equation: (Id, Id, usize),
    head: Option<Id>,
}

impl Deferred {
    fn new(l: Id, r: Id, depth: usize) -> Self {
        Self {
            equation: (l, r, depth),
            head: None,
        }
    }
}

// Free variables in the right hand side that become parameters are
// listed innermost first. Further binders inside it are left untouched.
struct Rebase<'a> {
    from: usize,
    to: usize,
    params: &'a [usize],
    avoid: Option<Id>,
    finish: bool,
    prune: bool,
}

// A product and a lambda each add one de Bruijn level. Save only
// their outer data while visiting the body, then rebuild inside out.
#[derive(Clone, Copy)]
enum Layer {
    Product(Qty, Id, Binder),
    Lambda(usize),
}

impl Layer {
    fn open(k: &Kernel, t: Id) -> Option<(Self, Id)> {
        match k.node(t) {
            Pi(q, a, b, vis) => Some((Self::Product(q, a, vis), b)),
            Lam(name, b) => Some((Self::Lambda(name), b)),
            _ => None,
        }
    }

    fn close(self, k: &mut Kernel, body: Id) -> Id {
        k.push(match self {
            Self::Product(q, a, vis) => Pi(q, a, body, vis),
            Self::Lambda(name) => Lam(name, body),
        })
    }
}

pub struct Goal {
    pub ty: Id,
    pub names: Vec<String>,
    pub grades: Vec<Qty>,
    pub domains: Vec<Id>,
}

/// Scope a set of LF matching equations to one kernel and one derivation.
/// The caller supplies the traversal. Matching alone never certifies a term.
pub fn matching<T>(k: &mut Kernel, run: impl FnOnce(&mut Matcher<'_>) -> T) -> T {
    let written = HashSet::new();
    run(&mut Matcher(Elab::new(k, &written, &[], None), Vec::new()))
}

// A declaration can supply partial equations while its other fields
// remain open. A returned telescope must be determined in full.
pub(crate) enum ResultTelescope {
    Declared,
    Returned(Id),
}

// Find erased parameters determined by a saturated application's result
// alone. Unknown source arguments are rigid markers, distinct from the
// fresh holes for this application. Start at the declaration or its
// checked return type. No equation may survive the match.
pub(crate) fn result_fields(
    k: &mut Kernel,
    names: &Scope,
    head: Id,
    source: ResultTelescope,
    arity: usize,
    expected: Id,
) -> Result<Vec<(usize, Id)>, String> {
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, &[], None);
    e.names = Some(names);
    let (mut ty, complete) = match source {
        ResultTelescope::Declared => (e.k.constant_type(head), false),
        ResultTelescope::Returned(t) => (t, true),
    };
    let mut holes = Vec::new();
    for i in 0..arity {
        ty = e.k.whnf(ty)?;
        let Pi(q, dom, body, vis) = e.k.node(ty) else {
            return Ok(Vec::new());
        };
        if e.k.fixed_under(body, 0) {
            ty = body;
            continue;
        }
        let hole = e.fresh(head, i + 1);
        if q == Qty::Zero && vis == Binder::Implicit {
            let domain = e.k.whnf(dom)?;
            if matches!(domain, TYPE | NAT)
                || complete && e.k.fixed_under(domain, 0) && e.k.rigid_head(domain).is_some()
            {
                holes.push((i, hole, domain));
            }
        }
        ty = e.k.subst(body, hole)?;
    }
    if complete && holes.len() != arity {
        return Ok(Vec::new());
    }
    match_fields(e, ty, expected, holes)
}

// Projection allocated these distinct markers at the root of a query.
// Make only the omitted type parameters flexible for this one comparison.
// The actual callback telescope must already be closed.
pub(crate) fn callback_fields(
    k: &mut Kernel,
    names: &Scope,
    goal: Id,
    actual: Id,
    markers: impl Iterator<Item = Id>,
) -> Result<Vec<(Id, Id)>, String> {
    if !k.fixed_under(actual, 0) {
        return Ok(Vec::new());
    }
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, &[], None);
    e.names = Some(names);
    let mut holes = Vec::new();
    for marker in markers {
        e.marker(
            marker,
            Hole {
                depth: 0,
                solution: None,
            },
        );
        holes.push((marker, marker, TYPE));
    }
    match_fields(e, goal, actual, holes)
}

fn match_fields(
    mut e: Elab<'_>,
    ty: Id,
    expected: Id,
    holes: Vec<(usize, Id, Id)>,
) -> Result<Vec<(usize, Id)>, String> {
    if holes.is_empty() || !e.compatible(ty, expected, 0)? {
        return Ok(Vec::new());
    }
    e.constrain(ty, expected, 0)?;
    let result = e.copy(ty, 0, 0, None, false)?;
    if !e.k.equal(result, expected)? {
        return Ok(Vec::new());
    }
    let mut fields = Vec::new();
    for (i, hole, domain) in holes {
        if e.holes[&hole].solution.is_some() {
            let value = e.copy(hole, 0, 0, None, true)?;
            if e.k.fixed_under(value, 0) {
                e.k.check_closed(value, domain, false)?;
            }
            fields.push((i, value));
        }
    }
    Ok(fields)
}

pub struct Matcher<'a>(Elab<'a>, Vec<Alternative>);

struct Alternative {
    boundary: bool,
    mark: crate::lf::Mark,
    trail: usize,
    solved: usize,
    pending: Vec<Deferred>,
}

impl Matcher<'_> {
    pub fn kernel(&mut self) -> &mut Kernel {
        self.0.k
    }

    pub fn fresh(&mut self, head: Id, position: usize, depth: usize) -> Id {
        self.0.fresh_at(head, position, depth)
    }

    pub fn normal(&mut self, term: Id, depth: usize) -> Result<Id, String> {
        self.0.normal(term, depth)
    }

    /// Reject rigid clashes early. A successful match can still have
    /// equations to discharge by subsequent matches and final checking.
    pub fn constrain(&mut self, lhs: Id, rhs: Id, depth: usize) -> Result<bool, String> {
        if !self.0.compatible(lhs, rhs, depth)? {
            return Ok(false);
        }
        self.0.constrain(lhs, rhs, depth)?;
        Ok(true)
    }

    /// An earlier occurrence can determine a repeated parameter within
    /// one match. Only a fixed goal and a complete substitution permit
    /// the second rigid-head comparison at the original binder depth.
    pub fn solved_clash(&mut self, lhs: Id, rhs: Id, depth: usize) -> Result<bool, String> {
        Ok(self.0.pending.is_empty()
            && self.0.solved == self.0.holes.len()
            && self.0.k.fixed_under(rhs, depth)
            && !self.0.compatible(lhs, rhs, depth)?)
    }

    pub fn finish(&mut self, term: Id) -> Result<Id, String> {
        self.0.copy(term, 0, 0, None, true)
    }

    fn push(&mut self, boundary: bool) {
        let e = &mut self.0;
        self.1.push(Alternative {
            boundary,
            mark: e.k.mark(),
            trail: e.trail.get_or_insert_with(Vec::new).len(),
            pending: e.pending.clone(),
            solved: e.solved,
        });
    }

    /// Save an alternative inside an attempt. Reject alternatives in
    /// reverse order. Ending the attempt commits or rejects any still
    /// open in its scope, including solutions from successful subattempts.
    pub fn save(&mut self) -> Result<(), String> {
        if self.1.is_empty() {
            return Err("matcher alternative outside an attempt".into());
        }
        for _ in 0..self.0.pending.len() {
            self.0.k.tick()?;
        }
        self.push(false);
        Ok(())
    }

    /// Reject one alternative without crossing the current attempt or
    /// restoring fuel. No identifier allocated since save remains valid.
    pub fn reject(&mut self) -> Result<(), String> {
        if self.1.last().is_none_or(|saved| saved.boundary) {
            return Err("no matcher alternative in this attempt".into());
        }
        self.rollback();
        Ok(())
    }

    fn rollback(&mut self) {
        let saved = self.1.pop().unwrap();
        let e = &mut self.0;
        for (id, old) in e.trail.as_mut().unwrap().drain(saved.trail..).rev() {
            if let Some(h) = old {
                e.holes.insert(id, h);
            } else {
                e.holes.remove(&id);
            }
        }
        e.k.discard_failed(saved.mark);
        e.pending = saved.pending;
        e.solved = saved.solved;
    }

    /// Commit on Some. On rejection or error the next alternative sees the
    /// original equations and kernel arena, but work still consumes fuel.
    pub fn attempt<T>(
        &mut self,
        run: impl FnOnce(&mut Self) -> Result<Option<T>, String>,
    ) -> Result<Option<T>, String> {
        let depth = self.1.len();
        self.push(true);
        let result = run(self);
        if matches!(result, Ok(Some(_))) {
            self.1.truncate(depth);
        } else {
            while self.1.len() > depth {
                self.rollback();
            }
        }
        if depth == 0 {
            self.0.trail = None;
        }
        result
    }
}

struct Elab<'a> {
    dictionaries: Dictionaries,
    expansion: Option<Box<Expansion<'a>>>,
    names: Option<&'a Scope>,
    focus: Option<Id>,
    slots: &'a [(Id, Option<Id>)],
    scope: Vec<(usize, Qty)>,
    weights: HashMap<Id, Qty>,
    enclosing: Vec<(usize, Id)>,
    goal: Option<Goal>,
    k: &'a mut Kernel,
    written: &'a HashSet<Id>,
    locals: Vec<Id>,
    holes: HashMap<Id, Hole>,
    external_markers: bool,
    trail: Option<Vec<(Id, Option<Hole>)>>,
    pending: Vec<Deferred>,
    solved: usize,
    parameters: HashMap<Id, Id>,
}

impl<'a> Elab<'a> {
    fn new(k: &'a mut Kernel, written: &'a HashSet<Id>, locals: &[Id], focus: Option<Id>) -> Self {
        Self {
            k,
            written,
            dictionaries: Dictionaries::default(),
            expansion: None,
            names: None,
            focus,
            slots: &[],
            locals: locals.to_vec(),
            holes: HashMap::new(),
            external_markers: false,
            trail: None,
            pending: Vec::new(),
            solved: 0,
            parameters: HashMap::new(),
            scope: Vec::new(),
            weights: HashMap::new(),
            enclosing: Vec::new(),
            goal: None,
        }
    }
}

pub fn elaborate(
    k: &mut Kernel,
    written: &HashSet<Id>,
    term: Id,
    expected: Option<Id>,
) -> Result<Id, String> {
    in_context(k, written, term, expected, &[])
}

pub fn in_context(
    k: &mut Kernel,
    written: &HashSet<Id>,
    term: Id,
    expected: Option<Id>,
    locals: &[Id],
) -> Result<Id, String> {
    Elab::new(k, written, locals, None)
        .elaborate(term, expected)
        .map(|(v, _)| v)
}

pub(crate) fn in_source(
    k: &mut Kernel,
    written: &HashSet<Id>,
    term: Id,
    expected: Option<Id>,
    names: &Scope,
) -> Result<Id, String> {
    in_bindings(k, written, term, expected, names, &Locals::default()).map(|(v, _)| v)
}

pub(crate) fn in_bindings(
    k: &mut Kernel,
    written: &HashSet<Id>,
    term: Id,
    expected: Option<Id>,
    names: &Scope,
    bindings: &Locals,
) -> Result<(Id, Option<Id>), String> {
    let mut e = Elab::new(k, written, &[], None);
    e.names = Some(names);
    e.use_bindings(bindings);
    e.elaborate(term, expected)
}

impl Elab<'_> {
    fn elaborate(mut self, term: Id, expected: Option<Id>) -> Result<(Id, Option<Id>), String> {
        let (v, ty) = self.term(term, expected)?;
        self.resolve_dictionaries(0, true)?;
        self.validate_locals(&[])?;
        // Only a typed local family can expose a lambda without an
        // expected type. Its proposed kind must be rechecked at the
        // definition boundary just like an explicit signature.
        let kind =
            (self.expansion.is_some() && expected.is_none() && matches!(self.k.node(v), Lam(..)))
                .then_some(ty);
        if self.holes.is_empty() {
            return Ok((v, kind));
        }
        let d = self.locals.len();
        let mut close = |t| self.copy(t, d, d, None, true);
        Ok((close(v)?, kind.map(close).transpose()?))
    }
}

pub fn filled(
    k: &mut Kernel,
    written: &HashSet<Id>,
    t: Id,
    ty: Id,
    slots: &[(Id, Option<Id>)],
    bindings: &Locals,
) -> Result<(), String> {
    let mut e = Elab::new(k, written, &[], None);
    e.slots = slots;
    e.use_bindings(bindings);
    let (v, _) = e.term(t, Some(ty))?;
    e.resolve_dictionaries(0, true)?;
    e.validate_locals(&[])?;
    let term = e.copy(v, 0, 0, None, true)?;
    e.k.check_closed(term, ty, true)
}

// Obtain a local expected type without giving the trusted checker
// a rule for holes. Solved implicit arguments may come from later siblings.
pub fn inspect(
    k: &mut Kernel,
    written: &HashSet<Id>,
    t: Id,
    ty: Id,
    marker: Id,
    slots: &[(Id, Option<Id>)],
    bindings: &Locals,
) -> Result<Goal, String> {
    let mut e = Elab::new(k, written, &[], Some(marker));
    e.slots = slots;
    e.use_bindings(bindings);
    let (term, _) = e.term(t, Some(ty))?;
    e.resolve_dictionaries(0, true)?;
    let mut g = e
        .goal
        .take()
        .ok_or("hole outside a checkable position".to_string())?;
    let d = g.domains.len();
    g.ty = e.copy(g.ty, d, d, None, true)?;
    for (i, dom) in g.domains.iter_mut().enumerate() {
        *dom = e.copy(*dom, i, i, None, true)?;
    }
    // Earlier holes may leave some enclosing assumptions for later
    // ones. Once a single slot remains we can infer exact hole budgets.
    let partial = slots
        .iter()
        .any(|&(id, value)| id != marker && value.is_none());
    // Demand is coordinatewise, even across additive joins. Two sweeps
    // suffice for the finite differences of every enclosing binder.
    let mut tape = Tape::new(partial);
    let mut absent = HashMap::new();
    let mut present = HashMap::new();
    e.demand(term, 0, false, &mut tape, &mut absent)?;
    e.demand(term, 0, true, &mut tape, &mut present)?;
    for (level, binder) in e.enclosing {
        let budget = g.grades[level];
        if budget == Qty::Many {
            continue;
        }
        let Some(&a) = absent.get(&binder) else {
            // The entire binder occurs inside erased syntax.
            g.grades[level] = Qty::Many;
            continue;
        };
        if partial && budget == Qty::One {
            if a == Qty::Many {
                return Err("already duplicated linear assumption".to_string());
            }
            g.grades[level] = match present[&binder] {
                Qty::Many => Qty::Zero,
                Qty::One => Qty::One,
                Qty::Zero => Qty::Many,
            };
            continue;
        }
        g.grades[level] = match (a == budget, present[&binder] == budget) {
            (true, false) => Qty::Zero,
            (false, true) => Qty::One,
            (true, true) => Qty::Many,
            (false, false) => return Err("no admissible usage for this hole".to_string()),
        };
    }
    Ok(g)
}

impl Elab<'_> {
    // A fresh inference hole is always a Symbol. A caller supplying
    // marker IDs for substitution can also name other syntax.
    fn marker(&mut self, id: Id, hole: Hole) {
        self.external_markers = true;
        self.holes.insert(id, hole);
    }

    fn demand(
        &mut self,
        t: Id,
        d: usize,
        fill: bool,
        tape: &mut Tape,
        measured: &mut HashMap<Id, Qty>,
    ) -> Result<Use, String> {
        self.k.tick()?;
        if Some(t) == self.focus {
            let mut u = 0;
            if fill {
                for level in 0..d {
                    let v = tape.var(level);
                    u = tape.app(u, Qty::One, v);
                }
            }
            return Ok(u);
        }
        if let Some(h) = self.holes.get(&t).copied() {
            return self.demand(
                h.solution.ok_or("ambiguous implicit demand".to_string())?,
                h.depth,
                fill,
                tape,
                measured,
            );
        }
        Ok(match self.k.node(t) {
            Var(i) => tape.var(d - 1 - i),
            Lam(_, mut b) => {
                let mut lambdas = vec![t];
                while let Lam(_, inner) = self.k.node(b) {
                    if self.focus == Some(b) {
                        break;
                    }
                    self.k.tick()?;
                    lambdas.push(b);
                    b = inner;
                }
                let mut u = self.demand(b, d + lambdas.len(), fill, tape, measured)?;
                while let Some(id) = lambdas.pop() {
                    let (outer, actual) = tape.discharge(u, d + lambdas.len());
                    measured.insert(id, actual);
                    u = outer;
                }
                u
            }
            Proj(_, x) | Inj(_, x) => self.demand(x, d, fill, tape, measured)?,
            Pair(x, y) => {
                let l = self.demand(x, d, fill, tape, measured)?;
                let r = self.demand(y, d, fill, tape, measured)?;
                tape.alternatives(l, r, d)
            }
            Cases(x, l, r) => {
                let u = self.demand(x, d, fill, tape, measured)?;
                let left = self.demand(l, d, fill, tape, measured)?;
                let right = self.demand(r, d, fill, tape, measured)?;
                let arms = tape.alternatives(left, right, d);
                tape.app(u, Qty::One, arms)
            }
            App(f, x) | Counter(x, f) | Cut(f, x) | Unpack(f, x) => {
                let q = self.weights.get(&t).copied().unwrap_or(Qty::One);
                let u = self.demand(f, d, fill, tape, measured)?;
                if q == Qty::Zero {
                    u
                } else {
                    let v = self.demand(x, d, fill, tape, measured)?;
                    tape.app(u, q, v)
                }
            }
            _ => 0,
        })
    }

    fn fresh(&mut self, head: Id, pos: usize) -> Id {
        self.fresh_at(head, pos, self.locals.len())
    }

    fn fresh_at(&mut self, head: Id, pos: usize, depth: usize) -> Id {
        let name = format!("argument {} of {}", pos, self.k.render(head, 4));
        let id = self.k.symbol(name);
        if let Some(log) = &mut self.trail {
            log.push((id, None));
        }
        self.holes.insert(
            id,
            Hole {
                depth,
                solution: None,
            },
        );
        id
    }

    // Rebase free indices from one context into a prefix or extension.
    // Follow solutions at their own depth. Never let a younger local escape
    // by hiding it inside the unsolved dependency of an older hole.
    fn copy(
        &mut self,
        t: Id,
        from: usize,
        to: usize,
        avoid: Option<Id>,
        finish: bool,
    ) -> Result<Id, String> {
        self.copy_at(
            t,
            0,
            &Rebase {
                from,
                to,
                params: &[],
                avoid,
                finish,
                prune: false,
            },
        )
    }

    fn copy_at(&mut self, t: Id, under: usize, map: &Rebase<'_>) -> Result<Id, String> {
        // Only final copies can reuse results. During unification a hole
        // can still change its solution, and an occurs check must run.
        if map.finish && map.params.is_empty() && map.avoid.is_none() {
            if let Some(e) = &self.expansion {
                let key = (t, under, map.from, map.to);
                if let Some(&v) = e.solved.get(&key) {
                    self.k.tick()?;
                    return Ok(v);
                }
                let v = self.rebase(t, under, map)?;
                self.expansion.as_mut().unwrap().solved.insert(key, v);
                return Ok(v);
            }
        }
        self.rebase(t, under, map)
    }

    fn rebase(&mut self, mut t: Id, mut under: usize, map: &Rebase<'_>) -> Result<Id, String> {
        enum Frame {
            Bind(Layer),
            Apply(Id, Id),
        }
        let mut frames = Vec::new();
        let mut out = loop {
            self.k.tick()?;
            if Some(t) == map.avoid {
                return Err("occurs check in implicit argument".to_string());
            }
            if self.k.fixed_under(t, under) {
                break t;
            }
            if map.prune {
                if let Some(m) = self.flexible(t) {
                    break self.restrict(m, t, under, map)?;
                }
            }
            if self.external_markers || matches!(self.k.node(t), Symbol(_)) {
                if let Some(h) = self.holes.get(&t).copied() {
                    if let Some(v) = h.solution {
                        if map.params.is_empty() {
                            break self.copy(v, h.depth, map.to + under, map.avoid, map.finish)?;
                        }
                        t = self.copy(v, h.depth, map.from + under, map.avoid, false)?;
                        continue;
                    }
                    if map.finish {
                        return Err(format!(
                            "cannot infer implicit {}. Supply it in braces",
                            self.k.render(t, 2)
                        ));
                    }
                    if h.depth > map.to {
                        return Err(YOUNGER_HOLE.to_string());
                    }
                    break t;
                }
            }
            if let Some((mut layer, body)) = Layer::open(self.k, t) {
                if let Layer::Product(_, a, _) = &mut layer {
                    *a = self.copy_at(*a, under, map)?;
                }
                frames.push(Frame::Bind(layer));
                under += 1;
                t = body;
                continue;
            }
            let n = match self.k.node(t) {
                Var(i) if i >= under => {
                    let rel = i - under;
                    if rel >= map.from {
                        return Err("unbound index in implicit argument".to_string());
                    }
                    if map.from == map.to && map.params.is_empty() {
                        break t;
                    }
                    if rel < map.from.saturating_sub(map.to) {
                        let j = map
                            .params
                            .iter()
                            .position(|&x| x == rel)
                            .ok_or(CAPTURE.to_string())?;
                        Var(under + j)
                    } else {
                        Var(i + map.to + map.params.len() - map.from)
                    }
                }
                App(f, x) => {
                    frames.push(Frame::Apply(f, x));
                    t = f;
                    continue;
                }
                With(a, b) => With(self.copy_at(a, under, map)?, self.copy_at(b, under, map)?),
                Pair(a, b) => Pair(self.copy_at(a, under, map)?, self.copy_at(b, under, map)?),
                Cut(a, b) => Cut(self.copy_at(a, under, map)?, self.copy_at(b, under, map)?),
                Unpack(a, b) => Unpack(self.copy_at(a, under, map)?, self.copy_at(b, under, map)?),
                Counter(a, b) => {
                    Counter(self.copy_at(a, under, map)?, self.copy_at(b, under, map)?)
                }
                Inj(l, a) => Inj(l, self.copy_at(a, under, map)?),
                Cases(s, l, r) => Cases(
                    self.copy_at(s, under, map)?,
                    self.copy_at(l, under, map)?,
                    self.copy_at(r, under, map)?,
                ),
                Proj(l, a) => Proj(l, self.copy_at(a, under, map)?),
                Not(a) => Not(self.copy_at(a, under, map)?),
                _ => break t,
            };
            break self.k.push(n);
        };
        while let Some(frame) = frames.pop() {
            match frame {
                Frame::Bind(layer) => {
                    under -= 1;
                    out = layer.close(self.k, out);
                }
                Frame::Apply(f, x) => {
                    let arg = self.copy_at(x, under, map)?;
                    // A newly filled family can expose a beta redex. Keep
                    // the original head for the flexibility test, so an
                    // unrelated lambda keeps its original application.
                    if let Lam(_, body) = self.k.node(out) {
                        if self.flexible(f).is_some() {
                            out = self.k.subst(body, arg)?;
                            continue;
                        }
                    }
                    out = self.k.push(App(out, arg));
                }
            }
        }
        Ok(out)
    }

    fn normal(&mut self, x: Id, d: usize) -> Result<Id, String> {
        let y = if self.holes.is_empty() {
            x
        } else {
            self.copy(x, d, d, None, false)?
        };
        self.k.whnf(y)
    }
    // A constructor clash cannot disappear after solving another hole.
    // Keep stuck computations and unsolved applications for the final check.
    fn compatible(&mut self, x: Id, y: Id, d: usize) -> Result<bool, String> {
        // Shared syntax is reflexive in one telescope. A symbol can
        // still refer to a younger local, so check its scope as usual.
        if x == y && self.k.fixed_under(x, d) {
            return Ok(true);
        }
        let x = self.normal(x, d)?;
        let y = self.normal(y, d)?;
        if let (Num(m), Num(n)) | (Integer(m), Integer(n)) = (self.k.node(x), self.k.node(y)) {
            return Ok(m.same(n));
        }
        // Under an LF binder the parameter itself is rigid. A constructor
        // cannot become that local by solving other indices. Without this
        // clash test, a later failure could recursively try every object
        // constructor as the typing derivation for a fresh variable.
        match (self.k.node(x), self.k.node(y)) {
            (Var(i), Var(j)) => return Ok(i == j),
            (Var(_), _) if self.k.rigid_head(y).is_some() => return Ok(false),
            (_, Var(_)) if self.k.rigid_head(x).is_some() => return Ok(false),
            _ => (),
        }
        if let (Some(a), Some(b)) = (self.k.rigid_head(x), self.k.rigid_head(y)) {
            if a != b {
                return Ok(false);
            }
            if let (App(f, u), App(g, v)) = (self.k.node(x), self.k.node(y)) {
                return Ok(self.compatible(f, g, d)? && self.compatible(u, v, d)?);
            }
        }
        Ok(true)
    }

    fn bind(&mut self, m: Id, t: Id, d: usize) -> Result<(), String> {
        self.abstract_over(m, &[], t, d)
    }

    // Solve ?F x1 ... xn = rhs by abstraction. Only distinct rigid
    // locals introduced after F was allocated are pattern parameters.
    // Decomposing a non-pattern application as though its head were
    // injective could invent a solution. Leave it for later constraints.
    fn flexible(&self, mut t: Id) -> Option<Id> {
        while let App(f, _) = self.k.node(t) {
            t = f;
        }
        if self.holes.contains_key(&t) {
            Some(t)
        } else {
            None
        }
    }
    // A pattern can depend on its lexical prefix plus the distinct
    // younger variables supplied here, listed from last to first.
    fn pattern(&mut self, m: Id, mut lhs: Id, d: usize) -> Result<Option<Vec<usize>>, String> {
        let depth = self.holes[&m].depth;
        let mut params = Vec::new();
        while let App(f, arg) = self.k.node(lhs) {
            let v = self.normal(arg, d)?;
            let Var(i) = self.k.node(v) else {
                return Ok(None);
            };
            if i >= d.saturating_sub(depth) || params.contains(&i) {
                return Ok(None);
            }
            params.push(i);
            lhs = f;
        }
        Ok(Some(params))
    }

    fn abstract_over(&mut self, m: Id, params: &[usize], rhs: Id, d: usize) -> Result<(), String> {
        let depth = self.holes[&m].depth;
        let mut sol = self.copy_at(
            rhs,
            0,
            &Rebase {
                from: d,
                to: depth,
                params,
                avoid: Some(m),
                finish: false,
                prune: d > depth,
            },
        )?;
        for i in 0..params.len() {
            sol = self.k.lambda(format!("inferred{}", i), sol);
        }
        let hole = self.holes.get_mut(&m).unwrap();
        if let Some(log) = &mut self.trail {
            log.push((m, Some(*hole)));
        }
        // Canonicalizing an existing solution is a trailed edit, but
        // only the first assignment can make progress on pending work.
        if hole.solution.replace(sol).is_none() {
            self.solved += 1;
        }
        Ok(())
    }

    // Factor m through a fresh unknown at the shared lexical depth.
    // The surviving variables become its explicit arguments. There is
    // no default for that unknown. Another equation must determine it.
    fn project_pattern(
        &mut self,
        m: Id,
        params: &[usize],
        d: usize,
        base: usize,
        keep: impl Iterator<Item = usize>,
    ) -> Result<Id, String> {
        let mut term = self.fresh_at(m, 1, base);
        for i in keep {
            self.k.tick()?;
            let v = self.k.push(Var(i));
            term = self.k.push(App(term, v));
        }
        self.abstract_over(m, params, term, d)?;
        Ok(term)
    }

    // Intersect a nested pattern's possible dependencies with the support
    // of the hole currently being solved. Binders introduced inside the
    // right hand side stay in scope. A rigid escape still fails in copy_at.
    fn restrict(&mut self, m: Id, t: Id, under: usize, map: &Rebase<'_>) -> Result<Id, String> {
        if Some(m) == map.avoid {
            return Err("occurs check in implicit argument".into());
        }
        let d = map.from + under;
        let h = self.holes[&m];
        if h.solution.is_some() {
            let solved = self.normal(t, d)?;
            return self.copy_at(solved, under, map);
        }
        if h.depth > d {
            return Err(YOUNGER_HOLE.to_string());
        }
        // Decide once for the whole spine. Its prefixes cannot justify
        // further pruning. Retain a non-pattern unchanged if in scope,
        // otherwise defer until its head is known.
        let unchanged = Rebase {
            prune: false,
            ..*map
        };
        let Some(args) = self.pattern(m, t, d)? else {
            return match self.copy_at(t, under, &unchanged) {
                Err(e) if e == CAPTURE => Err(YOUNGER_HOLE.to_string()),
                result => result,
            };
        };
        let survives =
            |&i: &usize| i < under || i >= d - map.to || map.params.contains(&(i - under));
        if h.depth <= map.to && args.iter().all(survives) {
            return self.copy_at(t, under, &unchanged);
        }
        let common = h.depth.min(map.to);
        let keep = (d - h.depth..d - common)
            .rev()
            .chain(args.iter().rev().copied())
            .filter(survives);
        let smaller = self.project_pattern(m, &args, d, common, keep)?;
        self.copy_at(smaller, under, &unchanged)
    }

    fn solve_pattern(&mut self, m: Id, lhs: Id, rhs: Id, d: usize) -> Result<(), String> {
        let Some(args) = self.pattern(m, lhs, d)? else {
            // A nonempty pattern needs a variable younger than its head.
            // At the original depth there is no such variable, and a
            // rigid opposite head cannot turn into a solvable hole.
            let mut deferred = Deferred::new(lhs, rhs, d);
            if self.holes[&m].depth == d && self.k.rigid_head(rhs).is_some() {
                deferred.head = Some(m);
            }
            self.pending.push(deferred);
            return Ok(());
        };
        if let Some(n) = self.flexible(rhs) {
            let Some(other) = self.pattern(n, rhs, d)? else {
                self.pending.push(Deferred::new(lhs, rhs, d));
                return Ok(());
            };
            if m == n {
                if args.len() != other.len() {
                    self.pending.push(Deferred::new(lhs, rhs, d));
                } else if args != other {
                    // For the same head, support must agree positionally.
                    let keep = args
                        .iter()
                        .zip(&other)
                        .rev()
                        .filter_map(|(&i, &j)| (i == j).then_some(i));
                    self.project_pattern(m, &args, d, self.holes[&m].depth, keep)?;
                }
                return Ok(());
            }
        }
        self.abstract_over(m, &args, rhs, d)
    }

    // Collect information from matching spines. The kernel subsequently
    // decides conversion, including arithmetic that was stuck on a hole.
    fn constrain(&mut self, l: Id, r: Id, d: usize) -> Result<(), String> {
        let before = self.solved;
        self.unify(l, r, d)?;
        self.retry(before)
    }

    fn retry(&mut self, mut before: usize) -> Result<(), String> {
        // A later argument or expected type can fix a flexible head,
        // even when its original arguments were outside the pattern fragment.
        // Revisit the equation at the depth where its indices were valid.
        // Each additional round requires a previously unsolved hole to
        // have acquired a solution. Ambiguity remains an error at readback.
        while self.solved != before && !self.pending.is_empty() {
            before = self.solved;
            for job in std::mem::take(&mut self.pending) {
                if job.head.is_some_and(|m| self.holes[&m].solution.is_none()) {
                    self.k.tick()?;
                    self.pending.push(job);
                } else {
                    let (x, y, depth) = job.equation;
                    self.unify(x, y, depth)?;
                }
            }
        }
        Ok(())
    }
    fn same_summand(&mut self, x: Id, y: Id, d: usize) -> Result<bool, String> {
        let a = self.normal(x, d)?;
        let b = self.normal(y, d)?;
        Ok(a == b
            || match (self.k.node(a), self.k.node(b)) {
                (Num(m), Num(n)) => m.same(n),
                (Var(i), Var(j)) => i == j,
                _ => false,
            })
    }
    // Peel a natural equation only where the remaining operand has a
    // unique preimage. The ordinary scoped unifier handles the leaf, and
    // conversion still checks the original equation after substitution.
    fn invert_natural(&mut self, mut expr: Id, mut value: Word, d: usize) -> Result<(), String> {
        while let Some((op, x, y)) = self.k.natural_application(expr) {
            let x = self.k.whnf(x)?;
            let y = self.k.whnf(y)?;
            let (known, rest) = match (self.k.node(x), self.k.node(y)) {
                (Num(n), _) => (n, y),
                (_, Num(n)) => (n, x),
                _ => {
                    // A later index or premise may determine one operand.
                    if !self.k.fixed_under(expr, d) {
                        let target = self.k.push(Num(value));
                        self.pending.push(Deferred::new(expr, target, d));
                    }
                    return Ok(());
                }
            };
            match op {
                NaturalOp::Add => {
                    if self.k.pool.less(value, known) {
                        return Ok(());
                    }
                    self.k.pool.sub(&mut value, known);
                }
                NaturalOp::Mul => {
                    // Division by zero has no unique inverse, even at zero.
                    let Some((quotient, remainder)) = self.k.pool.divide(value, known) else {
                        return Ok(());
                    };
                    if !remainder.same(zero()) {
                        return Ok(());
                    }
                    value = quotient;
                }
            }
            expr = rest;
        }
        if self.flexible(expr).is_some() {
            let target = self.k.push(Num(value));
            self.unify(expr, target, d)?;
        }
        Ok(())
    }
    fn unify(&mut self, l: Id, r: Id, d: usize) -> Result<(), String> {
        // A solution for a domain or function can constrain the next
        // equation. Visit children in source order at their own depth.
        let mut work = Vec::new();
        let mut next = Some((l, r, d));
        while let Some((l, r, d)) = next {
            // Only solve equations that can mention a hole. Local
            // variables in scope are fixed, and the kernel still
            // decides conversion of the complete instantiated terms.
            if l != r
                && !self.holes.is_empty()
                && !(self.k.fixed_under(l, d) && self.k.fixed_under(r, d))
            {
                match self.try_unify(l, r, d, &mut work) {
                    // A younger hole can still become a closed term.
                    // Defer only the equation that would capture it.
                    Err(e) if e == YOUNGER_HOLE => self.pending.push(Deferred::new(l, r, d)),
                    result => result?,
                }
            }
            next = work.pop();
        }
        Ok(())
    }

    fn try_unify(
        &mut self,
        l: Id,
        r: Id,
        d: usize,
        work: &mut Vec<(Id, Id, usize)>,
    ) -> Result<(), String> {
        // Keep a source-visible name when a closed type solves a bare
        // implicit. Unfolding can expose a private dependency during
        // replay. Later constraints still compare by conversion.
        if let Some(names) = self.names {
            for (hole, mut ty) in [(l, r), (r, l)] {
                if self.holes.get(&hole).is_none_or(|h| h.solution.is_some()) {
                    continue;
                }
                while let Some(value) = self.holes.get(&ty).and_then(|h| h.solution) {
                    self.k.tick()?;
                    ty = value;
                }
                if matches!(self.k.node(ty), Const)
                    && self.k.constant_type(ty) == TYPE
                    && self.k.rigid_head(ty).is_none()
                    && self.k.spelling(ty).is_some_and(|name| visible(names, name))
                {
                    return self.bind(hole, ty, d);
                }
            }
        }
        let a = self.normal(l, d)?;
        let b = self.normal(r, d)?;
        if a == b {
            return Ok(());
        }
        let x = self.holes.get(&a).copied();
        let y = self.holes.get(&b).copied();
        if let Some(h) = x {
            if let Some(j) = y {
                if j.depth > h.depth {
                    return self.bind(b, a, d);
                }
            }
            return self.bind(a, b, d);
        }
        if y.is_some() {
            return self.bind(b, a, d);
        }
        // Refutation is involutive. Peel matching heads, or invert the
        // known side when a double negative has already reduced there.
        match (self.k.node(a), self.k.node(b)) {
            (Not(x), Not(y)) => {
                work.push((x, y, d));
                return Ok(());
            }
            (Not(x), _) if self.holes.contains_key(&x) => {
                let dual = self.k.push(Not(b));
                work.push((x, dual, d));
                return Ok(());
            }
            (_, Not(y)) if self.holes.contains_key(&y) => {
                let dual = self.k.push(Not(a));
                work.push((y, dual, d));
                return Ok(());
            }
            _ => (),
        }
        match (self.flexible(a), self.flexible(b)) {
            (Some(m), _) => return self.solve_pattern(m, a, b, d),
            (None, Some(m)) => return self.solve_pattern(m, b, a, d),
            _ => (),
        }
        match (self.k.node(a), self.k.node(b)) {
            (App(..), Num(n)) => self.invert_natural(a, n, d),
            (Num(n), App(..)) => self.invert_natural(b, n, d),
            // Congruence is one-way for an arbitrary family. Decompose
            // only a common free constructor, after unfolding definitions.
            // An independent premise can still determine either index.
            (App(f, x), App(g, y)) => {
                // Addition is cancellative in either argument when
                // the other one agrees. It is not jointly injective.
                if let (Some((left, u, v)), Some((right, s, t))) =
                    (self.k.natural_application(a), self.k.natural_application(b))
                {
                    if matches!((left, right), (NaturalOp::Add, NaturalOp::Add)) {
                        if self.same_summand(v, t, d)? {
                            work.push((u, s, d));
                            return Ok(());
                        }
                        if self.same_summand(u, s, d)? {
                            work.push((v, t, d));
                            return Ok(());
                        }
                    }
                    // One side may become a numeral after another equation.
                    if !self.k.fixed_under(a, d) || !self.k.fixed_under(b, d) {
                        self.pending.push(Deferred::new(a, b, d));
                    }
                    return Ok(());
                }
                if let Some(head) = self.k.rigid_head(a) {
                    if self.k.rigid_head(b) == Some(head) {
                        work.push((x, y, d));
                        work.push((f, g, d));
                    }
                }
                Ok(())
            }
            (With(f, x), With(g, y)) | (Pair(f, x), Pair(g, y)) => {
                work.push((x, y, d));
                work.push((f, g, d));
                Ok(())
            }
            (Pi(q, s, x, _), Pi(p, t, y, _)) if q == p => {
                work.push((x, y, d + 1));
                work.push((s, t, d));
                Ok(())
            }
            (Lam(_, x), Lam(_, y)) => {
                work.push((x, y, d + 1));
                Ok(())
            }
            (Inj(i, x), Inj(j, y)) if i == j => {
                work.push((x, y, d));
                Ok(())
            }
            _ => Ok(()),
        }
    }
    fn term(&mut self, t: Id, expected: Option<Id>) -> Result<(Id, Id), String> {
        self.k.tick()?;
        let d = self.locals.len();
        let want = match expected {
            Some(a) => Some(self.normal(a, d)?),
            None => None,
        };
        if self.focus == Some(t) {
            let ty = want.ok_or("hole needs an expected type".to_string())?;
            if self.scope.len() != self.locals.len() {
                return Err("unsupported type-level hole".to_string());
            }
            let names = self
                .scope
                .iter()
                .map(|&(n, _)| self.k.binder_name(n).to_string())
                .collect();
            let grades = self.scope.iter().map(|&(_, q)| q).collect();
            self.goal = Some(Goal {
                ty,
                names,
                grades,
                domains: self.locals.clone(),
            });
            return Ok((t, ty));
        }
        if matches!(self.k.node(t), Symbol(_)) {
            if let Some(group) = self.expansion.as_ref().and_then(|e| e.group(t)) {
                self.elaborate_defs(group)?;
                return self.term(group.body, expected);
            }
            if let Some(&(_, replacement)) = self.slots.iter().find(|&&(id, _)| id == t) {
                return match replacement {
                    Some(value) => self.term(value, expected),
                    None => Ok((t, want.ok_or("hole needs an expected type".to_string())?)),
                };
            }
        }
        let (v, ty) = match self.k.node(t) {
            Symbol(_) if self.expansion.as_ref().is_some_and(|e| e.contains(t)) => {
                self.spine(t, want)?
            }
            Symbol(_) if self.parameters.contains_key(&t) => (t, self.parameters[&t]),
            Const if t == self.k.one && want.is_some_and(|a| a != TYPE && a != KIND) => {
                let unit = self.k.lookup("unit")?;
                (unit, self.k.one)
            }
            // A bare projection can return an implicit telescope. Let the
            // expected type drive the same insertion as for a named head.
            // The head itself is inferred below with no expectation, so
            // written arguments and partial projections remain intact.
            Proj(..) if want.is_some() => self.spine(t, want)?,
            App(_, _) | Var(_) | Const => self.spine(t, want)?,
            Lam(..) | Pi(..) => {
                let scope = self.scope.len();
                let outer = self.dictionaries.current;
                let result = self.telescope(t, expected, want);
                self.dictionaries.current = outer;
                self.locals.truncate(d);
                self.scope.truncate(scope);
                return result;
            }
            Pair(a, b) => {
                let (l, r) = match want.map(|x| self.k.node(x)) {
                    Some(With(x, y)) => (Some(x), Some(y)),
                    _ => (None, None),
                };
                let (x, s) = self.term(a, l)?;
                let (y, u) = self.term(b, r)?;
                (self.k.push(Pair(x, y)), self.k.push(With(s, u)))
            }
            With(a, b) => {
                let (x, _) = self.term(a, Some(TYPE))?;
                let (y, _) = self.term(b, Some(TYPE))?;
                (self.k.push(With(x, y)), TYPE)
            }
            Not(a) => {
                let (x, _) = self.term(a, Some(TYPE))?;
                (self.k.push(Not(x)), TYPE)
            }
            Cut(a, b) => {
                let expected = (a == self.k.one).then_some(self.k.one);
                let (x, s) = self.term(a, expected)?;
                let neg = self.k.push(Not(s));
                let (y, _) = self.term(b, Some(neg))?;
                (self.k.push(Cut(x, y)), self.k.void)
            }
            Unpack(s, h) => {
                let result = want.ok_or("unpack requires an expected type".to_string())?;
                let (v, ty) = self.term(s, None)?;
                let ty = self.normal(ty, d)?;
                let handler = self.k.unpack_handler(ty, result)?;
                let (f, _) = self.term(h, Some(handler))?;
                (self.k.push(Unpack(v, f)), result)
            }
            Counter(a, b) => {
                let Some(Not(p)) = want.map(|x| self.k.node(x)) else {
                    return Err("counter requires a negated dependent product".to_string());
                };
                let prod = self.normal(p, d)?;
                let Pi(q, dom, cod, _) = self.k.node(prod) else {
                    return Err("expected a dependent product".to_string());
                };
                let (x, _) = self.term(a, Some(dom))?;
                let inst = self.k.subst(cod, x)?;
                let neg = self.k.push(Not(inst));
                let (y, _) = self.term(b, Some(neg))?;
                let id = self.k.push(Counter(x, y));
                if self.focus.is_some() {
                    self.weights.insert(id, q);
                }
                (id, want.unwrap())
            }
            Inj(left, x) => {
                let a = want.ok_or("sum term requires an expected type".to_string())?;
                let (l, r) = self.k.sum_parts(a)?;
                let (v, _) = self.term(x, Some(if left { l } else { r }))?;
                (self.k.push(Inj(left, v)), a)
            }
            Cases(x, left, right) => {
                let a = want.ok_or("sum term requires an expected type".to_string())?;
                let (v, t) = self.term(x, None)?;
                let w = self.normal(t, d)?;
                let (l, r) = self.k.sum_parts(w)?;
                let lt = self.k.arrow(l, a)?;
                let rt = self.k.arrow(r, a)?;
                let (f, _) = self.term(left, Some(lt))?;
                let (g, _) = self.term(right, Some(rt))?;
                (self.k.push(Cases(v, f, g)), a)
            }
            Proj(l, x) => {
                let (v, a) = self.term(x, None)?;
                let w = self.normal(a, d)?;
                let With(left, right) = self.k.node(w) else {
                    return Err("projection expects an additive pair".to_string());
                };
                (self.k.push(Proj(l, v)), if l { left } else { right })
            }
            Decide => (
                t,
                want.ok_or("evidence requires an expected type".to_string())?,
            ),
            Type => (t, KIND),
            Num(_) => (t, NAT),
            Integer(_) => (t, INT),
            _ => return Err("invalid LF term".to_string()),
        };
        self.finish(v, ty, expected, want)
    }

    fn finish(
        &mut self,
        v: Id,
        ty: Id,
        expected: Option<Id>,
        want: Option<Id>,
    ) -> Result<(Id, Id), String> {
        if let (Some(expected), Some(a)) = (expected, want) {
            let d = self.locals.len();
            // A consumer can demand an intermediate named offer or an
            // arrow. A hole never chooses a projection on its own.
            let (v, ty) = match self.k.node(a) {
                Pi(..) => self.project(v, ty, None)?,
                With(..) => match self.k.application_path(expected)? {
                    Some((id, _)) => self.project(v, ty, Some(id))?,
                    None => (v, ty),
                },
                _ => (v, ty),
            };
            if a == INT && self.normal(ty, d)? == NAT {
                return Ok((self.k.push(App(self.k.of_nat, v)), INT));
            }
            // Preserve the spelling of a name (or a prior solution)
            // when the result type itself is the unsolved parameter.
            let target = if self.holes.get(&ty).is_some_and(|h| h.solution.is_none())
                && matches!(self.k.node(expected), Const | Symbol(_))
            {
                expected
            } else {
                a
            };
            self.constrain(ty, target, d)?;
            return Ok((v, ty));
        }
        Ok((v, ty))
    }

    // Visit each domain under the preceding binders. Compute the
    // expected type on entry and apply the usual constraints on exit,
    // with the same budget and scope as an individual term.
    fn telescope(
        &mut self,
        mut t: Id,
        mut expected: Option<Id>,
        mut want: Option<Id>,
    ) -> Result<(Id, Id), String> {
        let first = self.dictionaries.pending();
        let mut frames = Vec::new();
        while let Some((mut layer, body)) = Layer::open(self.k, t) {
            if !frames.is_empty() {
                if self.focus == Some(t) {
                    break;
                }
                self.k.tick()?;
                want = match expected {
                    Some(a) => Some(self.normal(a, self.locals.len())?),
                    None => None,
                };
            }
            let next = match &mut layer {
                Layer::Product(q, a, vis) => {
                    *a = self.term(*a, self.parameter_sort(*a))?.0;
                    self.enter(*q, *a, *vis)?;
                    self.parameter_sort(body)
                }
                Layer::Lambda(name) => {
                    let Some(Pi(q, dom, cod, vis)) = want.map(|x| self.k.node(x)) else {
                        return Err("lambda requires an expected pi type".into());
                    };
                    self.enter(q, dom, vis)?;
                    if self.focus.is_some() {
                        self.scope.push((*name, q));
                    }
                    Some(cod)
                }
            };
            frames.push((layer, expected, want, self.goal.is_none()));
            t = body;
            expected = next;
        }
        let (mut v, mut ty) = self.term(t, expected)?;
        // A later argument may substitute this lambda in a dependent
        // type. Resolve determined evidence before it leaves this scope.
        self.resolve_dictionaries(first, false)?;
        while let Some((layer, expected, want, before)) = frames.pop() {
            self.locals.pop();
            v = layer.close(self.k, v);
            if let Layer::Lambda(_) = layer {
                ty = want.unwrap();
                if self.focus.is_some() {
                    self.scope.pop();
                    if before && self.goal.is_some() {
                        self.enclosing.push((self.locals.len(), v));
                    }
                }
            }
            (v, ty) = self.finish(v, ty, expected, want)?;
        }
        Ok((v, ty))
    }

    fn parameter_meta(&self, mut t: Id) -> Option<Id> {
        if self.parameters.is_empty() {
            return None;
        }
        while let App(f, _) = self.k.node(t) {
            t = f;
        }
        self.parameters.get(&self.parameter_head(t)).copied()
    }
    // An undeclared head in a signature can stand for a type family.
    fn parameter_sort(&self, t: Id) -> Option<Id> {
        self.parameter_meta(t).map(|_| TYPE)
    }
    // Infer the telescope of a rigid parameter from its use. Each new
    // argument may depend on earlier rigid locals, and a result may refer
    // only to the variables supplied to this application. Rebase performs
    // the scope check, including under still deeper binders.
    fn parameter_spine(
        &mut self,
        head: Id,
        meta: Id,
        mut args: Vec<(Id, bool)>,
        want: Id,
    ) -> Result<(Id, Id), String> {
        let d = self.locals.len();
        let mut params = Vec::new();
        let mut doms = Vec::new();
        let mut f = head;
        while let Some((x, braced)) = args.pop() {
            if braced {
                return Err("declare the type of an implicit function argument".to_string());
            }
            let (v, ty) = self.term(x, None)?;
            let a = self.copy_at(
                ty,
                0,
                &Rebase {
                    from: d,
                    to: 0,
                    params: &params,
                    avoid: Some(meta),
                    prune: false,
                    finish: false,
                },
            )?;
            let q = if a == TYPE { Qty::Zero } else { Qty::Many };
            let var = match self.k.node(v) {
                Var(i) if !params.contains(&i) => i,
                _ => usize::MAX,
            };
            params.insert(0, var);
            doms.push((q, a));
            f = self.k.push(App(f, v));
        }
        let mut result = self.copy_at(
            want,
            0,
            &Rebase {
                from: d,
                to: 0,
                params: &params,
                avoid: Some(meta),
                prune: false,
                finish: false,
            },
        )?;
        while let Some((q, a)) = doms.pop() {
            let name = self.k.remember_name(format!("arg{}", doms.len()));
            result = self.k.push(Pi(q, a, result, Binder::Named(name)));
        }
        self.bind(meta, result, 0)?;
        Ok((f, want))
    }
    // Follow the unique declared path. Never guess a direction by
    // testing conversion or by solving holes against competing branches.
    fn project(&mut self, v: Id, ty: Id, target: Option<Id>) -> Result<(Id, Id), String> {
        let Some((head, path)) = self.k.application_path(ty)? else {
            return Ok((v, ty));
        };
        if target == Some(head) {
            return Ok((v, ty));
        }
        let path = path.to_vec();
        let (mut value, mut current) = (v, ty);
        for left in path {
            let shape = self.normal(current, self.locals.len())?;
            let With(a, b) = self.k.node(shape) else {
                return Err("invalid %apply projection".into());
            };
            value = self.k.push(Proj(left, value));
            current = if left { a } else { b };
            if target.is_some() && self.k.application_path(current)?.map(|(id, _)| id) == target {
                return Ok((value, current));
            }
        }
        Ok(if target.is_none() {
            (value, current)
        } else {
            (v, ty)
        })
    }
    // A saturated arithmetic head selects its domain from its inputs.
    // Bare/partial heads keep their declared type. The final LF graph
    // contains a specific operator and every widening is explicit.
    fn numeric(&mut self, head: Id, signed: Id, x: Id, y: Id) -> Result<(Id, Id), String> {
        let d = self.locals.len();
        let mut args = [x, y];
        let mut types = [None, None];
        for (i, a) in args.iter_mut().enumerate() {
            if matches!(self.k.node(*a), Cases(..) | Unpack(..))
                || self.focus == Some(*a)
                || self.slots.iter().any(|&(id, v)| id == *a && v.is_none())
            {
                continue;
            }
            // Infer a generalized head's telescope on its first occurrence,
            // even when the next operand needs that telescope. Its numeric
            // result hole must live at the parameter's own binding depth.
            let expected = self.parameter_meta(*a).and_then(|m| {
                let h = self.holes[&m];
                h.solution
                    .is_none()
                    .then(|| self.fresh_at(head, i + 1, h.depth))
            });
            let (t, ty) = self.term(*a, expected)?;
            *a = t;
            types[i] = Some(ty);
        }
        // Either operand may have solved a hole shared with the other.
        // A known integer selects int. Otherwise use the natural domain.
        for ty in types.iter_mut().flatten() {
            *ty = self.normal(*ty, d)?;
        }
        let integer = types.contains(&Some(INT));
        let mut f = if integer { signed } else { head };
        let mut ty = self.k.constant_type(f);
        for (a, actual) in args.into_iter().zip(types) {
            let Pi(q, dom, cod, _) = self.k.node(ty) else {
                unreachable!()
            };
            let arg = match actual {
                None => self.term(a, Some(dom))?.0,
                Some(NAT) if integer => self.k.push(App(self.k.of_nat, a)),
                Some(t) => {
                    self.constrain(t, dom, d)?;
                    a
                }
            };
            f = self.k.push(App(f, arg));
            if self.focus.is_some() {
                self.weights.insert(f, q);
            }
            ty = cod;
        }
        Ok((f, ty))
    }
    fn spine(&mut self, mut head: Id, want: Option<Id>) -> Result<(Id, Id), String> {
        let mut args = Vec::new();
        loop {
            while let App(f, x) = self.k.node(head) {
                args.push((x, self.written.contains(&head)));
                head = f;
            }
            // A group in function position does not end the application.
            // Keep outer braces and operands before inserting implicits
            // or selecting a numeric operator.
            let Some(group) = self.expansion.as_ref().and_then(|e| e.group(head)) else {
                break;
            };
            self.elaborate_defs(group)?;
            head = group.body;
        }
        if self.k.signed {
            if let (Some(op), [(y, false), (x, false)]) = (self.k.promoted(head), args.as_slice()) {
                return self.numeric(head, op, *x, *y);
            }
        }
        if !args.is_empty() && !self.parameters.is_empty() {
            head = self.parameter_head(head);
        }
        if let Some(&meta) = self.parameters.get(&head) {
            if self.holes[&meta].solution.is_none() {
                let ty = want.ok_or_else(|| {
                    format!("cannot infer result type of {}", self.k.render(head, 1))
                })?;
                return self.parameter_spine(head, meta, args, ty);
            }
        }
        let d = self.locals.len();
        let mut f = head;
        let local = self.expansion.as_ref().is_some_and(|e| e.contains(head));
        let mut ty = match self.k.node(head) {
            Var(i) => self.k.weaken(self.locals[d - 1 - i], i + 1)?,
            Symbol(_) if local => {
                let (value, ty) = self.local_value(head, d)?;
                f = value;
                ty
            }
            Const => self.k.constant_type(head),
            _ => {
                let (g, a) = self.term(head, None)?;
                f = g;
                a
            }
        };
        let mut pos = 0;
        loop {
            let mut t = self.normal(ty, d)?;
            if !args.is_empty() && matches!(self.k.node(t), With(..)) {
                (f, ty) = self.project(f, ty, None)?;
                t = self.normal(ty, d)?;
            }
            let Pi(q, dom, cod, vis) = self.k.node(t) else {
                if !args.is_empty() {
                    return Err("application expects a function".to_string());
                }
                break;
            };
            let implicit = vis == Binder::Implicit;
            if args.is_empty()
                && (!implicit
                    || matches!(
                        want.map(|a| self.k.node(a)),
                        Some(Pi(_, _, _, Binder::Implicit))
                    ))
            {
                break;
            }
            pos += 1;
            let x = match args.last().copied() {
                Some((_, true)) if !implicit => {
                    return Err("braced argument supplied to an explicit parameter".to_string())
                }
                Some((a, written)) if !implicit || written => {
                    self.reject_dictionary(q, dom)?;
                    args.pop();
                    self.term(a, Some(dom))?.0
                }
                _ => {
                    let hole = self.fresh(head, pos);
                    self.request_dictionary(hole, q, dom)?;
                    hole
                }
            };
            if let (true, Lam(_, body)) = (local, self.k.node(f)) {
                // Type-family lambdas cannot be ascribed at object type.
                // Validate the argument even if the body ignores it.
                self.family_argument(x, dom);
                f = if matches!(self.k.node(x), Lam(..)) {
                    // Preserve the origin of this argument so copying
                    // contracts only applications it puts in head position.
                    let marker = self.k.symbol("family argument".into());
                    let open = self.k.subst(body, marker)?;
                    instantiate_at(self.k, open, &[(marker, x)], d)?
                } else {
                    self.k.subst(body, x)?
                };
            } else {
                f = self.k.push(App(f, x));
            }
            if self.focus.is_some() {
                self.weights.insert(f, q);
            }
            ty = self.k.subst(cod, x)?;
        }
        Ok((f, ty))
    }
}

#[derive(Clone, Copy)]
pub enum Argument {
    Search,
    Fixed(Id),
    Choose(Id),
}

#[derive(Clone, Copy)]
pub struct Premise {
    pub grade: Qty,
    pub domain: Id,
    pub argument: Argument,
}

// Work backwards from the conclusion of a potential proof constructor.
// All inserted arguments have to be determined by the goal before any
// subgoals are exposed. Leftover equations skip this candidate.
pub fn premises(
    k: &mut Kernel,
    head: Id,
    ty: Id,
    goal: Id,
    locals: &[Id],
) -> Result<Vec<Premise>, String> {
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, locals, None);
    let d = locals.len();
    let mut t = ty;
    let mut pos = 0;
    let mut needs = Vec::new();
    loop {
        t = e.k.whnf(t)?;
        let Pi(q, a, b, vis) = e.k.node(t) else { break };
        pos += 1;
        let arg = match vis {
            Binder::Implicit => e.fresh(head, pos),
            Binder::Arrow => {
                needs.push(Premise {
                    grade: q,
                    domain: a,
                    argument: Argument::Search,
                });
                TYPE
            }
            Binder::Named(_) => {
                let m = e.fresh(head, pos);
                needs.push(Premise {
                    grade: q,
                    domain: a,
                    argument: Argument::Choose(m),
                });
                m
            }
        };
        t = e.k.subst(b, arg)?;
    }
    if needs.is_empty() {
        return Err("no premises".to_string());
    }
    e.constrain(t, goal, d)?;
    let result = e.copy(t, d, d, None, true)?;
    if !e.k.equal_at(result, goal, d)? {
        return Err("different conclusion".to_string());
    }
    for step in &mut needs {
        step.domain = e.copy(step.domain, d, d, None, true)?;
        if let Argument::Choose(m) = step.argument {
            if e.holes[&m].solution.is_some() {
                step.argument = Argument::Fixed(e.copy(m, d, d, None, true)?);
            } else {
                // Rigid placeholder in subsequent domains. It is local to
                // this plan and must be instantiated before checking them.
                e.holes.remove(&m);
            }
        }
    }
    // An explicit but nondependent pi supports ordinary proof search.
    for i in 0..needs.len() {
        if let Argument::Choose(m) = needs[i].argument {
            let mut used = false;
            for later in &needs[i + 1..] {
                if mentions(e.k, later.domain, m)? {
                    used = true;
                    break;
                }
            }
            if !used {
                needs[i].argument = Argument::Search;
            }
        }
    }
    Ok(needs)
}

fn mentions(k: &mut Kernel, t: Id, m: Id) -> Result<bool, String> {
    any_symbol(k, t, &mut |x| x == m)
}

pub(crate) fn any_symbol(
    k: &mut Kernel,
    t: Id,
    test: &mut impl FnMut(Id) -> bool,
) -> Result<bool, String> {
    k.tick()?;
    Ok(match k.node(t) {
        Symbol(_) => test(t),
        App(x, y)
        | Pi(_, x, y, _)
        | With(x, y)
        | Pair(x, y)
        | Counter(x, y)
        | Cut(x, y)
        | Unpack(x, y) => any_symbol(k, x, test)? || any_symbol(k, y, test)?,
        Lam(_, x) | Proj(_, x) | Inj(_, x) | Not(x) => any_symbol(k, x, test)?,
        Cases(x, y, z) => {
            any_symbol(k, x, test)? || any_symbol(k, y, test)? || any_symbol(k, z, test)?
        }
        _ => false,
    })
}

// Substitute only checked, closed prior arguments. Unresolved symbols
// remain in the type and prevent it from being used as a closed domain.
pub(crate) fn instantiate_domain(
    k: &mut Kernel,
    domain: Id,
    values: &[(Id, Id)],
) -> Result<Id, String> {
    instantiate_at(k, domain, values, 0)
}

fn instantiate_at(
    k: &mut Kernel,
    domain: Id,
    values: &[(Id, Id)],
    depth: usize,
) -> Result<Id, String> {
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, &[], None);
    for &(marker, value) in values {
        e.marker(
            marker,
            Hole {
                depth,
                solution: Some(value),
            },
        );
    }
    e.copy(domain, depth, depth, None, true)
}

// Use the same capture-avoiding substitution as implicit elaboration.
// The witness is elaborated at its original depth before it can move
// beneath fresh binders in the remaining premise types.
pub fn instantiate(
    k: &mut Kernel,
    locals: &[Id],
    marker: Id,
    witness: Id,
    tail: &[Premise],
) -> Result<Vec<Premise>, String> {
    let written = HashSet::new();
    let d = locals.len();
    let mut e = Elab::new(k, &written, locals, None);
    e.marker(
        marker,
        Hole {
            depth: d,
            solution: Some(witness),
        },
    );
    let mut needs = tail.to_vec();
    for step in &mut needs {
        step.domain = e.copy(step.domain, d, d, None, true)?;
    }
    Ok(needs)
}

// Resolve free uppercase names as rigid parameters, each with its own
// unknown type. Generalize in dependency order, breaking ties by first
// occurrence. Markers and type metavariables disappear before checking.
pub fn generalize(
    k: &mut Kernel,
    written: &HashSet<Id>,
    raw: Id,
    free: &[(Id, usize)],
    mut ordered: usize,
    names: &Scope,
    bindings: &Locals,
) -> Result<(Id, Vec<(usize, Id)>), String> {
    let mut e = Elab::new(k, written, &[], None);
    e.names = Some(names);
    e.use_bindings(bindings);
    for &(m, _) in free {
        let ty = e.fresh(m, 1);
        e.parameters.insert(m, ty);
    }
    let expected = e.parameter_sort(raw);
    let (t, _) = e.term(raw, expected)?;
    e.resolve_dictionaries(0, true)?;
    let mut pending = Vec::new();
    for &(m, token) in free {
        let ty = e.parameters[&m];
        if e.holes[&ty].solution.is_none() {
            return Err(format!("cannot infer type of {}", e.k.render(m, 1)));
        }
        pending.push((m, token, e.copy(ty, 0, 0, None, true)?));
    }
    let t = e.copy(t, 0, 0, None, true)?;
    // Saved definitions may still refer to solved implicit arguments.
    if e.expansion.is_none() {
        e.holes.clear();
    }
    let mut params = Vec::new();
    while !pending.is_empty() {
        let mut pick = None;
        'candidate: for (i, &(_, _, domain)) in pending.iter().enumerate() {
            // Unlisted dependencies may be inferred before a listed
            // parameter. Never silently permute the explicitly named ones.
            if i > 0 && i < ordered {
                continue;
            }
            for &(m, _, _) in &pending {
                if mentions(e.k, domain, m)? {
                    continue 'candidate;
                }
            }
            pick = Some(i);
            break;
        }
        let i = pick.ok_or_else(|| {
            if ordered > 1 {
                "inferred pi order conflicts with parameter dependencies".to_string()
            } else {
                "cyclic implicit parameter types".to_string()
            }
        })?;
        if i == 0 && ordered > 0 {
            ordered -= 1;
        }
        let (m, token, domain) = pending.remove(i);
        let d = params.len();
        params.push((token, e.copy(domain, 0, d, None, true)?));
        let var = e.k.push(Var(0));
        if let Some(expansion) = &mut e.expansion {
            expansion.solved.clear();
        }
        e.marker(
            m,
            Hole {
                depth: d + 1,
                solution: Some(var),
            },
        );
    }
    e.validate_locals(&params)?;
    let mut body = e.copy(t, 0, params.len(), None, true)?;
    for &(_, ty) in params.iter().rev() {
        body = e.k.push(Pi(Qty::Zero, ty, body, Binder::Implicit));
    }
    e.k.has_implicits = true;
    Ok((body, params))
}

// Recover block parameters from the complete graded telescope. Matching
// under binders reuses the elaborator's scope and occurs checks. Equality
// and parameter typing are separate checks after all holes are filled.
pub fn match_block(
    k: &mut Kernel,
    schema: Id,
    count: usize,
    expected: Id,
    locals: &[Id],
) -> Result<(), String> {
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, locals, None);
    let d = locals.len();
    let mut pattern = schema;
    let mut params = Vec::new();
    for i in 0..count {
        let Pi(_, dom, body, _) = e.k.node(pattern) else {
            return Err("invalid block parameter".into());
        };
        let h = e.fresh(TYPE, i);
        params.push((h, dom));
        pattern = e.k.subst(body, h)?;
    }
    e.constrain(pattern, expected, d)?;
    for (hole, dom) in params {
        let t = e.copy(hole, d, d, None, true)?;
        let a = e.copy(dom, d, d, None, true)?;
        e.k.check_parameter(t, a, locals)?;
    }
    let filled = e.copy(pattern, d, d, None, true)?;
    if e.k.equal_at(filled, expected, d)? {
        Ok(())
    } else {
        Err("context mismatch".into())
    }
}

#[test]
fn supplied_markers_match_by_address() -> Result<(), String> {
    // Only the designated occurrence is a substitution marker, even
    // when its syntax is not a fresh inference symbol.
    let mut k = Kernel::new(100);
    let marker = k.push(Var(0));
    let other = k.push(Var(0));
    let domain = k.push(With(marker, other));
    let result = instantiate_at(&mut k, domain, &[(marker, NAT)], 1)?;
    assert!(matches!(k.node(result), With(NAT, x) if x == other));
    Ok(())
}

#[test]
fn generalization_crosses_the_whole_telescope() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let name = k.remember_name("field".into());
    let parameter = k.symbol("A".into());
    let mut body = parameter;
    let binders = [
        (Qty::Zero, Binder::Implicit),
        (Qty::One, Binder::Arrow),
        (Qty::Many, Binder::Named(name)),
    ];
    let depth = 4096;
    for i in (0..depth).rev() {
        let (q, vis) = binders[i % binders.len()];
        body = k.push(Pi(q, NAT, body, vis));
    }
    let (ty, _) = generalize(
        &mut k,
        &HashSet::new(),
        body,
        &[(parameter, 0)],
        0,
        &Scope::default(),
        &Locals::default(),
    )?;
    let Pi(Qty::Zero, TYPE, mut t, Binder::Implicit) = k.node(ty) else {
        panic!("missing inferred type parameter");
    };
    for i in 0..depth {
        let Pi(q, NAT, tail, vis) = k.node(t) else {
            panic!("missing telescope field {i}");
        };
        assert!((q, vis) == binders[i % binders.len()]);
        t = tail;
    }
    assert!(matches!(k.node(t), Var(i) if i == depth));
    Ok(())
}

#[test]
fn rejected_telescope_restores_scope_and_charges_every_field() {
    // Each product, its type domain and the final malformed codomain
    // cost one visit each. Failure restores the enclosing local.
    let width = 2048;
    let mut k = Kernel::new(2 * width + 1);
    let mut raw = k.push(Decide);
    for _ in 0..width {
        raw = k.push(Pi(Qty::Zero, TYPE, raw, Binder::Implicit));
    }
    let written = HashSet::new();
    let mut e = Elab::new(&mut k, &written, &[NAT], None);
    assert!(e.term(raw, None).unwrap_err().contains("expected type"));
    assert_eq!(e.locals, [NAT]);
    assert!(e.k.tick().is_err());
}

#[test]
fn rejected_matches_restore_outer_bindings() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    matching(&mut k, |m| {
        let a = m.fresh(TYPE, 1, 0);
        let b = m.fresh(TYPE, 2, 0);
        let rejected = m.attempt(|m| {
            assert!(m.constrain(a, NAT, 0)?);
            let failed = m.attempt::<()>(|m| {
                assert!(m.constrain(b, INT, 0)?);
                Err("reject".into())
            });
            assert!(failed.is_err());
            assert_eq!(m.finish(a)?, NAT);
            assert!(m.finish(b).is_err());
            Ok(None::<()>)
        })?;
        assert!(rejected.is_none());
        assert!(m.finish(a).is_err());
        assert!(m.finish(b).is_err());
        m.attempt(|m| {
            assert!(m.constrain(a, INT, 0)?);
            Ok(Some(()))
        })?;
        assert_eq!(m.finish(a)?, INT);
        Ok(())
    })
}

#[test]
fn explicit_alternatives_cannot_cross_attempt_boundaries() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    matching(&mut k, |m| {
        assert!(m.save().is_err() && m.reject().is_err());
        let outer = m.fresh(TYPE, 1, 0);
        m.attempt(|m| {
            assert!(m.reject().is_err());
            m.save()?;
            m.attempt(|m| {
                assert!(m.reject().is_err());
                m.save()?;
                assert!(m.constrain(outer, NAT, 0)?);
                Ok(Some(()))
            })?;
            assert_eq!(m.finish(outer)?, NAT);
            m.reject()?;
            assert!(m.finish(outer).is_err());
            m.save()?;
            assert!(m.constrain(outer, INT, 0)?);
            Ok(None::<()>)
        })?;
        assert!(m.finish(outer).is_err());
        assert!(m.reject().is_err());
        Ok(())
    })
}

#[test]
fn waiting_for_a_flexible_head_survives_rollback() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    matching(&mut k, |m| {
        let f = m.fresh(TYPE, 1, 0);
        let x = m.fresh(TYPE, 2, 0);
        let unrelated = m.fresh(TYPE, 3, 0);
        let application = m.kernel().push(App(f, x));
        let v = m.kernel().push(Var(0));
        let id = m.kernel().lambda("x".into(), v);
        assert!(m.constrain(application, NAT, 0)?);
        assert!(m.constrain(unrelated, INT, 0)?);
        assert_eq!(m.0.pending[0].head, Some(f));
        // Once f is identity, the deferred equation determines x.
        for commit in [false, true] {
            m.attempt(|m| {
                assert_eq!(m.0.pending[0].head, Some(f));
                assert!(m.finish(x).is_err());
                assert!(m.constrain(f, id, 0)?);
                assert!(m.0.pending.is_empty());
                assert_eq!(m.finish(x)?, NAT);
                Ok(commit.then_some(()))
            })?;
        }
        Ok(())
    })
}

#[test]
fn younger_local_can_make_an_application_a_pattern() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    matching(&mut k, |m| {
        let f = m.fresh(TYPE, 1, 0);
        let x = m.fresh(TYPE, 2, 1);
        let application = m.kernel().push(App(f, x));
        assert!(m.constrain(application, NAT, 1)?);
        assert_eq!(m.0.pending[0].head, None);
        let v = m.kernel().push(Var(0));
        assert!(m.constrain(x, v, 1)?);
        assert!(m.0.pending.is_empty());
        let solution = m.finish(f)?;
        assert!(matches!(m.kernel().node(solution), Lam(_, NAT)));
        Ok(())
    })
}

#[test]
fn matching_a_shared_hole_still_checks_its_scope() -> Result<(), String> {
    let mut k = Kernel::new(100);
    matching(&mut k, |m| {
        let local = m.fresh(TYPE, 1, 1);
        assert!(m.constrain(local, local, 1)?);
        assert_eq!(m.constrain(local, local, 0).unwrap_err(), YOUNGER_HOLE);
        Ok(())
    })
}

#[test]
fn rejected_matches_still_cost_fuel() {
    let mut k = Kernel::new(1);
    matching(&mut k, |m| {
        let rejected = m.attempt::<()>(|m| {
            m.kernel().tick()?;
            Ok(None)
        });
        assert_eq!(rejected, Ok(None));
        assert!(m.kernel().tick().is_err());
    });
}

#[test]
fn expected_result_instantiates_a_projected_implicit_telescope() -> Result<(), String> {
    use crate::lf_parse::Parser;

    let mut k = Kernel::new(200_000);
    Parser::new(
        r#"
        result : nat -> type
        dual : ({0 n : nat}. result n) & ({0 a : type}. a -o a)
        partial = snd dual
        %check fst dual : result 7
        %check snd dual : nat -o nat
        %check snd dual : {0 a : type}. a -o a
        %check (snd dual) 2 : nat
        %check (snd dual) {nat} 3 : nat
        %check partial {nat} 4 : nat

        color : type
        red : color
        %class action a where
          start : a
        offer : ({w d : action color}. result 9) & color
        %check fst offer : {w d : action color}. result 9
        "#,
    )?
    .run(&mut k, false)?;
    assert!(Parser::new("%check fst offer : result 9")?
        .run(&mut k, false)
        .is_err());
    Parser::new("%instance action color where\n  start = red\n%check fst offer : result 9")?
        .run(&mut k, false)
}
