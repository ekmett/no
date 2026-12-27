//! Bounded LF resolution for indexed judgments with higher-order rules.
//! Premises share the same elaborator. Only the finished object is trusted,
//! after fresh elaboration and a kernel check of its type and usage.
use crate::decoder::Decoder;
use crate::elab::{elaborate, matching, Matcher};
use crate::frontend::{Program, Query, Term};
use crate::lf::{Binder, Id, Kernel, Node::*, INT, NAT, TYPE};
use crate::lf_parse::Candidates;
use crate::number::Pool;
use crate::synth::Suggestion;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

// Resolution inside a backward premise inherits its caller's height.
// Direct LF resolution uses only the independent reconstruction bound.
// A final short application can take at most two atomic arguments.
#[derive(Clone, Copy)]
enum Height {
    Family,
    Remaining(usize),
    Atom,
}

impl Height {
    fn arguments(self, count: usize) -> Option<Self> {
        match self {
            Self::Family => Some(self),
            Self::Remaining(0) if count <= 2 => Some(Self::Atom),
            Self::Remaining(0) => None,
            Self::Remaining(n) => Some(Self::Remaining(n - 1)),
            Self::Atom => (count == 0).then_some(Self::Atom),
        }
    }
}

#[derive(Clone)]
enum Work {
    Goal(Id, Rc<Vec<Id>>, usize, Height, Option<Id>),
    Braced(Id, Rc<Vec<Id>>, usize, Height, Option<Id>),
    Select(Goal),
    Apply(Id, usize, Option<Rc<Vec<Brace>>>),
    Inferred(Id),
    TypeArgument(Id, Rc<Vec<Id>>, usize),
    Swap(usize, usize),
    Bind(String),
}

type Accept<'a, T> = dyn FnMut(&mut Kernel, Id, Suggestion) -> Result<Option<T>, String> + 'a;

// Expose each checked product, including any hidden under a type alias.
// Classification and instantiation consume exactly the same telescope.
struct Telescope {
    ty: Id,
    reduced: bool,
    function: bool,
    named: bool,
}

impl Telescope {
    fn new(ty: Id) -> Self {
        Self {
            ty,
            reduced: false,
            function: false,
            named: false,
        }
    }

    fn next(&mut self, k: &mut Kernel) -> Result<Option<(crate::usage::Qty, Id, Binder)>, String> {
        let head = k.whnf(self.ty)?;
        self.reduced |= head != self.ty;
        if let Pi(grade, dom, body, vis) = k.node(head) {
            self.ty = body;
            self.function = true;
            self.named |= matches!(vis, Binder::Named(_));
            Ok(Some((grade, dom, vis)))
        } else {
            self.ty = head;
            Ok(None)
        }
    }

    fn result(mut self, k: &mut Kernel) -> Result<Self, String> {
        while self.next(k)?.is_some() {}
        Ok(self)
    }
}

enum Role {
    Direct,
    Higher,
    Reduced,
    Unknown,
}
// A higher-order or reduced producer qualifies only its own rigid
// result family. Keep the family-independent cases unchanged.
fn classify(k: &mut Kernel, object: Id) -> Result<(Option<Id>, Role), String> {
    let mut ty = Telescope::new(k.constant_type(object));
    let mut found = false;
    while let Some((_, dom, vis)) = ty.next(k)? {
        let mut domain = Telescope::new(dom);
        if domain.next(k)?.is_some() {
            while domain.next(k)?.is_some() {}
            // A named product can require a proof even when the entire
            // remainder is closed. A predicate returning type cannot.
            found |= vis == Binder::Arrow
                || (domain.ty != TYPE
                    && (matches!(vis, Binder::Named(_)) || !k.fixed_under(ty.ty, 0)));
        }
    }
    Ok(match k.rigid_head(ty.ty) {
        Some(key) if found => (Some(key), Role::Higher),
        Some(key) if ty.reduced => (Some(key), Role::Reduced),
        None if !matches!(k.node(ty.ty), With(..)) && !k.fixed_under(ty.ty, 0) => {
            (None, Role::Unknown)
        }
        _ => (None, Role::Direct),
    })
}

fn role(k: &mut Kernel, object: Id, family: Id) -> Result<Role, String> {
    match classify(k, object)? {
        (Some(key), _) if key != family => Ok(Role::Direct),
        (_, role) => Ok(role),
    }
}

// A single Synthesis::follow only appends checked objects. Remember
// which result families need LF resolution and stop at the first hit.
// No entry survives a rewind or crosses to a different signature.
#[derive(Default)]
pub(crate) struct Catalog {
    seen: usize,
    families: HashSet<Id>,
}

impl Catalog {
    pub(crate) fn eligible(
        &mut self,
        k: &mut Kernel,
        source: Candidates<'_>,
        family: Id,
    ) -> Result<bool, String> {
        k.tick()?;
        if self.families.contains(&family) {
            return Ok(true);
        }
        for &object in &source.objects[self.seen..] {
            let (key, _) = classify(k, object)?;
            self.seen += 1;
            if let Some(key) = key {
                k.tick()?;
                self.families.insert(key);
                if key == family {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

pub(crate) struct ProofChoices {
    pub rules: Vec<usize>,
    pub pending: Vec<usize>,
}

// Inspect only a still-free argument on a selected proof spine. Domain
// reduction and all result-family tests run in the caller's LF trial.
// Only indices into the active program escape.
pub(crate) fn erased_facts(
    k: &mut Kernel,
    program: &Program,
    q: &Query,
    owner: &str,
    field: usize,
) -> Result<Option<ProofChoices>, String> {
    let mut ty = if let Some(selection) = program.projection(owner) {
        selection.ty
    } else if let Ok(owner) = k.lookup(owner) {
        k.constant_type(owner)
    } else {
        return Ok(None);
    };
    for _ in 0..field {
        k.tick()?;
        let Pi(_, _, body, _) = k.node(ty) else {
            return Ok(None);
        };
        ty = body;
    }
    let Pi(crate::usage::Qty::Zero, domain, _, Binder::Named(_) | Binder::Implicit) = k.node(ty)
    else {
        return Ok(None);
    };
    let domain = k.whnf(domain)?;
    let Some(rules) = active_rules(k, program, q, domain)? else {
        return Ok(None);
    };
    // Visit the graph once. Unknown families are not empty. Only the
    // declaration that needs an unavailable family must suspend. A
    // recursive reference is a back-edge, not an unavailable premise.
    let mut known = HashMap::from([(domain, true)]);
    let mut queue = vec![(domain, rules.clone())];
    let mut pending = std::collections::BTreeSet::new();
    while let Some((family, active)) = queue.pop() {
        for rule in active {
            k.tick()?;
            let mut premises = Vec::new();
            if !collect_premises(k, program, q, family, rule, Some(&mut premises))? {
                pending.insert(rule);
                continue;
            }
            for child in premises {
                k.tick()?;
                let available = match known.entry(child) {
                    std::collections::hash_map::Entry::Occupied(e) => *e.get(),
                    std::collections::hash_map::Entry::Vacant(e) => {
                        let found = active_rules(k, program, q, child)?;
                        e.insert(found.is_some());
                        if let Some(arms) = found {
                            queue.push((child, arms));
                            true
                        } else {
                            false
                        }
                    }
                };
                if !available {
                    pending.insert(rule);
                    break;
                }
            }
        }
    }
    Ok(rules
        .iter()
        .any(|i| !pending.contains(i))
        .then(|| ProofChoices {
            rules,
            pending: pending.into_iter().collect(),
        }))
}

// A neutral operand requires a complete family of nullary facts,
// including opaque inhabitants. Never expand premises in this mode.
pub(crate) fn nullary_facts(
    k: &mut Kernel,
    program: &Program,
    q: &Query,
    domain: Id,
) -> Result<Option<Vec<usize>>, String> {
    let domain = k.whnf(domain)?;
    let Some(rules) = active_rules(k, program, q, domain)? else {
        return Ok(None);
    };
    for &i in &rules {
        if !collect_premises(k, program, q, domain, i, None)? {
            return Ok(None);
        }
    }
    Ok(Some(rules))
}

fn active_rules(
    k: &mut Kernel,
    program: &Program,
    q: &Query,
    domain: Id,
) -> Result<Option<Vec<usize>>, String> {
    if matches!(domain, crate::lf::NAT | crate::lf::INT)
        || k.rigid_head(domain) != Some(domain)
        || k.constant_type(domain) != TYPE
    {
        return Ok(None);
    }
    let Some(family) = k.spelling(domain).map(str::to_owned) else {
        return Ok(None);
    };
    if !q.in_scope(&family) || program.incomplete_family(&family) {
        return Ok(None);
    }
    // A higher-order arm can coexist with a direct fact only if the
    // exact checked owner has a projected suspension in this family.
    let mut missing = HashSet::new();
    let mut reduced = HashSet::new();
    for key in [Some(domain), None] {
        for &id in program.resolution.get(&key).into_iter().flatten() {
            match role(k, id, domain)? {
                Role::Direct => (),
                Role::Higher => {
                    missing.insert(id);
                }
                Role::Reduced => {
                    reduced.insert(id);
                }
                Role::Unknown => return Ok(None),
            }
        }
    }
    let mut rules = Vec::new();
    for (i, c) in program.clauses.iter().enumerate() {
        k.tick()?;
        if c.name != family {
            continue;
        }
        let Some(label) = c.constructor.as_deref() else {
            return Ok(None);
        };
        let projection = program.projection(label);
        let source = projection.map_or(label, |p| p.source.as_str());
        if !q.in_scope(source) || !c.head.is_empty() {
            return Ok(None);
        }
        // Recovering a whole application can account for its original
        // declaration. A projection of either side cannot do this.
        if projection.is_some_and(|p| p.steps.is_empty()) && !reduced.is_empty() {
            reduced.remove(&k.lookup(source)?);
        }
        if projection.is_none_or(|p| p.steps.is_empty()) && !missing.is_empty() {
            let id = k.lookup(source)?;
            if missing.contains(&id) {
                for &g in &c.body {
                    k.tick()?;
                    if matches!(c.nodes[g], Term::Pending) {
                        missing.remove(&id);
                        break;
                    }
                }
            }
        }
        rules.push(i);
    }
    Ok((missing.is_empty() && reduced.is_empty() && !rules.is_empty()).then_some(rules))
}

fn collect_premises(
    k: &mut Kernel,
    program: &Program,
    q: &Query,
    domain: Id,
    rule: usize,
    mut premises: Option<&mut Vec<Id>>,
) -> Result<bool, String> {
    let c = &program.clauses[rule];
    let label = c.constructor.as_deref().unwrap();
    // A projection can supply evidence. It is never a nullary data
    // constructor for narrowing a neutral operand.
    let projection = program.projection(label);
    if (premises.is_none() && (projection.is_some() || !c.spine.is_empty()))
        || c.spine.len() != c.nodes.len()
        || c.body.len() != c.spine.len()
    {
        return Ok(false);
    }
    let mut ty = match projection {
        Some(p) => p.ty,
        None => k.constant_type(k.lookup(label)?),
    };
    // Every field must be an ordinary independent arrow premise
    // in the same order in both LF and the projected clause.
    for (arg, &g) in c.spine.iter().zip(&c.body) {
        k.tick()?;
        let Some(deps) = premises.as_deref_mut() else {
            return Ok(false);
        };
        let Pi(_, field, rest, Binder::Arrow) = k.node(ty) else {
            return Ok(false);
        };
        let Term::Call(callee, args) = &c.nodes[g] else {
            return Ok(false);
        };
        let field = k.whnf(field)?;
        let (target, n) = program.canonical(callee, args.len());
        if !matches!(arg, crate::frontend::Argument::Premise(j) if *j==g)
            || !args.is_empty()
            || n != 0
            || !q.in_scope(callee)
            || program.incomplete_family(callee)
            || k.lookup(target) != Ok(field)
        {
            return Ok(false);
        }
        deps.push(field);
        ty = rest;
    }
    if !k.equal(ty, domain)? {
        return Ok(false);
    }
    Ok(true)
}

// Checking only the outer constructor of two products would admit
// a rigid mismatch in any later field. Match each field at its own
// level, following any solutions supplied by the earlier equations.
fn compatible_product(m: &mut Matcher<'_>, ty: Id, goal: Id, scope: usize) -> Result<bool, String> {
    let mut pending = vec![(ty, goal, scope)];
    while let Some((ty, goal, scope)) = pending.pop() {
        let a = m.normal(ty, scope)?;
        let b = m.normal(goal, scope)?;
        let k = m.kernel();
        if k.fixed_under(a, scope) && k.fixed_under(b, scope) {
            if !k.equal_at(a, b, scope)? {
                return Ok(false);
            }
            continue;
        }
        let atomic = |t| k.rigid_head(t).is_some() || matches!(k.node(t), Var(_) | With(..) | Type);
        match (k.node(a), k.node(b)) {
            (Pi(q, x, u, _), Pi(r, y, v, _)) => {
                if q != r {
                    return Ok(false);
                }
                pending.push((u, v, scope + 1));
                pending.push((x, y, scope));
            }
            (Pi(..), _) if atomic(b) => return Ok(false),
            (_, Pi(..)) if atomic(a) => return Ok(false),
            _ if !m.constrain(a, b, scope)? => return Ok(false),
            _ => (),
        }
    }
    Ok(true)
}

// Projection guides include every implicit field. Raw search terms
// include only the user prefix through each chosen object. Keep both
// positions so omitted dictionaries never shift later arguments.
#[derive(Clone, Copy)]
struct Brace {
    full: usize,
    written: usize,
    object: bool,
}

#[derive(Default)]
struct Slots {
    infer_all: bool,
    types: Vec<usize>,
    inferred: Vec<usize>,
    braces: Vec<Brace>,
}

fn clause(
    m: &mut Matcher<'_>,
    head: Id,
    ty: Id,
    goal: Id,
    scope: usize,
    mut slots: Option<&mut Slots>,
    prefix: Option<Prefix>,
) -> Result<Option<Vec<Id>>, String> {
    let mut cursor = Telescope::new(ty);
    let mut domains = Vec::new();
    let mut pos = 0;
    let mut implicit = Vec::new();
    while prefix.is_none_or(|p| pos < p.applied) {
        let Some((grade, dom, vis)) = cursor.next(m.kernel())? else {
            break;
        };
        pos += 1;
        if vis != Binder::Implicit {
            implicit.clear();
        }
        let arg = match vis {
            Binder::Implicit => {
                let hole = m.fresh(head, pos, scope);
                if let Some(slots) = slots.as_deref_mut() {
                    if !slots.infer_all && m.kernel().class_goal(dom)?.is_none() {
                        if m.kernel().braced_premise(dom, cursor.ty)? {
                            // A brace consumes the next visible implicit field.
                            // Include its inferred prefix and let elaboration
                            // supply the remaining suffix and all dictionaries.
                            for (full, value, object) in implicit.drain(..) {
                                let written = domains.len();
                                slots.braces.push(Brace {
                                    full,
                                    written,
                                    object,
                                });
                                if object {
                                    slots.inferred.push(written);
                                } else {
                                    slots.types.push(written);
                                }
                                domains.push(value);
                            }
                            slots.braces.push(Brace {
                                full: pos,
                                written: domains.len(),
                                object: true,
                            });
                            domains.push(dom);
                        } else {
                            implicit.push((pos, hole, dom != TYPE));
                        }
                    }
                }
                hole
            }
            // Query reconstruction can delay an explicit erased type
            // until the conclusion or a sibling fixes the same hole.
            Binder::Named(_) if grade == crate::usage::Qty::Zero && dom == TYPE => {
                let slots = slots
                    .as_deref_mut()
                    .ok_or("unsupported explicit LF argument")?;
                let hole = m.fresh(head, pos, scope);
                slots.types.push(domains.len());
                domains.push(hole);
                hole
            }
            Binder::Named(_) if !m.kernel().named_premise(dom, cursor.ty)? => {
                return Err("unsupported explicit LF argument".into())
            }
            Binder::Arrow | Binder::Named(_) => {
                domains.push(dom);
                TYPE // absent from the codomain of an independent premise
            }
        };
        cursor.ty = m.kernel().subst(cursor.ty, arg)?;
    }
    if let Some(prefix) = prefix {
        return Ok(
            (pos == prefix.applied && compatible_product(m, cursor.ty, goal, scope)?)
                .then_some(domains),
        );
    }
    let result = cursor.ty;
    // The matcher defers conversion on closed equations. Without a
    // shared family head we must check this equation before charging
    // an interval for the rule, after instantiation and weakening.
    let k = m.kernel();
    if k.fixed_under(goal, scope)
        && k.fixed_under(result, scope)
        && k.rigid_head(goal).is_none()
        && !k.equal_at(result, goal, scope)?
    {
        return Ok(None);
    }
    if !m.constrain(result, goal, scope)? {
        return Ok(None);
    }
    if domains.is_empty() && pos != 0 && m.solved_clash(result, goal, scope)? {
        return Ok(None);
    }
    Ok(Some(domains))
}

#[derive(Default)]
struct Frontier {
    depth: usize,
    truncated: bool,
    unresolved: bool,
    // Guide this trial with a checked proof, never a second address.
    checked_proof: Option<Id>,
    // Fresh application IDs increase in construction order. A saved
    // alternative restores this length before any IDs can be reused.
    braces: Vec<(Id, bool)>,
    // Only IDs in this frontier's immutable signature. Classifying a
    // complete global telescope sees fresh, unsolved placeholders,
    // before the goal constrains any of them. It is independent of
    // the request and any local assumptions. Never retain trial IDs.
    infer_all: HashSet<Id>,
    query: bool,
    type_cost: usize,
    needs_type: bool,
    callback: bool,
    explicit_callback: bool,
    // Number of saved alternatives already proved empty. After any
    // backtracking, resume ordinary ordered iterative deepening.
    forced: Option<usize>,
}

type Choice = (Goal, Vec<Work>, Vec<Id>, usize);

impl Frontier {
    // At the first cut only, every earlier step must still be forced.
    // Discharge saved rivals by the very same rigid tests as backtracking,
    // without forcing new declarations, locals or substitutions. An actual
    // candidate stays at its original position and is charged only once.
    fn fits(
        &mut self,
        required: usize,
        retry: bool,
        k: &mut Kernel,
        heads: &mut Heads<'_>,
        choices: &mut [Choice],
    ) -> Result<bool, String> {
        if required <= self.depth {
            return Ok(true);
        }
        let Some(known) = self.forced else {
            return Ok(false);
        };
        if retry
            || self.truncated
            || self.unresolved
            || heads.uncertain
            || !heads.rest.as_slice().is_empty()
            || required > crate::lf::MAX_CHECK_DEPTH
        {
            return Ok(false);
        }
        for (goal, _, _, _) in choices[known..].iter_mut().rev() {
            if goal.scalar.is_some() || !goal.partial.is_empty() || goal.next < goal.locals.len() {
                return Ok(false);
            }
            // Prepay the suspended Select. Even an exhausted cursor
            // takes one inspection, and a real rival must not pay twice.
            k.tick()?;
            let next = goal.object(k, heads)?;
            goal.probe = Probe::Paid(next);
            if next.is_some() {
                return Ok(false);
            }
        }
        self.forced = Some(choices.len());
        while required > self.depth {
            k.tick()?;
            self.depth = (self.depth * 2).min(crate::lf::MAX_CHECK_DEPTH);
        }
        Ok(true)
    }
}

// Keep fixed types with no named family on the same declaration
// cursor. A local variable is fixed only at its original binder depth.
// TYPE has its own bucket so type declarations do not compete with
// proof terms on every lookup.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Family {
    Product,
    Named(Id),
    Universe,
    Fixed,
}

impl Family {
    // A function stored at level l can end in a type from that
    // context under several more binders. Only remove binders that
    // do not occur in the result. Otherwise the head is still open.
    fn local(k: &mut Kernel, ty: Id, level: usize) -> Result<Option<Self>, String> {
        let mut cursor = Telescope::new(ty);
        let mut count = 0;
        while cursor.next(k)?.is_some() {
            count += 1;
        }
        if let Some(head) = k.rigid_head(cursor.ty) {
            return Ok(Some(Self::Named(head)));
        }
        let mut ty = cursor.ty;
        if !k.fixed_under(ty, level + count) {
            return Ok(None);
        }
        while count != 0 && !k.fixed_under(ty, 0) {
            let Some(outer) = k.strengthen(ty)? else {
                return Ok(None);
            };
            ty = outer;
            count -= 1;
        }
        Ok(Self::fixed(k, ty, level))
    }

    fn of(k: &Kernel, t: Id, scope: usize) -> Option<Self> {
        if matches!(k.node(t), Pi(..)) {
            Some(Self::Product)
        } else if let Some(head) = k.rigid_head(t) {
            Some(Self::Named(head))
        } else {
            Self::fixed(k, t, scope)
        }
    }

    fn fixed(k: &Kernel, t: Id, scope: usize) -> Option<Self> {
        if t == TYPE {
            Some(Self::Universe)
        } else if k.fixed_under(t, scope) && !matches!(k.node(t), Pi(..)) {
            Some(Self::Fixed)
        } else {
            None
        }
    }
}

// A goal resumes at the next local or declaration. All term IDs saved
// here belong to the prefix protected by the matching alternative.
#[derive(Clone)]
struct Goal {
    term: Id,
    family: Family,
    locals: Rc<Vec<Id>>,
    // Depth from the root, independent of the current frontier. Growing
    // it therefore preserves the allowance of every unvisited sibling.
    depth: usize,
    height: Height,
    wanted: Option<Id>,
    next: usize,
    decision: bool,
    partial: Vec<Candidate>,
    scalar: Option<usize>,
    probe: Probe,
}

#[derive(Clone)]
enum Probe {
    Fresh,
    Paid(Option<Id>),
}

// Index the visible declaration prefix once per search, in source order.
// These IDs belong to the checked signature, never a mutable trial.
struct Heads<'a> {
    // The query's first-order route already owns these direct facts.
    // They remain available as premises of higher-order derivations.
    projected_facts: Cow<'a, HashSet<Id>>,
    source: Candidates<'a>,
    uncertain: bool,
    rest: std::slice::Iter<'a, Id>,
    families: HashMap<Family, Vec<Head>>,
    numbers: Option<Rc<[Id]>>,
    widened: Option<Rc<[Id]>>,
}

#[derive(Clone, Copy)]
struct Head {
    id: Id,
    pattern: Option<Id>,
}

impl Heads<'_> {
    // Same-sort declarations stay on the ordinary head cursor.
    // Only stable signature IDs survive a matcher rewind.
    fn numeric(&mut self, k: &mut Kernel, signed: bool) -> Result<&[Id], String> {
        if self.numbers.is_none() {
            self.numbers = Some(crate::synth::query_naturals(k, self.source)?);
        }
        let numbers = self.numbers.as_deref().unwrap();
        if !signed {
            return Ok(numbers);
        }
        if self.widened.is_none() {
            let mut ids = Vec::new();
            for &id in self.source.objects {
                k.tick()?;
                if k.whnf(k.constant_type(id))? == NAT && self.source.visible_name(k, id) {
                    ids.push(id);
                }
            }
            k.charge(numbers.len());
            k.check_budget()?;
            ids.extend_from_slice(numbers);
            self.widened = Some(ids.into());
        }
        Ok(self.widened.as_deref().unwrap())
    }

    fn get(&mut self, k: &mut Kernel, family: Family, i: usize) -> Result<Option<Head>, String> {
        if let Some(&head) = self.families.get(&family).and_then(|v| v.get(i)) {
            return Ok(Some(head));
        }
        for &id in self.rest.by_ref() {
            k.tick()?;
            let result = Telescope::new(k.constant_type(id)).result(k)?;
            if result.function {
                self.families
                    .entry(Family::Product)
                    .or_default()
                    .push(Head { id, pattern: None });
            }
            if let Some(key) = Family::of(k, result.ty, 0) {
                // Unfolding may have built a temporary term. Retain only
                // declaration IDs and original patterns across rollback.
                let head = Head {
                    id,
                    pattern: (matches!(key, Family::Named(_)) && !result.reduced && !result.named)
                        .then_some(result.ty),
                };
                self.families.entry(key).or_default().push(head);
                if key == family {
                    return Ok(Some(head));
                }
            } else if !k.fixed_under(result.ty, 0) {
                self.uncertain = true;
            }
            if family == Family::Product && result.function {
                return Ok(Some(Head { id, pattern: None }));
            }
        }
        Ok(None)
    }
}

#[derive(Clone, Copy)]
struct Prefix {
    applied: usize,
    written: usize,
}

#[derive(Clone, Copy)]
enum Candidate {
    Scalar(Id),
    Intro,
    Decide,
    Local(usize, Id, Option<Prefix>),
    Object(Id, Option<Prefix>),
}

// A prefix can leave a function result. Each number of written
// arguments has one implicit insertion point, determined by the
// same expected product as in ordinary elaboration.
fn product_prefixes(
    k: &mut Kernel,
    mut ty: Id,
    goal: Id,
    scope: usize,
) -> Result<Vec<Prefix>, String> {
    let mut applied = 0;
    let mut written = 0;
    let mut points = Vec::new();
    loop {
        let mut end = None;
        let mut offered = false;
        loop {
            ty = k.whnf(ty)?;
            let Pi(_, _, body, Binder::Implicit) = k.node(ty) else {
                break;
            };
            k.tick()?;
            if end.is_none() {
                end = Some(if matches!(k.node(goal), Pi(_, _, _, Binder::Implicit)) {
                    applied
                } else {
                    crate::elab::insertion_room(k, scope + applied, ty, goal)?
                        .map_or(usize::MAX, |room| applied + room)
                });
            }
            if end == Some(applied) {
                points.push(Prefix { applied, written });
                offered = true;
            }
            applied += 1;
            ty = body;
        }
        if !offered {
            points.push(Prefix { applied, written })
        }
        let Pi(_, _, body, _) = k.node(ty) else { break };
        k.tick()?;
        written += 1;
        applied += 1;
        ty = body;
    }
    // For a fixed terminal head only a suffix of exactly the
    // requested length can match. A type argument, on the other
    // hand, can become a whole product after matching.
    let mut want = goal;
    let mut arity = 0;
    while let Pi(_, _, tail, _) = k.node(want) {
        k.tick()?;
        arity += 1;
        want = k.whnf(tail)?;
    }
    let fixed = |t, n| {
        k.rigid_head(t).is_some()
            || k.fixed_under(t, 0)
            || matches!(k.node(t),Var(i) if i>=n && i-n<scope)
    };
    if let (Some(x), Some(y)) = (k.rigid_head(ty), k.rigid_head(want)) {
        if x != y {
            return Ok(Vec::new());
        }
    }
    let exact = fixed(ty, applied) && fixed(want, arity);
    if exact {
        points.retain(|p| p.applied + arity == applied);
    }
    Ok(points)
}

impl Goal {
    fn candidate(
        &mut self,
        k: &mut Kernel,
        heads: &mut Heads<'_>,
    ) -> Result<Option<Candidate>, String> {
        if self.family == Family::Product {
            if std::mem::take(&mut self.decision) {
                return Ok(Some(Candidate::Intro));
            }
            loop {
                if let Some(c) = self.partial.pop() {
                    return Ok(Some(c));
                }
                let Some(c) = self.next_head(k, heads)? else {
                    return Ok(None);
                };
                self.prefixes(k, c)?;
            }
        }
        if let Some(c) = self.next_head(k, heads)? {
            return Ok(Some(c));
        }
        let Some(i) = &mut self.scalar else {
            return Ok(None);
        };
        k.tick()?;
        let next = heads.numeric(k, self.term == INT)?.get(*i).copied();
        *i += 1;
        Ok(next.map(Candidate::Scalar))
    }

    fn prefixes(&mut self, k: &mut Kernel, c: Candidate) -> Result<(), String> {
        let ty = match c {
            Candidate::Local(i, t, _) => k.weaken(t, i + 1)?,
            Candidate::Object(id, _) => k.constant_type(id),
            _ => unreachable!(),
        };
        for p in product_prefixes(k, ty, self.term, self.locals.len())?
            .into_iter()
            .rev()
        {
            self.partial.push(match c {
                Candidate::Local(i, t, _) => Candidate::Local(i, t, Some(p)),
                Candidate::Object(id, _) => Candidate::Object(id, Some(p)),
                _ => unreachable!(),
            });
        }
        Ok(())
    }
    fn next_head(
        &mut self,
        k: &mut Kernel,
        heads: &mut Heads<'_>,
    ) -> Result<Option<Candidate>, String> {
        // A true closed comparison contributes one ordinary proof.
        // A false or stuck decision says nothing about named evidence.
        if std::mem::take(&mut self.decision) {
            k.tick()?;
            match k.decide(self.term) {
                Ok(true) => return Ok(Some(Candidate::Decide)),
                Ok(false) => (),
                Err(_) => {
                    k.check_budget()?;
                    heads.uncertain = true;
                }
            }
        }
        let d = self.locals.len();
        while self.next < d {
            k.tick()?;
            let i = self.next;
            self.next += 1;
            // Weakening preserves the family. Compare the actual type
            // after moving it to the context of the requested goal.
            let level = d - 1 - i;
            let ty = self.locals[level];
            if self.family == Family::Product {
                let normal = k.whnf(ty)?;
                if matches!(k.node(normal), Pi(..)) {
                    return Ok(Some(Candidate::Local(i, ty, None)));
                }
                continue;
            }
            if self.scalar.is_some() && self.term == INT && k.whnf(ty)? == NAT {
                return Ok(Some(Candidate::Scalar(k.push(Var(i)))));
            }
            match Family::local(k, ty, level)? {
                Some(family) if family == self.family => {
                    return Ok(Some(Candidate::Local(i, ty, None)))
                }
                None => heads.uncertain = true,
                _ => (),
            }
        }
        if let Probe::Paid(next) = std::mem::replace(&mut self.probe, Probe::Fresh) {
            return Ok(next.map(|id| Candidate::Object(id, None)));
        }
        Ok(self.object(k, heads)?.map(|id| Candidate::Object(id, None)))
    }

    fn object(&mut self, k: &mut Kernel, heads: &mut Heads<'_>) -> Result<Option<Id>, String> {
        let d = self.locals.len();
        while let Some(head) = heads.get(k, self.family, self.next - d)? {
            k.tick()?;
            self.next += 1;
            if !clashes(k, head.pattern, self.term, None)? {
                return Ok(Some(head.id));
            }
        }
        Ok(None)
    }

    // Never force an unvisited suffix merely to avoid saving a branch.
    // Inspect already indexed rivals up to the cost of copying the continuation.
    fn retry(
        &mut self,
        k: &mut Kernel,
        heads: &Heads<'_>,
        mut room: usize,
    ) -> Result<bool, String> {
        let d = self.locals.len();
        if self.scalar.is_some()
            || !self.partial.is_empty()
            || self.next < d
            || heads.rest.len() != 0
        {
            return Ok(true);
        }
        let Some(entries) = heads.families.get(&self.family) else {
            return Ok(false);
        };
        for head in &entries[self.next - d..] {
            if room == 0 {
                return Ok(true);
            }
            room -= 1;
            k.tick()?;
            if !clashes(k, head.pattern, self.term, Some(&mut room))? {
                return Ok(true);
            }
            self.next += 1;
        }
        Ok(false)
    }
}

// Only different rigid heads can rule out an uninstantiated field.
// On partial inspection keep the alternative.
fn clashes(
    k: &mut Kernel,
    pattern: Option<Id>,
    mut goal: Id,
    mut room: Option<&mut usize>,
) -> Result<bool, String> {
    fn visit(k: &mut Kernel, room: &mut Option<&mut usize>) -> Result<bool, String> {
        if let Some(left) = room.as_deref_mut() {
            if *left == 0 {
                return Ok(false);
            }
            *left -= 1;
        }
        k.tick()?;
        Ok(true)
    }
    fn rigid(
        k: &mut Kernel,
        mut t: Id,
        room: &mut Option<&mut usize>,
    ) -> Result<Option<Id>, String> {
        while let App(f, _) = k.node(t) {
            if !visit(k, room)? {
                return Ok(None);
            }
            t = f;
        }
        Ok(k.rigid_head(t))
    }
    let Some(mut result) = pattern else {
        return Ok(false);
    };
    while let (App(f, x), App(g, y)) = (k.node(result), k.node(goal)) {
        if !visit(k, &mut room)? {
            return Ok(false);
        }
        if let Some(a) = rigid(k, x, &mut room)? {
            if rigid(k, y, &mut room)?.is_some_and(|b| a != b) {
                return Ok(true);
            }
        }
        result = f;
        goal = g;
    }
    Ok(false)
}

impl Candidate {
    fn instantiate(
        &self,
        m: &mut Matcher<'_>,
        goal: &Goal,
        search: &mut Frontier,
        slots: &mut Slots,
    ) -> Result<Option<(Id, Vec<Id>)>, String> {
        let (head, ty, prefix) = match *self {
            Candidate::Intro => unreachable!(),
            Candidate::Decide => return Ok(Some((m.kernel().push(Decide), Vec::new()))),
            Candidate::Scalar(t) => return Ok(Some((t, Vec::new()))),
            Candidate::Local(idx, ty, prefix) => {
                let k = m.kernel();
                (k.push(Var(idx)), k.weaken(ty, idx + 1)?, prefix)
            }
            Candidate::Object(id, prefix) => (id, m.kernel().constant_type(id), prefix),
        };
        let full = search.query
            && matches!(self, Candidate::Object(_, None))
            && matches!(m.kernel().node(ty), Pi(..));
        if full {
            m.kernel().tick()?;
            slots.infer_all = search.infer_all.contains(&head);
        }
        let ds = clause(
            m,
            head,
            ty,
            goal.term,
            goal.locals.len(),
            search.query.then_some(&mut *slots),
            prefix,
        )?;
        // Even on a hit, build fresh arguments, apply substitutions,
        // and match this occurrence against its actual goal.
        if full && !slots.infer_all && slots.braces.is_empty() {
            search.infer_all.insert(head);
        }
        Ok(ds.map(|ds| (head, ds)))
    }
}

// A decoded trial has a single substitution trail. Alternatives belong to
// the outer decoder, so no local retry can consume a sibling's interval.
fn select_clause(
    goal: &mut Goal,
    m: &mut Matcher<'_>,
    heads: &mut Heads<'_>,
    search: &mut Frontier,
    path: ApplicationPath<'_>,
) -> Result<Option<Candidate>, String> {
    let mut choices = Vec::new();
    while let Some(candidate) = goal.candidate(m.kernel(), heads)? {
        if matches!(candidate, Candidate::Intro) {
            if matches!(goal.height, Height::Atom) || goal.depth >= search.depth {
                search.truncated = true;
            } else {
                choices.push(candidate);
            }
            continue;
        }
        if goal.depth == 1
            && matches!(candidate, Candidate::Object(id,_) if heads.projected_facts.contains(&id))
        {
            continue;
        }
        // Only an actual matching clause owns an interval. Discharge
        // rigid clashes under the current substitution without leaking
        // its tentative equations into the next sibling.
        m.save()?;
        let ready = candidate
            .instantiate(m, goal, search, &mut Slots::default())
            .map(|matched| matched.map(|(_, domains)| domains.len()));
        m.reject()?;
        m.kernel().check_budget()?;
        match ready {
            // At the height boundary only short spines exist. Two
            // unavailable applications must not split the same cutoff.
            Ok(Some(arity)) if goal.height.arguments(arity).is_none() => {
                search.truncated = true;
            }
            Ok(Some(_)) => choices.push(candidate),
            Ok(None) => (),
            Err(_) => heads.uncertain = true,
        }
    }
    let k = m.kernel();
    if choices.is_empty() {
        return Ok(None);
    }
    // A supplied head is evidence of overlap only if it occurs in the
    // exact list offered to the decoder after all admission checks.
    let selected = match path {
        ApplicationPath::Draw(decoder, pool) => {
            decoder.split(k, choices.len());
            decoder.select(choices.len(), pool, |i, _| match choices[i] {
                Candidate::Intro => "lambda".into(),
                Candidate::Decide => "decide".into(),
                Candidate::Scalar(t) => k.spelling(t).unwrap_or("literal").to_string(),
                Candidate::Local(j, _, _) => format!("hyp{}", goal.locals.len() - 1 - j),
                Candidate::Object(id, _) => k.spelling(id).unwrap().to_string(),
            })
        }
        ApplicationPath::Replay(id) => {
            let mut arity = 0;
            let mut wanted = goal.wanted;
            while let Some(t) = wanted {
                let App(f, _) = k.node(t) else { break };
                k.tick()?;
                arity += 1;
                wanted = Some(f);
            }
            let fits = |prefix: Option<Prefix>| {
                prefix.is_none_or(|p| {
                    arity
                        == if search.checked_proof.is_some() {
                            p.applied
                        } else {
                            p.written
                        }
                })
            };
            choices.iter().position(|c| match *c {
                Candidate::Intro => matches!(k.node(id), Lam(..)),
                Candidate::Decide => matches!(k.node(id), Decide),
                Candidate::Scalar(t) => goal.wanted.is_some_and(|given| {
                    let field = match k.node(given) {
                        App(op, x) if k.lookup("of_nat") == Ok(op) => x,
                        _ => given,
                    };
                    match (k.node(t), k.node(field)) {
                        (Num(a), Num(b)) => a.same(b),
                        (Var(a), Var(b)) => a == b,
                        _ => t == field,
                    }
                }),
                Candidate::Object(t, p) => t == id && fits(p),
                Candidate::Local(i, _, p) => k.node(id) == Var(i) && fits(p),
            })
        }
    };
    Ok(selected.map(|i| choices.swap_remove(i)))
}

fn resolve<T>(
    m: &mut Matcher<'_>,
    heads: &mut Heads<'_>,
    original: Id,
    search: &mut Frontier,
    address: Option<(&mut Decoder, &mut Pool)>,
    accept: &mut Accept<'_, T>,
) -> Result<Option<T>, String> {
    let source = heads.source;
    search.query = true;
    drive(
        m,
        heads,
        vec![Work::Goal(
            original,
            Default::default(),
            1,
            Height::Family,
            search.checked_proof,
        )],
        search,
        address,
        |m, roots, search| {
            let &[raw] = roots else {
                return Err("missing LF search result".into());
            };
            match complete(m, source, original, raw, &search.braces) {
                Ok(Some((claim, term))) => {
                    if let Some(answer) = accept(m.kernel(), claim, term)? {
                        return Ok(Some(answer));
                    }
                    search.unresolved = true;
                }
                Ok(None) => (),
                Err(_) => search.unresolved = true,
            }
            Ok(None)
        },
    )
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
enum Readiness {
    Ready,
    Type,
    FlexibleBinder,
    Blocked,
}

// Prefer a rigid sibling before introducing a binder whose type a
// later match may determine. The rank can improve after each sibling.
fn readiness(m: &mut Matcher<'_>, mut ty: Id, mut d: usize) -> Result<Readiness, String> {
    let mut ready = Readiness::Ready;
    while let Ok(wh) = m.normal(ty, d) {
        if let Pi(_, dom, body, _) = m.kernel().node(wh) {
            if !m.kernel().fixed_under(dom, d) {
                ready = Readiness::FlexibleBinder;
            }
            ty = body;
            d += 1;
        } else {
            if Family::of(m.kernel(), wh, d).is_some() {
                return Ok(ready);
            }
            break;
        }
    }
    m.kernel().check_budget()?;
    Ok(Readiness::Blocked)
}

fn earlier_operand<T: Into<Option<Id>>>(
    m: &mut Matcher<'_>,
    goal: T,
    d: usize,
    rest: impl Iterator<Item = (usize, T)>,
) -> Result<Option<usize>, String> {
    let mut best = match goal.into() {
        Some(t) if m.kernel().fixed_under(t, d) => return Ok(None),
        Some(t) => readiness(m, t, d)?,
        None => Readiness::Type,
    };
    let mut selected = None;
    for (i, ty) in rest {
        if best == Readiness::Ready {
            break;
        }
        m.kernel().tick()?;
        let next = match ty.into() {
            Some(t) => readiness(m, t, d)?,
            None => Readiness::Type,
        };
        if next < best {
            best = next;
            selected = Some(i);
        }
    }
    Ok(selected)
}

// Consecutive goals on top of the stack are exactly the unsolved
// operands of this application. Swapping two operands schedules the
// inverse permutation on their proofs just before reconstruction.
fn schedule(m: &mut Matcher<'_>, task: &mut Work, todo: &mut Vec<Work>) -> Result<(), String> {
    // A rigid sibling gets the first chance to solve a type slot.
    // A genuinely open type is chosen before a blocked callback.
    let (goal, d) = match task {
        Work::Goal(goal, locals, ..) | Work::Braced(goal, locals, ..) => {
            (Some(*goal), locals.len())
        }
        Work::TypeArgument(_, locals, ..) => (None, locals.len()),
        _ => return Ok(()),
    };
    let sibling = |step: &Work| {
        matches!(
            step,
            Work::Goal(..) | Work::Braced(..) | Work::TypeArgument(..) | Work::Inferred(..)
        )
    };
    if !todo.last().is_some_and(sibling) {
        return Ok(());
    }
    let rest = todo
        .iter()
        .enumerate()
        .rev()
        .map_while(|(i, step)| match step {
            Work::Goal(ty, ..) | Work::Braced(ty, ..) => Some((i, Some(*ty))),
            Work::TypeArgument(..) => Some((i, None)),
            // A deferred prefix only copies a hole and is always ready.
            Work::Inferred(_) => Some((i, Some(TYPE))),
            _ => None,
        });
    if let Some(i) = earlier_operand(m, goal, d, rest)? {
        let mut start = todo.len();
        while start > 0 && sibling(&todo[start - 1]) {
            m.kernel().tick()?;
            start -= 1;
        }
        std::mem::swap(task, &mut todo[i]);
        todo.insert(start, Work::Swap(todo.len() - start, i - start));
    }
    Ok(())
}

// Remove only the implicit fields that the replay will infer. Written
// braces stay in the guide at the very same argument positions.
fn proof_arguments(
    k: &mut Kernel,
    head: Id,
    locals: &[Id],
    args: &mut Vec<Id>,
    braces: &[Brace],
) -> Result<(), String> {
    let mut ty = match k.node(head) {
        Const => k.constant_type(head),
        Var(i) => k.weaken(locals[locals.len() - 1 - i], i + 1)?,
        _ => return Err("not a constructor application".into()),
    };
    let mut explicit = Vec::new();
    let mut supplied = braces.iter().peekable();
    for (pos, x) in args.drain(..).rev().enumerate() {
        k.tick()?;
        let ty_head = k.whnf(ty)?;
        let Pi(_, _, body, binder) = k.node(ty_head) else {
            return Err("bad projected proof spine".into());
        };
        if binder != Binder::Implicit || supplied.next_if(|arg| arg.full == pos + 1).is_some() {
            explicit.push(x);
        }
        ty = k.subst(body, x)?;
    }
    explicit.reverse();
    *args = explicit;
    Ok(())
}

pub(super) fn hypothesis(k: &mut Kernel, d: usize) -> Result<String, String> {
    let mut name = format!("hyp{}", d);
    while k.declared(&name) {
        k.tick()?;
        name.push('\'');
    }
    Ok(name)
}

fn drive<T>(
    m: &mut Matcher<'_>,
    heads: &mut Heads<'_>,
    mut todo: Vec<Work>,
    search: &mut Frontier,
    mut address: Option<(&mut Decoder, &mut Pool)>,
    mut accept: impl FnMut(&mut Matcher<'_>, &[Id], &mut Frontier) -> Result<Option<T>, String>,
) -> Result<Option<T>, String> {
    let guided = address.is_some() || matches!(todo.last(), Some(Work::Goal(.., Some(_))));
    let mut stack = Vec::<Id>::new();
    let mut choices = Vec::new();
    loop {
        while let Some(mut task) = todo.pop() {
            // Even a walk with local backtracking may need a later
            // rigid premise to fix the type of an earlier binder.
            schedule(m, &mut task, &mut todo)?;
            if !matches!(&task, Work::Select(g) if matches!(g.probe, Probe::Paid(_))) {
                m.kernel().tick()?;
            }
            let braced = matches!(task, Work::Braced(..));
            match task {
                Work::Swap(left, right) => {
                    let last = stack.len() - 1;
                    stack.swap(last - left, last - right);
                }
                Work::Inferred(hole) => stack.push(hole),
                Work::Apply(mut f, arity, marks) => {
                    let mut marks = marks.iter().flat_map(|bs| bs.iter()).peekable();
                    for (i, x) in stack.drain(stack.len() - arity..).enumerate() {
                        f = m.kernel().push(App(f, x));
                        if let Some(mark) = marks.next_if(|arg| arg.written == i) {
                            search.braces.push((f, mark.object));
                        }
                    }
                    stack.push(f);
                }
                Work::TypeArgument(hole, locals, depth) => {
                    let d = locals.len();
                    let value = m.normal(hole, d)?;
                    if matches!(m.kernel().node(value), Symbol(_)) {
                        let Some((decoder, pool)) = &mut address else {
                            // A guide cannot justify an unobserved type
                            // choice. The ordinary cursor yields immediately
                            // to the same decoder that owns paid queries.
                            search.needs_type = search.checked_proof.is_none();
                            return Ok(None);
                        };
                        let Some(start) = search.depth.checked_sub(depth + search.type_cost) else {
                            decoder.unresolved();
                            break;
                        };
                        let mut left = start;
                        let Some(t) = crate::synth::query_type(
                            m.kernel(),
                            heads.source,
                            &locals,
                            &mut left,
                            decoder,
                            pool,
                        )?
                        else {
                            break;
                        };
                        search.type_cost += start - left;
                        if m.choose_type(value, t, d).is_err() {
                            m.kernel().check_budget()?;
                            search.unresolved = true;
                            break;
                        }
                    }
                    stack.push(hole);
                }
                Work::Bind(name) => {
                    let body = stack.pop().ok_or("missing LF search body")?;
                    stack.push(m.kernel().lambda(name, body));
                }
                Work::Goal(goal, mut locals, depth, height, wanted)
                | Work::Braced(goal, mut locals, depth, height, wanted) => {
                    let d = locals.len();
                    let Ok(goal) = m.normal(goal, d) else {
                        search.unresolved = true;
                        break;
                    };
                    if let Some(family) = Family::of(m.kernel(), goal, d) {
                        if guided || !matches!(family, Family::Named(_)) {
                            for level in 0..d {
                                m.kernel().tick()?;
                                let ty = locals[level];
                                if !m.kernel().fixed_under(ty, level) {
                                    Rc::make_mut(&mut locals)[level] = m.normal(ty, level)?;
                                }
                            }
                        }
                        let scalar = braced && matches!(goal, NAT | INT);
                        // An independent scalar goal under a lambda admits
                        // arithmetic around a checked body, even when that
                        // body must consume linear inputs.
                        heads.uncertain |=
                            scalar || !locals.is_empty() && matches!(goal, NAT | INT);
                        search.callback |= braced && family == Family::Product;
                        search.explicit_callback |= !braced && family == Family::Product;
                        todo.push(Work::Select(Goal {
                            term: goal,
                            scalar:scalar.then_some(0),
                            family,
                            locals,
                            depth,
                            height,
                            wanted,
                            next: 0,
                            partial:Vec::new(),
                            decision: family==Family::Product|| depth > 1
                                && matches!(family, Family::Named(id) if m.kernel().comparison_head(id))
                                && m.kernel().fixed_under(goal, 0),
                            probe: Probe::Fresh,
                        }));
                    } else {
                        search.unresolved = true;
                        break;
                    }
                }
                Work::Select(mut goal) => {
                    let mut chosen = false;
                    let mut wanted = goal.wanted;
                    let mut arguments = Vec::new();
                    while let Some(id) = wanted {
                        let App(f, x) = m.kernel().node(id) else {
                            break;
                        };
                        m.kernel().tick()?;
                        arguments.push(x);
                        wanted = Some(f);
                    }
                    while let Some(candidate) = match (&mut address, wanted) {
                        (Some((d, p)), _) => {
                            select_clause(&mut goal, m, heads, search, ApplicationPath::Draw(d, p))?
                        }
                        (None, Some(id)) => {
                            select_clause(&mut goal, m, heads, search, ApplicationPath::Replay(id))?
                        }
                        (None, None) => goal.candidate(m.kernel(), heads)?,
                    } {
                        let retry =
                            !guided && goal.retry(m.kernel(), heads, todo.len() + stack.len())?;
                        if retry {
                            m.save()?;
                        }
                        if matches!(candidate, Candidate::Intro) {
                            if matches!(goal.height, Height::Atom)
                                || !search.fits(
                                    goal.depth + 1,
                                    retry,
                                    m.kernel(),
                                    heads,
                                    &mut choices,
                                )?
                            {
                                search.truncated = true;
                                if retry {
                                    m.reject()?;
                                    continue;
                                }
                                break;
                            }
                            if retry {
                                for _ in 0..todo.len() + stack.len() {
                                    m.kernel().tick()?
                                }
                                choices.push((
                                    goal.clone(),
                                    todo.clone(),
                                    stack.clone(),
                                    search.braces.len(),
                                ));
                            }
                            let Pi(_, dom, body, _) = m.kernel().node(goal.term) else {
                                unreachable!()
                            };
                            let child = match wanted {
                                Some(id) => {
                                    let Lam(_, inner) = m.kernel().node(id) else {
                                        break;
                                    };
                                    Some(inner)
                                }
                                None => None,
                            };
                            let name = hypothesis(m.kernel(), goal.locals.len())?;
                            Rc::make_mut(&mut goal.locals).push(dom);
                            todo.push(Work::Bind(name));
                            todo.push(Work::Goal(
                                body,
                                goal.locals.clone(),
                                goal.depth + 1,
                                goal.height,
                                child,
                            ));
                            chosen = true;
                            break;
                        }
                        let scalar = matches!(candidate, Candidate::Scalar(_));
                        let mut slots = Slots::default();
                        let candidate = candidate.instantiate(m, &goal, search, &mut slots);
                        match candidate {
                            Ok(Some((head, domains)))
                                if search.fits(
                                    goal.depth + domains.len(),
                                    retry,
                                    m.kernel(),
                                    heads,
                                    &mut choices,
                                )? =>
                            {
                                if search.checked_proof.is_some()
                                    && domains.len() != arguments.len()
                                {
                                    if scalar {
                                        // The guide can carry the checked of_nat cast.
                                        arguments.clear();
                                    } else {
                                        proof_arguments(
                                            m.kernel(),
                                            head,
                                            &goal.locals,
                                            &mut arguments,
                                            &slots.braces,
                                        )?;
                                    }
                                }
                                if wanted.is_some() && domains.len() != arguments.len() {
                                    break;
                                }
                                if retry {
                                    for _ in 0..todo.len() + stack.len() {
                                        m.kernel().tick()?;
                                    }
                                    choices.push((
                                        goal.clone(),
                                        todo.clone(),
                                        stack.clone(),
                                        search.braces.len(),
                                    ));
                                }
                                let Some(height) = goal.height.arguments(domains.len()) else {
                                    search.truncated = true;
                                    break;
                                };
                                if let (Some((d, _)), Height::Remaining(n)) = (&mut address, height)
                                {
                                    if !domains.is_empty() && d.defer(n) {
                                        break;
                                    }
                                }
                                let marks =
                                    (!slots.braces.is_empty()).then(|| Rc::new(slots.braces));
                                todo.push(Work::Apply(head, domains.len(), marks.clone()));
                                let mut fields =
                                    marks.iter().flat_map(|bs| bs.iter()).rev().peekable();
                                let arity = domains.len();
                                for (i, premise) in domains.into_iter().rev().enumerate() {
                                    let braced =
                                        fields.next_if(|b| b.written == arity - 1 - i).is_some();
                                    if slots.inferred.last() == Some(&(arity - 1 - i)) {
                                        slots.inferred.pop();
                                        todo.push(Work::Inferred(premise));
                                        continue;
                                    }
                                    if slots.types.last() == Some(&(arity - 1 - i)) {
                                        slots.types.pop();
                                        // Bounded synthesis uses its own type grammar.
                                        // Here only a sibling may fix the type.
                                        if !matches!(height, Height::Family) {
                                            todo.push(Work::Inferred(premise));
                                            continue;
                                        }
                                        todo.push(Work::TypeArgument(
                                            premise,
                                            goal.locals.clone(),
                                            goal.depth + 1 + i,
                                        ));
                                        continue;
                                    }
                                    let request = if braced { Work::Braced } else { Work::Goal };
                                    todo.push(request(
                                        premise,
                                        goal.locals.clone(),
                                        goal.depth + 1 + i,
                                        height,
                                        arguments.get(i).copied(),
                                    ));
                                }
                                chosen = true;
                                break;
                            }
                            Ok(Some(_)) => search.truncated = true,
                            Ok(None) => (),
                            Err(_) => search.unresolved = true,
                        }
                        if !retry {
                            break;
                        }
                        m.reject()?;
                        m.kernel().check_budget()?;
                    }
                    if !chosen {
                        break;
                    }
                }
            }
            if todo.is_empty() {
                if let Some(answer) = accept(m, &stack, search)? {
                    return Ok(Some(answer));
                }
            }
        }
        m.kernel().check_budget()?;
        let Some((goal, rest, values, marks)) = choices.pop() else {
            return Ok(None);
        };
        search.forced = None;
        m.reject()?;
        search.braces.truncate(marks);
        todo = rest;
        stack = values;
        todo.push(Work::Select(goal));
    }
}

// Copy user braces to their solved application IDs. Only substituted
// holes need fresh reconstruction of their internal implicit fields.
fn written_types(
    k: &mut Kernel,
    roots: &[(Id, Id)],
    braces: &[(Id, bool)],
) -> Result<(HashSet<Id>, HashSet<Id>), String> {
    let mut written = HashSet::new();
    let mut objects = HashSet::new();
    if roots.iter().all(|(raw, solved)| raw == solved) {
        for &(app, object) in braces {
            k.tick()?;
            written.insert(app);
            if object {
                objects.insert(app);
            }
        }
        return Ok((written, objects));
    }
    let mut todo = roots.to_vec();
    while let Some((before, after)) = todo.pop() {
        k.tick()?;
        match (k.node(before), k.node(after)) {
            (App(f, x), App(g, y)) => {
                if let Ok(i) = braces.binary_search_by_key(&before, |mark| mark.0) {
                    written.insert(after);
                    if braces[i].1 {
                        objects.insert(after);
                    }
                }
                todo.extend([(f, g), (x, y)]);
            }
            (Lam(_, b), Lam(_, c)) => todo.push((b, c)),
            (Symbol(_), _) => mark_inferred(k, after, &mut written)?,
            _ => (),
        }
    }
    Ok((written, objects))
}

// An inferred prefix can itself contain checked applications. Restore
// their implicit positions before asking the elaborator to replay them.
pub(super) fn mark_inferred(
    k: &mut Kernel,
    after: Id,
    written: &mut HashSet<Id>,
) -> Result<(), String> {
    let mut types = vec![after];
    let mut spine = Vec::new();
    while let Some(mut node) = types.pop() {
        k.tick()?;
        match k.node(node) {
            App(..) => {
                while let App(f, x) = k.node(node) {
                    k.tick()?;
                    spine.push((node, x));
                    types.push(x);
                    node = f;
                }
                if !matches!(k.node(node), Const) {
                    spine.clear();
                    continue;
                }
                let mut ty = k.constant_type(node);
                for (app, arg) in spine.drain(..).rev() {
                    let wh = k.whnf(ty)?;
                    let Pi(_, _, body, binder) = k.node(wh) else {
                        return Err("invalid inferred type spine".into());
                    };
                    if binder == Binder::Implicit {
                        written.insert(app);
                    }
                    ty = k.subst(body, arg)?;
                }
            }
            Pi(_, a, b, _) | With(a, b) => types.extend([a, b]),
            Not(a) | Lam(_, a) => types.push(a),
            _ => (),
        }
    }

    Ok(())
}

fn complete(
    m: &mut Matcher<'_>,
    source: Candidates<'_>,
    original: Id,
    raw: Id,
    braces: &[(Id, bool)],
) -> Result<Option<(Id, Suggestion)>, String> {
    let claim = m.finish(original)?;
    // Resolve the shared witnesses at their original lexical depths.
    let solved = if m.kernel().fixed_under(raw, 0) {
        raw
    } else {
        m.finish(raw)?
    };
    let (mut written, objects) = written_types(m.kernel(), &[(raw, solved)], braces)?;
    let raw = solved;
    m.kernel().check_closed(claim, TYPE, false)?;
    let term = crate::elab::candidate(
        m.kernel(),
        raw,
        Some(claim),
        crate::elab::Hypotheses {
            written: Some(&written),
            ..Default::default()
        },
        Some(source.scope),
    )?;
    if m.kernel().check_derivation(term, claim).is_err() {
        m.kernel().check_budget()?;
        return Ok(None);
    }
    let text = crate::synth::display_objects(m.kernel(), raw, &mut written, objects)?;
    Ok(Some((claim, Suggestion { term, text })))
}

// Decode a single path up to the reconstruction limit. A local doubling
// pass would repeat the same choices and consume the address twice.
fn path_family<T>(
    m: &mut Matcher<'_>,
    source: Candidates<'_>,
    goal: Id,
    projected_facts: Cow<'_, HashSet<Id>>,
    path: ApplicationPath<'_>,
    mut accept: impl FnMut(&mut Kernel, Id, Suggestion) -> Result<Option<T>, String>,
) -> Result<Option<T>, String> {
    let mut heads = Heads {
        projected_facts,
        uncertain: false,
        source,
        rest: source.objects.iter(),
        families: HashMap::new(),
        numbers: None,
        widened: None,
    };
    let mut pass = Frontier {
        depth: crate::lf::MAX_CHECK_DEPTH,
        ..Frontier::default()
    };
    let (d, pool) = match path {
        ApplicationPath::Draw(d, pool) => (d, pool),
        ApplicationPath::Replay(id) => {
            pass.checked_proof = Some(id);
            return m.attempt(|m| resolve(m, &mut heads, goal, &mut pass, None, &mut accept));
        }
    };
    let found =
        m.attempt(|m| resolve(m, &mut heads, goal, &mut pass, Some((d, pool)), &mut accept))?;
    if d.pending == 0 && (pass.unresolved || pass.truncated || heads.uncertain) {
        d.unresolved();
    }
    Ok(found)
}

enum Handoff {
    None,
    Paid,
    Explicit,
}

fn solve_family<T>(
    m: &mut Matcher<'_>,
    source: Candidates<'_>,
    goal: Id,
    unresolved: &mut bool,
    needs_walk: &mut Handoff,
    mut accept: impl FnMut(&mut Kernel, Id, Suggestion) -> Result<Option<T>, String>,
) -> Result<Option<T>, String> {
    let mut heads = Heads {
        projected_facts: Cow::default(),
        uncertain: false,
        source,
        rest: source.objects.iter(),
        families: HashMap::new(),
        numbers: None,
        widened: None,
    };
    // A head has depth one. Each lambda and each binary application
    // adds one layer to its body or argument in reconstructed evidence.
    let mut depth = 1;
    loop {
        let mut pass = Frontier {
            depth,
            forced: Some(0),
            ..Frontier::default()
        };
        let found = m.attempt(|m| resolve(m, &mut heads, goal, &mut pass, None, &mut accept))?;
        if pass.needs_type {
            *needs_walk = Handoff::Paid;
            return Ok(None);
        }
        depth = pass.depth;
        if found.is_some() {
            return Ok(found);
        }
        if !pass.truncated || depth == crate::lf::MAX_CHECK_DEPTH {
            // An ordinary proof attempt can exhaust the LF matcher
            // while a projected operand still admits a callback.
            if pass.callback {
                *needs_walk = Handoff::Paid;
            } else if pass.explicit_callback {
                *needs_walk = Handoff::Explicit;
            }
            *unresolved |= pass.unresolved || pass.truncated || heads.uncertain;
            return Ok(None);
        }
        depth = (depth * 2).min(crate::lf::MAX_CHECK_DEPTH);
    }
}

fn pattern_goal(
    m: &mut Matcher<'_>,
    q: &Query,
    i: usize,
    expected: Id,
    seen: &mut HashMap<usize, Id>,
    remaining: usize,
) -> Result<Id, String> {
    m.kernel().tick()?;
    let Some(depth) = remaining.checked_sub(1) else {
        return Err("LF query exceeds the reconstruction depth".into());
    };
    match &q.pattern()[i] {
        // A repeated unknown denotes one term. Equal numbers, on the
        // other hand, can occur at different sorts in the same query.
        Term::Free => Ok(*seen.entry(i).or_insert_with(|| m.fresh(TYPE, i, 0))),
        Term::Num(n) | Term::Integer(n) => {
            let k = m.kernel();
            let literal = if matches!(q.pattern()[i], Term::Integer(_)) {
                Integer(*n)
            } else {
                Num(*n)
            };
            let raw = k.push(literal);
            elaborate(k, &HashSet::new(), raw, Some(expected))
        }
        Term::Call(name, args) => {
            let mut t = m.kernel().lookup(name)?;
            let mut ty = m.kernel().constant_type(t);
            for &x in args {
                let pi = m.normal(ty, 0)?;
                let Pi(_, dom, body, _) = m.kernel().node(pi) else {
                    return Err("bad query spine".into());
                };
                let arg = pattern_goal(m, q, x, dom, seen, depth)?;
                ty = m.kernel().subst(body, arg)?;
                t = m.kernel().push(App(t, arg));
            }
            Ok(t)
        }
        _ => Err("not a direct LF query".into()),
    }
}

pub(super) fn eligible(k: &mut Kernel, source: Candidates<'_>, goal: Id) -> Result<bool, String> {
    let normalized = k.whnf(goal)?;
    let Some(family) = k.rigid_head(normalized) else {
        return Ok(false);
    };
    for &id in source.objects {
        if matches!(role(k, id, family)?, Role::Higher | Role::Reduced) {
            return Ok(true);
        }
    }
    Ok(false)
}

// A checked short call can also arise by resolving each operand as a
// nullary rule. Replay just those heads with the same shared equations.
// At function types use the same implicit prefix as the neutral
// selector. A projection or a widening can remain unique to this probe.
fn direct(m: &mut Matcher<'_>, mut raw: Id, domains: &[Id], locals: &[Id]) -> Result<bool, String> {
    let mut args = Vec::new();
    while let App(f, x) = m.kernel().node(raw) {
        args.push(x);
        raw = f;
    }
    if args.len() != domains.len() {
        return Ok(false);
    }
    let d = locals.len();
    let mut operands: Vec<_> = args
        .into_iter()
        .rev()
        .zip(domains.iter().copied())
        .collect();
    for i in 0..operands.len() {
        let rest = operands
            .iter()
            .enumerate()
            .skip(i + 1)
            .map(|(j, &(_, ty))| (j, ty));
        if let Some(j) = earlier_operand(m, operands[i].1, d, rest)? {
            operands.swap(i, j);
        }
        let (arg, dom) = operands[i];
        let goal = m.normal(dom, d)?;
        let Some(family) = Family::of(m.kernel(), goal, d) else {
            return Ok(false);
        };
        let k = m.kernel();
        let (ty, level) = match k.node(arg) {
            Const => (k.constant_type(arg), 0),
            Var(i) => (k.weaken(locals[d - i - 1], i + 1)?, d),
            _ => return Ok(false),
        };
        let prefix = if family == Family::Product {
            let Some(prefix) = product_prefixes(k, ty, goal, d)?
                .into_iter()
                .find(|p| p.written == 0)
            else {
                return Ok(false);
            };
            Some(prefix)
        } else {
            if Family::local(k, ty, level)? != Some(family) {
                return Ok(false);
            }
            None
        };
        if !matches!(clause(m, arg, ty, goal, d,None,prefix)?, Some(ds) if ds.is_empty()) {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) enum Viability {
    Absent,
    Blocked,
    Ready,
}

// An open telescope never leaves this matcher. Only the raw application
// is handed back to the synthesis driver for its full scoped LF probe.
pub(super) fn viable(
    k: &mut Kernel,
    goal: Id,
    head: Id,
    ty: Id,
    locals: &[Id],
    short: &mut Vec<Id>,
) -> Result<Viability, String> {
    let scope = locals.len();
    if k.rigid_head(goal).is_none() {
        return Ok(Viability::Absent);
    }
    let mut applicable = Viability::Absent;
    matching(k, |m| {
        m.attempt::<()>(|m| {
            if let Ok(Some(domains)) = clause(m, head, ty, goal, scope, None, None) {
                for &domain in &domains {
                    applicable = Viability::Blocked;
                    if readiness(m, domain, scope)? != Readiness::Blocked {
                        applicable = Viability::Ready;
                        break;
                    }
                }
                if matches!(applicable, Viability::Ready) {
                    for term in std::mem::take(short) {
                        m.save()?;
                        let covered = direct(m, term, &domains, locals).unwrap_or(false);
                        m.reject()?;
                        m.kernel().check_budget()?;
                        if !covered {
                            short.push(term);
                        }
                    }
                }
            }
            m.kernel().check_budget()?;
            Ok(None)
        })
    })?;
    Ok(applicable)
}

pub(super) struct Inferred {
    pub fields: Vec<crate::elab::Premise>,
    pub written: HashSet<Id>,
    pub objects: HashSet<Id>,
    pub incomplete: bool,
}

fn synthesis(source: Candidates<'_>) -> (Heads<'_>, Frontier) {
    let heads = Heads {
        projected_facts: Cow::default(),
        uncertain: false,
        source,
        rest: source.objects.iter(),
        families: HashMap::new(),
        numbers: None,
        widened: None,
    };
    let pass = Frontier {
        depth: crate::lf::MAX_CHECK_DEPTH,
        ..Frontier::default()
    };

    (heads, pass)
}

// A later operand can determine a positional brace that is still
// unknown after matching the result. Resolve only those premises on
// the same path. Keep the actual proofs, so the driver never draws
// them a second time or loses its other introduction rules.
pub(super) fn pending(
    k: &mut Kernel,
    source: Candidates<'_>,
    fields: &[crate::elab::Premise],
    locals: &[Id],
    depth: usize,
    address: (&mut Decoder, &mut Pool),
) -> Result<Option<Inferred>, String> {
    use crate::elab::Argument;
    matching(k, |m| {
        m.attempt(|m| {
            let d = locals.len();
            let locals = Rc::new(locals.to_vec());
            let (mut heads, mut pass) = synthesis(source);
            pass.query = true;
            let mut selected = Vec::new();
            for group in m.resume_prefix(fields, d)? {
                // A previous match can turn this whole group into
                // independently typed operands. Leave those to synthesis.
                let mut needs = Vec::new();
                for i in group {
                    let domain = m.normal(fields[i].domain, d)?;
                    if !m.kernel().fixed_under(domain, d) {
                        needs.push(i);
                    }
                }
                if needs.is_empty() {
                    continue;
                }
                let tasks = needs
                    .iter()
                    .rev()
                    .enumerate()
                    .map(|(i, &j)| {
                        let request = if matches!(fields[j].argument, Argument::Braced) {
                            Work::Braced
                        } else {
                            Work::Goal
                        };
                        request(
                            fields[j].domain,
                            locals.clone(),
                            2 + i,
                            Height::Remaining(depth),
                            None,
                        )
                    })
                    .collect();
                let done = drive(
                    m,
                    &mut heads,
                    tasks,
                    &mut pass,
                    Some((address.0, address.1)),
                    |_, args, _| {
                        if args.len() != needs.len() {
                            return Err("missing LF prefix operand".into());
                        }
                        selected.extend(needs.iter().copied().zip(args.iter().copied()));
                        Ok(Some(()))
                    },
                )?;
                if done.is_none() {
                    return Ok(None);
                }
            }
            let mut fields = fields.to_vec();
            for p in &mut fields {
                p.domain = m.finish_at(p.domain, d)?;
                if let Argument::Pending(hole) = p.argument {
                    let value = m.finish_at(hole, d)?;
                    if !m.kernel().fixed_under(value, d) {
                        return Ok(None);
                    }
                    p.argument = Argument::Prefix(value);
                }
            }
            let mut roots = Vec::new();
            for (i, arg) in selected {
                let solved = m.finish_at(arg, d)?;
                if !source.visible(m.kernel(), solved)? {
                    return Ok(None);
                }
                roots.push((arg, solved));
                fields[i].argument = if matches!(fields[i].argument, Argument::Braced) {
                    Argument::Supplied(solved)
                } else {
                    Argument::Fixed(solved)
                };
            }
            let (written, objects) = written_types(m.kernel(), &roots, &pass.braces)?;
            Ok(Some(Inferred {
                fields,
                written,
                objects,
                incomplete: pass.truncated || pass.unresolved || heads.uncertain,
            }))
        })
    })
}

// Replay follows one supplied proof through the very same constraints,
// scope changes and operand schedule. It has no decisions of its own.
pub(super) enum ApplicationPath<'a> {
    Draw(&'a mut Decoder, &'a mut Pool),
    Replay(Id),
}

pub(super) fn application(
    k: &mut Kernel,
    source: Candidates<'_>,
    goal: Id,
    head: Id,
    (ty, height): (Id, Option<usize>),
    locals: &[Id],
    mut route: ApplicationPath<'_>,
) -> Result<Option<Id>, String> {
    matching(k, |m| {
        m.attempt(|m| {
            let (mut heads, mut pass) = synthesis(source);
            let Some(domains) = clause(m, head, ty, goal, locals.len(), None, None)? else {
                return Ok(None);
            };
            let mut arguments = Vec::new();
            if let ApplicationPath::Replay(mut term) = route {
                while term != head {
                    m.kernel().tick()?;
                    let App(f, x) = m.kernel().node(term) else {
                        return Ok(None);
                    };
                    arguments.push(x);
                    term = f;
                }
                if arguments.len() != domains.len() {
                    return Ok(None);
                }
            }
            let mut todo = vec![Work::Apply(head, domains.len(), None)];
            let height = height.map_or(Height::Family, Height::Remaining);
            let locals = Rc::new(locals.to_vec());
            for (i, premise) in domains.into_iter().rev().enumerate() {
                todo.push(Work::Goal(
                    premise,
                    locals.clone(),
                    2 + i,
                    height,
                    arguments.get(i).copied(),
                ));
            }
            let found = drive(
                m,
                &mut heads,
                todo,
                &mut pass,
                match &mut route {
                    ApplicationPath::Draw(d, pool) => Some((d, pool)),
                    ApplicationPath::Replay(_) => None,
                },
                |_, roots, _| match roots {
                    &[raw] => Ok(Some(raw)),
                    _ => Err("missing LF search result".into()),
                },
            )?;
            let ApplicationPath::Draw(d, _) = route else {
                return Ok(found);
            };
            if found.is_none()
                && d.pending == 0
                && (pass.unresolved || pass.truncated || heads.uncertain)
            {
                d.unresolved();
            }
            Ok(found)
        })
    })
}

// Preserve written indices where possible. Only an erased implicit may
// infer a private argument, and replay must reconstruct the original claim.
fn claim_text(
    k: &mut Kernel,
    t: Id,
    query: &Query,
    hidden: &mut bool,
    remaining: usize,
) -> Result<Option<String>, String> {
    k.tick()?;
    let Some(depth) = remaining.checked_sub(1) else {
        return Err("LF answer exceeds the reconstruction depth".into());
    };
    let mut h = t;
    let mut args = Vec::new();
    while let App(f, x) = k.node(h) {
        args.push(x);
        h = f;
    }
    if k.spelling(h).is_some_and(|name| !query.in_scope(name)) {
        *hidden = true;
        return Ok(None);
    }
    // A captured lambda needs its original binder slots. Diagnostic
    // pretty printing can leave loose de Bruijn indices in a claim.
    if matches!(k.node(t), Lam(..)) {
        if !query.visible_term(k, t)? {
            *hidden = true;
            return Ok(None);
        }
        let mut braces = HashSet::new();
        mark_inferred(k, t, &mut braces)?;
        let body = crate::synth::display_objects(k, t, &mut HashSet::new(), braces)?;
        return Ok(Some(format!("({body})")));
    }
    if !matches!(k.node(h), Const) || args.is_empty() {
        return Ok(Some(k.pretty(t, &mut Vec::new(), 256)));
    }
    let mut ty = k.constant_type(h);
    let mut out = k.render(h, 1);
    let mut omitted = false;
    for x in args.into_iter().rev() {
        let head = k.whnf(ty)?;
        let Pi(q, dom, body, vis) = k.node(head) else {
            return Err("bad answer spine".into());
        };
        if vis == Binder::Implicit && k.has_classes() && k.class_goal(dom)?.is_some() {
            // Automatic evidence does not occupy a source brace.
            *hidden = true;
            ty = k.subst(body, x)?;
            continue;
        }
        let text = claim_text(k, x, query, hidden, depth)?;
        // Braces always select the next implicit field. After a gap
        // the rest of that run must also be reconstructed by LF.
        omitted = vis == Binder::Implicit && (omitted || text.is_none());
        if omitted {
            if q != crate::usage::Qty::Zero {
                return Ok(None);
            }
            ty = k.subst(body, x)?;
            continue;
        }
        let Some(text) = text else {
            return Ok(None);
        };
        if vis == Binder::Implicit {
            out.push_str(&format!(" {{{}}}", text));
        } else if matches!(k.node(x), App(..)) || text.starts_with('-') {
            out.push_str(&format!(" ({})", text));
        } else {
            out.push(' ');
            out.push_str(&text);
        }
        ty = k.subst(body, x)?;
    }
    Ok(Some(out))
}

pub enum Resolution {
    // An ordinary enumeration paid for full coverage. A single
    // answer needing an explicit type or projected callback still needs that check.
    Walk(Option<Route>),
    ProjectedProof,
    Answer(String),
    Rejected(String),
    FirstOrder,
    Incomplete,
}

// Use first-order projection for families that have no higher-order
// candidates. Explicit suspensions let its guards rule out blocked arms.
#[derive(Clone, Default)]
pub(crate) struct Route {
    // Reuse a fixed query's partition on every ordinary probe. Keep
    // only the IDs of declarations in its immutable signature,
    // never syntax or bindings from a temporary trial.
    facts: Option<Rc<HashSet<Id>>>,
    active: bool,
    // A rigid candidate can be indexed by LF even when it has no
    // projected suspension. Unknown heads and missing alignments
    // remain incomplete even on a combined walk.
    lf_only: bool,
    partial: bool,
    // A registered projected callback still needs LF at the exact
    // selected coordinate, including on a scalar census.
    callback: bool,
}

impl Route {
    fn resolves(&self, q: &Query) -> bool {
        (self.active || q.family_route.is_some()) && q.setup.is_empty()
    }

    fn partial_projection(&self) -> bool {
        self.partial || self.lf_only
    }

    // Keep a complete scalar census on the existing projection. An
    // active LF route may supply proof terms at addresses where that
    // projection suspends, but not an unrepresented answer key.
    pub(crate) fn joint(&self, q: &Query, census: bool) -> Result<bool, String> {
        let can_resolve = self.resolves(q);
        if self.partial_projection() && (census || !can_resolve) {
            return Err("unresolved LF query coverage in decoded search".into());
        }
        Ok(can_resolve && (!census || q.family_route.is_some() || self.callback))
    }
}

pub(crate) fn paid(
    k: &mut Kernel,
    program: &Program,
    q: &Query,
    left: &mut usize,
) -> Result<Route, String> {
    route(k, program, q, left, true)
}

// The projected resolver checks the same property again after applying
// the actual earlier fields. A free scalar or class slot is not a callback.
pub(super) fn deferred_callback(
    k: &mut Kernel,
    arg: crate::frontend::Argument,
    binder: Binder,
    domain: Id,
    body: Id,
) -> Result<bool, String> {
    use crate::frontend::Argument;
    let head = k.whnf(domain)?;
    if !matches!(k.node(head), Pi(..)) || k.class_goal(domain)?.is_some() {
        return Ok(false);
    }
    match (arg, binder) {
        (Argument::Implicit(_), Binder::Implicit) => k.braced_premise(domain, body),
        (Argument::Explicit(_), Binder::Named(_)) | (Argument::Premise(_), Binder::Arrow) => {
            k.named_premise(domain, body)
        }
        _ => Ok(false),
    }
}

// An independent callback suspends in a real operand slot even
// without a Pending node. Count that projection only on a combined walk
// with the same visible declaration, full telescope and exact family.
// This admits a trial; both engines must still finish every paid path.
// Some(live) identifies a callback owner and whether its scalar guards
// can still demand the callback.
fn callback_owner(
    k: &mut Kernel,
    program: &Program,
    q: &Query,
    c: &crate::frontend::Clause,
    family: Id,
) -> Result<Option<bool>, String> {
    use crate::frontend::{Argument, ProofRoute};
    let Some(owner) = c.constructor.as_deref() else {
        return Ok(None);
    };
    if q.family_route == Some(ProofRoute::Lf)
        || !q.setup.is_empty()
        || q.plans().is_some()
        || c.spine.is_empty()
        || c.label != owner
        || !q.in_scope(owner)
        || program.projection(owner).is_some()
        || k.lookup(&c.name) != Ok(family)
        || program.incomplete_family(&c.name)
    {
        return Ok(None);
    }
    let Ok(id) = k.lookup(owner) else {
        return Ok(None);
    };
    if k.spelling(id) != Some(owner) {
        return Ok(None);
    }
    let mut ty = k.constant_type(id);
    let mut covered = false;
    let mut live = true;
    for arg in &c.spine {
        k.tick()?;
        let Pi(_, dom, body, binder) = k.node(ty) else {
            return Ok(None);
        };
        match (binder, arg) {
            (Binder::Implicit, Argument::Implicit(slot))
            | (Binder::Named(_), Argument::Explicit(slot)) => {
                if matches!(c.nodes.get(*slot), Some(Term::Free))
                    && deferred_callback(k, *arg, binder, dom, body)?
                {
                    covered = true;
                }
            }
            (Binder::Arrow, Argument::Premise(slot)) => {
                if matches!(c.nodes.get(*slot), Some(Term::Pending)) {
                    k.charge(c.body.len());
                    k.check_budget()?;
                    if !c.body.contains(slot) {
                        return Ok(None);
                    }
                    covered |= deferred_callback(k, *arg, binder, dom, body)?;
                }
            }
            (Binder::Arrow, Argument::Decide) => {
                // Direct census already executes that scalar guard.
                // A closed false primitive has no callback to request.
                // Named alternatives retain a Premise slot instead.
                if q.family_route.is_none()
                    && k.fixed_under(dom, 0)
                    && k.rigid_head(dom).is_some_and(|h| {
                        k.comparison_head(h)
                            && k.spelling(h)
                                .is_some_and(|name| !program.shared_decision(name))
                    })
                {
                    k.tick()?;
                    if matches!(k.decide(dom), Ok(false)) {
                        live = false;
                    }
                    k.check_budget()?;
                }
            }
            _ => return Ok(None),
        }
        ty = body;
    }
    Ok((covered && k.rigid_head(ty) == Some(family)).then_some(live))
}

fn route(
    k: &mut Kernel,
    program: &Program,
    q: &Query,
    left: &mut usize,
    coverage: bool,
) -> Result<Route, String> {
    let mut route = Route::default();
    let Term::Call(name, args) = &q.pattern()[q.root] else {
        return Ok(route);
    };
    route.partial = program.incomplete_family(name) && !program.supports_root(name);
    if coverage && program.blocked(name) {
        return Ok(route);
    }
    let (canonical, arity) = program.canonical(name, args.len());
    // A delayed query prepared before projection can lack an alignment
    // for a clause under a different spelling. It remains a pending arm.
    if let Some(plans) = q.plans() {
        for c in &program.clauses {
            *left = left.saturating_sub(1);
            if *left == 0 {
                return Ok(route);
            }
            if program.admits(canonical, arity, c) && !plans.prepared(c.identity()) {
                route.partial = true;
                break;
            }
        }
    }
    let family = k.lookup(canonical)?;
    if !program.resolution.contains_key(&Some(family)) && !program.resolution.contains_key(&None) {
        return Ok(route);
    }
    k.trial(left, |k| {
        // One cursor for both direct and alias buckets. A constructor
        // skipped while looking for an earlier arm can be needed later.
        // Keep only spellings owned by this program, never trial IDs.
        let mut clauses = program
            .clauses
            .iter()
            .filter(|c| program.admits(name, args.len(), c))
            .peekable();
        // Reducing a conclusion alias can also expose a first-order
        // primitive. The checked operand plan already owns these rules.
        let mut projected = HashSet::new();
        if let Some(proofs) = program.primitive_proofs(q) {
            for &rule in proofs {
                k.tick()?;
                let c = &program.clauses[rule];
                if program.operands(name, args.len(), c).is_some() {
                    projected.insert(c.label.as_str());
                }
            }
        }
        let mut pending = None;
        'families: for key in [Some(family), None] {
            for &id in program.resolution.get(&key).into_iter().flatten() {
                let fact = match role(k, id, family)? {
                    Role::Reduced if k.spelling(id).is_some_and(|s| projected.contains(s)) => {
                        continue
                    }
                    Role::Higher | Role::Reduced => false,
                    // Registration keeps a rigid, binder-free declaration
                    // in this index only when it has no projected clause.
                    Role::Direct
                        if k.rigid_head(k.constant_type(id)) == Some(family)
                            && program.has_lf_owner(canonical, arity) =>
                    {
                        true
                    }
                    Role::Direct => continue,
                    Role::Unknown if program.excludes_open_result(name, id) => continue,
                    Role::Unknown => {
                        route.partial = true;
                        continue;
                    }
                };
                // A direct query can try this family immediately. Only
                // a partial search or a decoder needs coverage of every arm.
                if !coverage {
                    route.active = true;
                    break 'families;
                }
                if program.excludes(k, q, args, id, family)? {
                    // A clash can exclude this proof without erasing
                    // the only checked owner of the query family.
                    if fact && clauses.peek().is_none() {
                        route.active = true;
                    }
                    continue;
                }
                route.active = true;
                if canonical != name {
                    route.partial = true;
                    break;
                }
                if route.lf_only || (pending.is_none() && clauses.peek().is_none()) {
                    route.lf_only = true;
                    // Keep inspecting declarations. A later unknown head can
                    // still escape both this projection and the LF index.
                    continue;
                }
                let owner = k.spelling(id).map(str::to_owned);
                let owner = owner.as_deref();
                let seen = pending.get_or_insert_with(HashMap::new);
                if !seen.contains_key(&owner) {
                    for c in clauses.by_ref() {
                        k.charge(1 + c.head.len() + c.body.len());
                        k.check_budget()?;
                        let suspended = c
                            .head
                            .iter()
                            .chain(&c.body)
                            .any(|&i| matches!(c.nodes[i], Term::Pending));
                        let callback = if suspended && q.family_route.is_some() {
                            false
                        } else {
                            match callback_owner(k, program, q, c, family)? {
                                Some(live) => live,
                                None if suspended => false,
                                None => continue,
                            }
                        };
                        let candidate = c.constructor.as_deref();
                        seen.insert(candidate, callback);
                        if candidate == owner {
                            break;
                        }
                    }
                }
                // A registered callback on a different, rigidly
                // excluded owner does not activate the LF arm.
                if let Some(&callback) = seen.get(&owner) {
                    route.callback |= callback;
                } else {
                    route.lf_only = true;
                }
            }
            if route.active && route.partial {
                break;
            }
        }
        Ok(String::new())
    })?;
    Ok(route)
}
pub fn needs_resolution(
    k: &mut Kernel,
    program: &Program,
    q: &Query,
    left: &mut usize,
) -> Result<bool, String> {
    Ok(route(k, program, q, left, true)?.partial_projection())
}

pub enum Output<'a> {
    Answer,
    Witness,
    Proof(Option<&'a mut crate::lf_parse::QueryGraph>),
}

pub fn answer(
    k: &mut Kernel,
    objects: &[Id],
    program: &Program,
    q: &Query,
    output: Output<'_>,
    left: &mut usize,
) -> Result<Resolution, String> {
    answer_with(k, objects, program, q, output, left, None)
}

// A direct fact has no proof premises. Its projected constructor and
// implicit arguments determine the same witness as LF resolution.
// A suspended clause, a partial projection or a higher-order index
// cannot establish that overlap.
fn projected_facts(k: &mut Kernel, program: &Program, q: &Query) -> Result<HashSet<Id>, String> {
    let mut facts = HashSet::new();
    // Use the same root partition in a paid draw and in overlap replay.
    // Inherited routes already offer these facts on the LF side.
    if q.family_route.is_some() {
        return Ok(facts);
    }
    let Term::Call(name, args) = &q.pattern()[q.root] else {
        return Ok(facts);
    };
    let (name, arity) = program.canonical(name, args.len());
    let family = k.lookup(name)?;
    let plans = q.plans();
    for c in &program.clauses {
        k.tick()?;
        if !program.admits(name, arity, c)
            || plans.as_ref().is_some_and(|p| !p.prepared(c.identity()))
        {
            continue;
        }
        let Some(label) = c.constructor.as_deref() else {
            continue;
        };
        k.charge(c.nodes.len() + c.spine.len());
        k.check_budget()?;
        if !c
            .spine
            .iter()
            .all(|arg| matches!(arg, crate::frontend::Argument::Implicit(_)))
            || c.nodes.iter().any(|n| matches!(n, Term::Pending))
        {
            continue;
        }
        let source = match program.projection(label) {
            Some(projection) if projection.steps.is_empty() => projection.source.as_str(),
            Some(_) => continue,
            None => label,
        };
        if let Ok(id) = k.lookup(source) {
            if matches!(role(k, id, family)?, Role::Direct) {
                facts.insert(id);
            }
        }
    }
    Ok(facts)
}

// Follow one checked projection through the same candidate lists as
// the LF draw. A failed or uncertain replay preserves the projection.
pub(super) fn distinct_projection(
    k: &mut Kernel,
    program: &Program,
    (query, route): (&Query, Option<&Route>),
    source: Candidates<'_>,
    text: String,
    proof: bool,
    witness: bool,
) -> Result<Option<String>, String> {
    let limit = crate::lf::MAX_CHECK_DEPTH;
    crate::lf_parse::distinct_answer(k, query, &text, |k, given, wanted| {
        let output = if proof {
            text.clone()
        } else {
            let claim = claim_text(k, given, query, &mut false, limit)?
                .ok_or("unprintable checked answer")?;
            if witness {
                format!("{claim}\n  {text}")
            } else {
                format!("{claim}\n")
            }
        };
        // A checked projection headed by an excluded fact cannot be
        // reproduced by the LF arm. Even hidden arguments still carry
        // the declaration identity in the elaborated application.
        let saved = route.and_then(|r| r.facts.as_ref());
        if let Some(facts) = saved {
            let mut head = wanted;
            while let App(f, _) = k.node(head) {
                k.tick()?;
                head = f;
            }
            k.tick()?;
            if facts.contains(&head) {
                return Ok((output, None));
            }
        }
        let replay = matching(k, |m| {
            let goal = pattern_goal(m, query, query.root, TYPE, &mut HashMap::new(), limit)?;
            let facts = match saved {
                Some(facts) => Cow::Borrowed(facts.as_ref()),
                None => Cow::Owned(projected_facts(m.kernel(), program, query)?),
            };
            path_family(
                m,
                source,
                goal,
                facts,
                ApplicationPath::Replay(wanted),
                |k, conclusion, term| {
                    let Some(claim) = claim_text(k, conclusion, query, &mut false, limit)? else {
                        return Ok(None);
                    };
                    Ok(Some(format!("%check {} : {claim}\n", term.text)))
                },
            )
        });
        k.check_budget()?;
        Ok((output, replay.unwrap_or(None)))
    })
}

pub(crate) fn answer_with(
    k: &mut Kernel,
    objects: &[Id],
    program: &Program,
    q: &Query,
    mut output: Output<'_>,
    left: &mut usize,
    draw: Option<(&mut Decoder, &mut Pool, Option<Route>)>,
) -> Result<Resolution, String> {
    let proof = matches!(output, Output::Proof(_));
    let witness = matches!(output, Output::Witness);
    let Term::Call(name, args) = &q.pattern()[q.root] else {
        return Ok(Resolution::FirstOrder);
    };
    // A paid draw selects one witness. Its caller owns enumeration.
    // Computed inputs still need their first-order setup constraints.
    let skip = (q.all && draw.is_none()) || !q.setup.is_empty();
    let (route, mut draw) = match draw {
        Some((d, p, prepared)) => {
            let route = match prepared {
                Some(route) => route,
                None => paid(k, program, q, left)?,
            };
            if d.census && route.partial_projection() {
                return Err("incomplete query coverage in answer enumeration".into());
            }
            (route, Some((d, p)))
        }
        None => (route(k, program, q, left, skip)?, None),
    };
    if *left == 0 {
        return if proof && draw.is_none() {
            Err("certificate search budget exhausted".into())
        } else {
            Ok(Resolution::Answer("budget_exhausted\n".into()))
        };
    }
    if !route.active && !route.partial && q.family_route.is_none() {
        return Ok(Resolution::FirstOrder);
    }
    let inherited = q.family_route;
    if draw.is_none() && q.all && route.resolves(q) {
        let mut route = route;
        if inherited.is_none() {
            k.trial(left, |k| {
                route.facts = Some(Rc::new(projected_facts(k, program, q)?));
                Ok(String::new())
            })?;
        }
        return Ok(Resolution::Walk(Some(route)));
    }
    let mut hidden = false;
    let mut rejected = None;
    let mut incomplete = (!route.active && inherited.is_none()) || skip;
    let (name, arity) = program.canonical(name, args.len());
    let projected = || {
        if let Some(a) = inherited {
            return a != crate::frontend::ProofRoute::Lf;
        }
        program
            .clauses
            .iter()
            .any(|c| program.admits(name, arity, c))
    };
    if let Some((d, pool)) = &mut draw {
        // The proof selected below cannot discharge an unrepresented sibling.
        if route.partial {
            d.unresolved();
        }
        // A projected clause can compute an answer that the LF matcher
        // cannot construct. Keep both searches on the same frontier.
        if incomplete {
            // When setup must run first, every suspended projected owner
            // still has its actual guards and can fail on a rigid mismatch.
            return Ok(if route.partial_projection() {
                Resolution::Incomplete
            } else {
                Resolution::FirstOrder
            });
        }
        if projected() {
            d.split_at(k, *left, 2);
            match d.uniform(2, pool) {
                Some(0) => (),
                Some(_) => return Ok(Resolution::ProjectedProof),
                None => return Ok(Resolution::Answer(String::new())),
            }
        }
    }
    let mut needs_walk = Handoff::None;
    let result = if incomplete {
        String::new()
    } else {
        k.trial(left, |k| {
            let candidate = matching(k, |m| {
                let Ok(goal) = pattern_goal(
                    m,
                    q,
                    q.root,
                    TYPE,
                    &mut HashMap::new(),
                    crate::lf::MAX_CHECK_DEPTH,
                ) else {
                    m.kernel().check_budget()?;
                    incomplete = true;
                    return Ok(None);
                };
                let source = Candidates {
                    objects,
                    scope: &program.scope,
                };
                let accept = |k: &mut Kernel, original, proposal: Suggestion| {
                    let Some(claim) =
                        claim_text(k, original, q, &mut hidden, crate::lf::MAX_CHECK_DEPTH)?
                    else {
                        return Ok(None);
                    };
                    if !proof && !witness && !hidden {
                        let same = crate::lf_parse::check_resolved(
                            k,
                            q,
                            &claim,
                            original,
                            proposal.term,
                            &proposal.text,
                        )?;
                        return Ok(same.then(|| format!("{claim}\n")));
                    }
                    let text = format!("%check {} : {}\n", proposal.text, claim);
                    let same = match &mut output {
                        Output::Proof(Some(graph)) => {
                            use crate::lf_parse::QueryCheck;
                            match graph.offer(k, q, &text, Some(original))? {
                                QueryCheck::Accepted => true,
                                QueryCheck::Missing => false,
                                QueryCheck::Rejected { reason, cost } => {
                                    k.charge(cost);
                                    k.check_budget()?;
                                    rejected.get_or_insert(reason);
                                    false
                                }
                            }
                        }
                        _ => crate::lf_parse::read_answer(k, q, &text, |k, goal| {
                            k.equal(original, goal)
                        })?,
                    };
                    Ok(same.then(|| {
                        if proof {
                            text
                        } else if witness {
                            format!("{claim}\n  {text}")
                        } else {
                            format!("{claim}\n")
                        }
                    }))
                };
                match &mut draw {
                    Some((d, pool)) => {
                        let facts = match &route.facts {
                            Some(facts) => Cow::Borrowed(facts.as_ref()),
                            None => Cow::Owned(projected_facts(m.kernel(), program, q)?),
                        };
                        path_family(
                            m,
                            source,
                            goal,
                            facts,
                            ApplicationPath::Draw(d, pool),
                            accept,
                        )
                    }
                    None => solve_family(m, source, goal, &mut incomplete, &mut needs_walk, accept),
                }
            })?;
            Ok(candidate.unwrap_or_default())
        })?
    };
    match needs_walk {
        Handoff::Paid => return Ok(Resolution::Walk(None)),
        Handoff::Explicit if projected() => {
            // A product inside an LF-only derivation is not itself
            // evidence of a pending projected operand.
            let next = paid(k, program, q, left)?;
            if next.callback || (inherited.is_some() && !next.lf_only) {
                return Ok(Resolution::Walk(Some(next)));
            }
        }
        _ => (),
    }
    incomplete |= route.partial_projection();
    if let Some((d, _)) = draw {
        if result.is_empty() && (hidden || incomplete) {
            d.unresolved();
        }
        return Ok(Resolution::Answer(result));
    }
    if result.is_empty() {
        if let Some(reason) = rejected {
            return if projected() {
                Ok(Resolution::Rejected(reason))
            } else {
                Err(reason)
            };
        }
    }
    if result.is_empty() && !projected() {
        return if proof {
            Err("no ground certificate found".into())
        } else if hidden || incomplete {
            Ok(Resolution::Answer("unresolved\n".into()))
        } else {
            Ok(Resolution::Answer("no_answer\n".into()))
        };
    }
    if proof && *left == 0 {
        return Err("certificate search budget exhausted".into());
    }
    Ok(if !result.is_empty() {
        Resolution::Answer(result)
    } else if hidden
        || incomplete
            && (route.partial_projection() || !skip && needs_resolution(k, program, q, left)?)
    {
        Resolution::Incomplete
    } else {
        Resolution::FirstOrder
    })
}

#[test]
fn independent_fields_respect_later_binder_depth() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let mut parser = crate::discovery::parser(
        "u : type\n\
        token : type\n\
        p : (u -o u) -> type\n\
        used : (r : u -o u) -> p r\n\
        field : (r : u -o u) -> p r -> token\n\
        later : (r : u -o u) -> u -> p r\n\
        outer : (r : u -o u) -> ((s : u -o u) -> p r) -> token\n\
        shadow : (r : u -o u) -> ((r : u -o u) -> p r) -> token",
    )?;
    parser.run(&mut k, false)?;
    for label in ["used", "field", "later", "outer", "shadow"] {
        let ty = k.constant_type(k.lookup(label)?);
        let Pi(_, dom, body, Binder::Named(_)) = k.node(ty) else {
            panic!("expected explicit parameter of {label}");
        };
        assert_eq!(k.named_premise(dom, body)?, label == "shadow", "{label}");
    }
    Ok(())
}

#[test]
fn nested_clash_pays_for_each_inspected_application() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    let mut parser = crate::discovery::parser(
        "t : type\n\
        x : t\n\
        p : t -> type\n\
        f : t -> t -> t -> t -> t -> t -> t -> t -> t\n\
        g : t -> t -> t -> t -> t -> t -> t -> t -> t\n\
        left : p (f x x x x x x x x)\n\
        right : p (g x x x x x x x x)",
    )?;
    parser.run(&mut k, false)?;
    let a = k.constant_type(k.lookup("left")?);
    let b = k.constant_type(k.lookup("right")?);
    // One field and two eight-argument spines.
    let mut short = 16;
    assert!(!clashes(&mut k, Some(a), b, Some(&mut short))?);
    assert_eq!(short, 0);
    let mut enough = 17;
    assert!(clashes(&mut k, Some(a), b, Some(&mut enough))?);
    assert_eq!(enough, 0);
    Ok(())
}

#[test]
fn callback_coverage_requires_the_registered_slot() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let mut parser = crate::discovery::parser(
        "u : type\nx : u\ntoken : nat -> type\n\
         a : {0 f : u -o u}. lt I 3 -> token I\n\
         b : {0 g : u -o u}. lt I 4 -> token I\n\
         %query all token _",
    )?;
    parser.run(&mut k, false)?;
    let mut program = parser.into_program().0;
    let q = program.queries.pop().unwrap();
    let partial = |k: &mut Kernel, p: &Program| needs_resolution(k, p, &q, &mut 10_000);
    assert!(!partial(&mut k, &program)?);
    let i = program.clauses.iter().position(|c| c.label == "b").unwrap();
    // Matching the shape of a sibling never covers b. A free index
    // also cannot stand in for a missing callback field.
    program.clauses[i].constructor = Some("a".into());
    assert!(partial(&mut k, &program)?);
    program.clauses[i].constructor = Some("b".into());
    program.clauses[i].spine.remove(1);
    assert!(partial(&mut k, &program)?);
    Ok(())
}

#[test]
fn projected_coverage_tracks_owners_across_buckets_and_retries() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let mut parser = crate::discovery::parser(
        "p : nat -> type\n\
        q : nat -> type\n\
        early : (nat -o nat) -> p 0\n\
        ok : p 1\n\
        unrelated : (nat -o nat) -> q 0\n\
        late : (nat -o nat) -> p 2\n\
        %query all p _",
    )?;
    parser.run(&mut k, false)?;
    let mut program = parser.into_program().0;
    let query = program.queries.pop().unwrap();
    let check = |k: &mut Kernel, p: &Program| -> Result<_, String> {
        let mut left = 10_000;
        let partial = needs_resolution(k, p, &query, &mut left)?;
        Ok((partial, 10_000 - left))
    };
    let original = check(&mut k, &program)?;
    assert!(!original.0 && original.1 > 1);
    // Inactive families do not consume the caller's trial fuel.
    let q = k.lookup("q")?;
    program.resolution.remove(&Some(q));
    program.clauses.retain(|c| c.name != "q");
    assert_eq!(check(&mut k, &program)?, original);

    // Classify early through the unknown-head bucket. Looking for late
    // consumes both suspensions, so early must remain available.
    let family = k.lookup("p")?;
    let early = k.lookup("early")?;
    program
        .resolution
        .get_mut(&Some(family))
        .unwrap()
        .retain(|&id| id != early);
    program.resolution.entry(None).or_default().push(early);
    assert_eq!(check(&mut k, &program)?, original);
    let mut short = original.1 - 1;
    needs_resolution(&mut k, &program, &query, &mut short)?;
    assert_eq!(short, 0);
    assert_eq!(check(&mut k, &program)?, original);

    // A namesake with the wrong family or arity cannot cover this rule.
    // Neither a different owner nor unused Pending nodes count.
    let i = program
        .clauses
        .iter()
        .position(|c| c.constructor.as_deref() == Some("early"))
        .unwrap();
    program.clauses[i].name = "q".into();
    assert!(check(&mut k, &program)?.0);
    program.clauses[i].name = "p".into();
    let slot = program.clauses[i].head[0];
    program.clauses[i].head.push(slot);
    assert!(check(&mut k, &program)?.0);
    program.clauses[i].head.pop();
    program.clauses[i].constructor = Some("Other::early".into());
    assert!(check(&mut k, &program)?.0);
    program.clauses[i].constructor = Some("early".into());
    program.clauses[i].body.clear();
    assert!(check(&mut k, &program)?.0);

    let interrupt = crate::lf::Interrupt::default();
    k.set_interrupt(&interrupt);
    interrupt.cancel();
    assert!(check(&mut k, &program).unwrap_err().contains("cancelled"));
    Ok(())
}

#[test]
fn uncovered_result_alias_only_blocks_complete_coverage() -> Result<(), String> {
    let direct = "opaque : (nat -o nat) -> p 0";
    let alias = "alias : (nat -o nat) -> hidden 0";
    for (first, last) in [(direct, alias), (alias, direct)] {
        let mut k = Kernel::new(100_000);
        let mut parser = crate::discovery::parser(&format!(
            "p : nat -> type\n\
            hidden : nat -> type = x => p x\n\
            ok : p 1\n\
            {first}\n\
            {last}\n%query p 1\n%query p 0"
        ))?;
        parser.run(&mut k, false)?;
        let mut program = parser.into_program().0;
        for q in &program.queries {
            assert!(!needs_resolution(&mut k, &program, q, &mut 10_000)?);
        }
        // Both owners now have a pending clause under p. Removing just the
        // forwarded one leaves a direct search, but cannot cover hidden 0.
        let slot = program
            .clauses
            .iter()
            .position(|c| c.name == "p" && c.constructor.as_deref() == Some("alias"))
            .unwrap();
        program.clauses.remove(slot);
        for q in &program.queries {
            let direct = route(&mut k, &program, q, &mut 10_000, false)?;
            assert!(direct.active && !direct.partial);
        }
        let matching = &program.queries[1];
        assert!(needs_resolution(&mut k, &program, matching, &mut 10_000)?);
    }
    Ok(())
}
