//! Bounded LF resolution for indexed judgments with higher-order rules.
//! Premises share the same elaborator. Only the finished object is trusted,
//! after fresh elaboration and a kernel check of its type and usage.
use crate::elab::{elaborate, matching, Matcher};
use crate::frontend::{Program, Query, Term};
use crate::lf::{Binder, Id, Kernel, Node::*, TYPE};
use crate::lf_parse::Candidates;
use crate::synth::Suggestion;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

#[derive(Clone)]
enum Work {
    Goal(Id, Rc<Vec<Id>>, usize),
    Select(Goal),
    Apply(Id, usize),
    Bind(String),
}

type Accept<'a, T> = dyn FnMut(&mut Kernel, Id, Suggestion) -> Result<Option<T>, String> + 'a;

// Expose each checked product, including any hidden under a type alias.
// Classification and instantiation consume exactly the same telescope.
struct Telescope {
    ty: Id,
    reduced: bool,
    named: bool,
}

impl Telescope {
    fn new(ty: Id) -> Self {
        Self {
            ty,
            reduced: false,
            named: false,
        }
    }

    fn next(&mut self, k: &mut Kernel) -> Result<Option<(Id, Binder)>, String> {
        let head = k.whnf(self.ty)?;
        self.reduced |= head != self.ty;
        if let Pi(_, dom, body, vis) = k.node(head) {
            self.ty = body;
            self.named |= matches!(vis, Binder::Named(_));
            Ok(Some((dom, vis)))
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
fn role(k: &mut Kernel, object: Id, family: Id) -> Result<Role, String> {
    let mut ty = Telescope::new(k.constant_type(object));
    let mut found = false;
    while let Some((dom, vis)) = ty.next(k)? {
        let mut domain = Telescope::new(dom);
        if domain.next(k)?.is_some() {
            while domain.next(k)?.is_some() {}
            // Predicate callbacks and unused explicit fields stay with
            // first-order projection. Arrow premises need a derivation.
            found |= vis == Binder::Arrow || (domain.ty != TYPE && !k.fixed_under(ty.ty, 0));
        }
    }
    Ok(match k.rigid_head(ty.ty) {
        Some(key) if found && key == family => Role::Higher,
        Some(key) if ty.reduced && key == family => Role::Reduced,
        // A conjunction retains its connective regardless of its
        // inputs. Its component heads have their own coverage checks.
        None if !matches!(k.node(ty.ty), With(..)) && !k.fixed_under(ty.ty, 0) => Role::Unknown,
        _ => Role::Direct,
    })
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

fn clause(
    m: &mut Matcher<'_>,
    head: Id,
    ty: Id,
    goal: Id,
    scope: usize,
) -> Result<Option<Vec<Id>>, String> {
    let mut cursor = Telescope::new(ty);
    let mut domains = Vec::new();
    let mut pos = 0;
    while let Some((dom, vis)) = cursor.next(m.kernel())? {
        pos += 1;
        let arg = match vis {
            Binder::Implicit => m.fresh(head, pos, scope),
            Binder::Arrow => {
                domains.push(dom);
                TYPE // absent from the codomain of a nondependent arrow
            }
            Binder::Named(_) => return Err("unsupported explicit LF argument".into()),
        };
        cursor.ty = m.kernel().subst(cursor.ty, arg)?;
    }
    let result = cursor.ty;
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
    // Number of saved alternatives already proved empty. After any
    // backtracking, resume ordinary ordered iterative deepening.
    forced: Option<usize>,
}

type Choice = (Goal, Vec<Work>, Vec<Id>);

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
        for (goal, _, _) in choices[known..].iter_mut().rev() {
            if goal.next < goal.locals.len() {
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

// A goal resumes at the next local or declaration. All term IDs saved
// here belong to the prefix protected by the matching alternative.
#[derive(Clone)]
struct Goal {
    term: Id,
    family: Id,
    locals: Rc<Vec<Id>>,
    // Depth from the root, independent of the current frontier. Growing
    // it therefore preserves the allowance of every unvisited sibling.
    depth: usize,
    next: usize,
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
    source: Candidates<'a>,
    uncertain: bool,
    rest: std::slice::Iter<'a, Id>,
    families: HashMap<Id, Vec<Head>>,
}

#[derive(Clone, Copy)]
struct Head {
    id: Id,
    pattern: Option<Id>,
}

impl Heads<'_> {
    fn get(&mut self, k: &mut Kernel, family: Id, i: usize) -> Result<Option<Head>, String> {
        if let Some(&head) = self.families.get(&family).and_then(|v| v.get(i)) {
            return Ok(Some(head));
        }
        for &id in self.rest.by_ref() {
            k.tick()?;
            let result = Telescope::new(k.constant_type(id)).result(k)?;
            if let Some(key) = k.rigid_head(result.ty) {
                // Unfolding may have built a temporary term. Retain only
                // declaration IDs and original patterns across rollback.
                let head = Head {
                    id,
                    pattern: (!result.reduced && !result.named).then_some(result.ty),
                };
                self.families.entry(key).or_default().push(head);
                if key == family {
                    return Ok(Some(head));
                }
            } else if !k.fixed_under(result.ty, 0) {
                self.uncertain = true;
            }
        }
        Ok(None)
    }
}

enum Candidate {
    Local(usize, Id),
    Object(Id),
}

impl Goal {
    fn candidate(
        &mut self,
        k: &mut Kernel,
        heads: &mut Heads<'_>,
    ) -> Result<Option<Candidate>, String> {
        let d = self.locals.len();
        while self.next < d {
            k.tick()?;
            let i = self.next;
            self.next += 1;
            // Weakening preserves the rigid family. Leave the local
            // arguments to matching in the extended context.
            let ty = self.locals[d - 1 - i];
            let result = Telescope::new(ty).result(k)?;
            match k.rigid_head(result.ty) {
                Some(family) if family == self.family => return Ok(Some(Candidate::Local(i, ty))),
                None if !k.fixed_under(result.ty, d) => heads.uncertain = true,
                _ => (),
            }
        }
        if let Probe::Paid(next) = std::mem::replace(&mut self.probe, Probe::Fresh) {
            return Ok(next.map(Candidate::Object));
        }
        Ok(self.object(k, heads)?.map(Candidate::Object))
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
        if self.next < d || heads.rest.len() != 0 {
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

fn resolve<T>(
    m: &mut Matcher<'_>,
    heads: &mut Heads<'_>,
    original: Id,
    search: &mut Frontier,
    accept: &mut Accept<'_, T>,
) -> Result<Option<T>, String> {
    let mut todo = vec![Work::Goal(original, Default::default(), 1)];
    let mut stack = Vec::<Id>::new();
    let mut choices = Vec::new();
    loop {
        while let Some(task) = todo.pop() {
            if !matches!(&task, Work::Select(g) if matches!(g.probe, Probe::Paid(_))) {
                m.kernel().tick()?;
            }
            match task {
                Work::Apply(mut f, arity) => {
                    for x in stack.drain(stack.len() - arity..) {
                        f = m.kernel().push(App(f, x));
                    }
                    stack.push(f);
                }
                Work::Bind(name) => {
                    let body = stack.pop().ok_or("missing LF search body")?;
                    stack.push(m.kernel().lambda(name, body));
                }
                Work::Goal(goal, mut locals, depth) => {
                    let d = locals.len();
                    let Ok(goal) = m.normal(goal, d) else {
                        search.unresolved = true;
                        break;
                    };
                    if let Pi(_, dom, body, _) = m.kernel().node(goal) {
                        if !search.fits(depth + 1, false, m.kernel(), heads, &mut choices)? {
                            search.truncated = true;
                            break;
                        }
                        let mut name = format!("hyp{}", d);
                        while m.kernel().declared(&name) {
                            m.kernel().tick()?;
                            name.push('\'');
                        }
                        Rc::make_mut(&mut locals).push(dom);
                        todo.push(Work::Bind(name));
                        todo.push(Work::Goal(body, locals, depth + 1));
                    } else if let Some(family) = m.kernel().rigid_head(goal) {
                        todo.push(Work::Select(Goal {
                            term: goal,
                            family,
                            locals,
                            depth,
                            next: 0,
                            probe: Probe::Fresh,
                        }));
                    } else {
                        search.unresolved = true;
                        break;
                    }
                }
                Work::Select(mut goal) => {
                    let d = goal.locals.len();
                    let mut chosen = false;
                    while let Some(candidate) = goal.candidate(m.kernel(), heads)? {
                        let retry = goal.retry(m.kernel(), heads, todo.len() + stack.len())?;
                        if retry {
                            m.save()?;
                        }
                        let candidate = (|| {
                            let (head, ty) = match candidate {
                                Candidate::Local(idx, ty) => {
                                    let k = m.kernel();
                                    (k.push(Var(idx)), k.weaken(ty, idx + 1)?)
                                }
                                Candidate::Object(id) => (id, m.kernel().constant_type(id)),
                            };
                            clause(m, head, ty, goal.term, d).map(|ds| ds.map(|ds| (head, ds)))
                        })();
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
                                if retry {
                                    for _ in 0..todo.len() + stack.len() {
                                        m.kernel().tick()?;
                                    }
                                    choices.push((goal.clone(), todo.clone(), stack.clone()));
                                }
                                todo.push(Work::Apply(head, domains.len()));
                                for (i, premise) in domains.into_iter().rev().enumerate() {
                                    todo.push(Work::Goal(
                                        premise,
                                        goal.locals.clone(),
                                        goal.depth + 1 + i,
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
                let [raw] = stack.as_slice() else {
                    return Err("missing LF search result".into());
                };
                match complete(m, heads.source, original, *raw) {
                    Ok(Some((claim, term))) => {
                        // A finished proof still has to replay against the source.
                        // Propagate checker errors, including its independent limit.
                        if let Some(answer) = accept(m.kernel(), claim, term)? {
                            return Ok(Some(answer));
                        }
                        search.unresolved = true;
                    }
                    Ok(None) => (),
                    Err(_) => search.unresolved = true,
                }
            }
        }
        m.kernel().check_budget()?;
        let Some((goal, rest, values)) = choices.pop() else {
            return Ok(None);
        };
        search.forced = None;
        m.reject()?;
        todo = rest;
        stack = values;
        todo.push(Work::Select(goal));
    }
}

fn complete(
    m: &mut Matcher<'_>,
    source: Candidates<'_>,
    original: Id,
    raw: Id,
) -> Result<Option<(Id, Suggestion)>, String> {
    let claim = m.finish(original)?;
    m.kernel().check_closed(claim, TYPE, false)?;
    let term = crate::elab::candidate(
        m.kernel(),
        raw,
        Some(claim),
        Default::default(),
        Some(source.scope),
    )?;
    if m.kernel().check_derivation(term, claim).is_err() {
        m.kernel().check_budget()?;
        return Ok(None);
    }
    let text = crate::synth::display(m.kernel(), raw)?;
    Ok(Some((claim, Suggestion { term, text })))
}

fn solve_family<T>(
    m: &mut Matcher<'_>,
    source: Candidates<'_>,
    goal: Id,
    unresolved: &mut bool,
    mut accept: impl FnMut(&mut Kernel, Id, Suggestion) -> Result<Option<T>, String>,
) -> Result<Option<T>, String> {
    let mut heads = Heads {
        uncertain: false,
        source,
        rest: source.objects.iter(),
        families: HashMap::new(),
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
        let found = m.attempt(|m| resolve(m, &mut heads, goal, &mut pass, &mut accept))?;
        depth = pass.depth;
        if found.is_some() {
            return Ok(found);
        }
        if !pass.truncated || depth == crate::lf::MAX_CHECK_DEPTH {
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

pub fn closed(
    k: &mut Kernel,
    source: Candidates<'_>,
    goal: Id,
) -> Result<Option<Suggestion>, String> {
    let Some(family) = k.rigid_head(goal) else {
        return Ok(None);
    };
    for &id in source.objects {
        if matches!(role(k, id, family)?, Role::Higher | Role::Reduced) {
            return matching(k, |m| {
                solve_family(m, source, goal, &mut false, |_, _, proof| Ok(Some(proof)))
            });
        }
    }
    Ok(None)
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
        } else if matches!(k.node(x), App(..)) {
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
    Answer(String),
    FirstOrder,
    Incomplete,
}

// A missing or incomplete clause still cannot apply across a rigid
// constructor clash. Use the checked declaration IDs on the original
// spines. A per-clause realignment may change the caller's coordinates.
fn excluded(k: &Kernel, program: &Program, q: &Query, args: &[Id], object: Id, family: Id) -> bool {
    if q.plans().is_some() || !q.setup.is_empty() {
        return false;
    }
    let mut ty = k.constant_type(object);
    while let Pi(_, _, body, _) = k.node(ty) {
        ty = body;
    }
    let mut clash = false;
    for &slot in args.iter().rev() {
        let App(head, field) = k.node(ty) else {
            return false;
        };
        if let Term::Call(name, _) = &q.pattern()[slot] {
            if let (Some(a), Some(b)) = (k.rigid_head(field), program.rigid_head(name)) {
                clash |= a != b;
            }
        }
        ty = head;
    }
    clash && ty == family
}

// Use first-order projection for families that have no higher-order
// candidates. Explicit suspensions let its guards rule out blocked arms.
#[derive(Default)]
struct Route {
    active: bool,
    partial: bool,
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
    route.partial = program.incomplete_family(name);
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
                match role(k, id, family)? {
                    Role::Reduced if k.spelling(id).is_some_and(|s| projected.contains(s)) => {
                        continue
                    }
                    Role::Higher | Role::Reduced => route.active = true,
                    Role::Direct => continue,
                    Role::Unknown => {
                        route.partial = true;
                        continue;
                    }
                }
                // A direct query can try this family immediately. Only
                // a partial search or a decoder needs coverage of every arm.
                if !coverage {
                    break 'families;
                }
                // Even excluded arms need a projected family to dispatch.
                if canonical != name || (pending.is_none() && clauses.peek().is_none()) {
                    route.partial = true;
                    break;
                }
                if excluded(k, program, q, args, id, family) {
                    continue;
                }
                let owner = k.spelling(id);
                let seen = pending.get_or_insert_with(HashSet::new);
                if !seen.contains(&owner)
                    && !clauses.by_ref().any(|c| {
                        if !c
                            .head
                            .iter()
                            .chain(&c.body)
                            .any(|&i| matches!(c.nodes[i], Term::Pending))
                        {
                            return false;
                        }
                        let candidate = c.constructor.as_deref();
                        seen.insert(candidate);
                        candidate == owner
                    })
                {
                    route.partial = true;
                    break;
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
    Ok(route(k, program, q, left, true)?.partial)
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
    mut output: Output<'_>,
    left: &mut usize,
) -> Result<Resolution, String> {
    let proof = matches!(output, Output::Proof(_));
    let witness = matches!(output, Output::Witness);
    let Term::Call(name, args) = &q.pattern()[q.root] else {
        return Ok(Resolution::FirstOrder);
    };
    let skip = q.all || !q.setup.is_empty();
    let route = route(k, program, q, left, skip)?;
    if *left == 0 {
        return if proof {
            Err("certificate search budget exhausted".into())
        } else {
            Ok(Resolution::Answer("budget_exhausted\n".into()))
        };
    }
    if !route.active && !route.partial {
        return Ok(Resolution::FirstOrder);
    }
    let mut hidden = false;
    let mut incomplete = !route.active || skip;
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
                solve_family(
                    m,
                    Candidates {
                        objects,
                        scope: &program.scope,
                    },
                    goal,
                    &mut incomplete,
                    |k, original, proposal| {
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
                                graph.record_resolved(k, q, &text, original)?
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
                    },
                )
            })?;
            Ok(candidate.unwrap_or_default())
        })?
    };
    incomplete |= route.partial;
    let (name, arity) = program.canonical(name, args.len());
    if result.is_empty()
        && !program
            .clauses
            .iter()
            .any(|c| program.admits(name, arity, c))
    {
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
        || incomplete && (route.partial || !skip && needs_resolution(k, program, q, left)?)
    {
        Resolution::Incomplete
    } else {
        Resolution::FirstOrder
    })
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
fn projected_coverage_tracks_owners_across_buckets_and_retries() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let mut parser = crate::discovery::parser(
        "p : nat -> type\n\
        q : nat -> type\n\
        early : (nat -o nat) -> p 0\n\
        ok : p 1\n\
        unrelated : (nat -o nat) -> q 0\n\
        late : (nat -o nat) -> p 2\n\
        %query all p 1",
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
            {last}\n%query p 1"
        ))?;
        parser.run(&mut k, false)?;
        let program = parser.into_program().0;
        let q = &program.queries[0];
        let direct = route(&mut k, &program, q, &mut 10_000, false)?;
        assert!(direct.active && !direct.partial);
        assert!(needs_resolution(&mut k, &program, q, &mut 10_000)?);
    }
    Ok(())
}
