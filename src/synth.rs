//! Bounded, type-directed synthesis over a document's object declarations.
//! All candidates are ordinary LF syntax, checked by the same elaborator and
//! kernel as handwritten definitions. Failure is inconclusive.
use crate::decoder::{Decoder, Walk};
use crate::elab::{Argument, Hypotheses, Premise};
use crate::lf::{Binder, Id, Kernel, Node::*, Residual, TYPE};
use crate::lf_parse::Candidates;
use crate::number::Pool;
use crate::usage::Qty;
use std::rc::Rc;
mod witness;

pub struct Suggestion {
    pub term: Id,
    pub text: String,
}

// At top level limit=0 requires the empty residual. A premise can
// return outer resources, but must discharge every variable it binds.
#[derive(Clone, Default)]
struct Request {
    limit: usize,
    skip: Vec<Residual>,
    exact: Option<Residual>,
}
impl Request {
    fn accepts(&self, rest: &Residual) -> bool {
        rest.only_before(self.limit)
            && !self.skip.contains(rest)
            && self.exact.as_ref().is_none_or(|r| r == rest)
    }
}

fn label(k: &Kernel, names: &[String], mut t: Id) -> String {
    while let App(f, _) = k.node(t) {
        t = f;
    }
    match k.node(t) {
        Var(i) => names[names.len() - 1 - i].clone(),
        Const => k.spelling(t).unwrap().to_string(),
        Proj(left, _) => if left { "fst" } else { "snd" }.to_string(),
        _ => String::new(),
    }
}

enum Evidence {
    Ready(&'static str, Id),
    Inject(bool, Id),
    Counter(Qty, Id, Id),
    Cases(usize, Id, Id),
    Unpack(usize, Id),
}
impl Evidence {
    fn label(&self) -> &'static str {
        match self {
            Self::Ready(name, _) => name,
            Self::Inject(true, _) => "inl",
            Self::Inject(false, _) => "inr",
            Self::Counter(..) => "counter",
            Self::Cases(..) => "cases",
            Self::Unpack(..) => "unpack",
        }
    }
}

// A plan owns its residual and shares the uninstantiated telescope
// across alternatives. Both proof and witness routing advance this cursor.
#[derive(Clone)]
struct Plan {
    head: Id,
    needs: Rc<[Premise]>,
    next: usize,
    available: Vec<Qty>,
    depth: Option<usize>,
}

impl Plan {
    fn new(head: Id, needs: Vec<Premise>, available: Vec<Qty>, depth: Option<usize>) -> Self {
        Self {
            head,
            needs: needs.into(),
            next: 0,
            available,
            depth,
        }
    }

    fn current(&self) -> Option<Premise> {
        self.needs.get(self.next).copied()
    }

    // Earlier linear premises can leave resources for later ones. The
    // final one must satisfy the parent's own residual constraints.
    fn request(&self, grade: Qty, parent: &Request) -> (Request, bool) {
        if grade != Qty::One {
            (Request::default(), false)
        } else if self.needs[self.next + 1..]
            .iter()
            .any(|p| p.grade == Qty::One)
        {
            (
                Request {
                    limit: self.available.len(),
                    ..Request::default()
                },
                true,
            )
        } else {
            (parent.clone(), false)
        }
    }
}

#[derive(Clone)]
struct Local {
    given: bool,
    grade: Qty,
    domain: Id,
    name: String,
}

// Only an ordinary arrow premise may merge equal residuals. A witness
// carries the actual term to its continuation, including under binders.
#[derive(Clone)]
struct WitnessGoal {
    ty: Id,
    grades: Vec<Qty>,
    depth: usize,
    live: bool,
    request: Request,
}

impl WitnessGoal {
    fn new(q: Qty, ty: Id, available: &[Qty], depth: usize) -> Self {
        let mut grades = available.to_vec();
        for grade in &mut grades {
            if q == Qty::Zero {
                *grade = Qty::Many;
            } else if q == Qty::Many && *grade == Qty::One {
                *grade = Qty::Zero;
            }
        }
        Self {
            ty,
            grades,
            depth,
            live: q != Qty::Zero,
            request: Request {
                limit: available.len(),
                ..Request::default()
            },
        }
    }

    fn argument(&self, plan: &Plan, need: Premise) -> Self {
        let grade = if self.live { need.grade } else { Qty::Zero };
        let mut arg = Self::new(grade, need.domain, &plan.available, plan.depth.unwrap_or(0));
        arg.request = plan.request(grade, &self.request).0;
        arg
    }
}

enum Intro {
    Lambda(Local, Id),
    Pair(Id, Id),
}

impl Intro {
    fn label(&self) -> &'static str {
        match self {
            Self::Lambda(..) => "lambda-intro",
            Self::Pair(..) => "pair-intro",
        }
    }
}

#[derive(Clone, Copy)]
enum Target<'a> {
    Proof(Id),
    Witness(&'a WitnessGoal),
}

impl Target<'_> {
    fn live(self) -> bool {
        match self {
            Self::Proof(_) => true,
            Self::Witness(w) => w.live,
        }
    }

    fn probe(self, s: &mut Search<'_>, term: Id) -> Result<Option<Residual>, String> {
        let (ty, grades) = match self {
            Self::Proof(ty) => (ty, None),
            Self::Witness(w) => (w.ty, Some(w.grades.as_slice())),
        };
        let Some((_, rest)) = s.probe(term, Some(ty), grades, self.live())? else {
            return Ok(None);
        };
        let request = match self {
            Self::Proof(_) => &s.request,
            Self::Witness(w) => &w.request,
        };
        Ok(request.accepts(&rest).then_some(rest))
    }
}

struct Search<'a> {
    address: Option<(&'a mut Decoder, &'a mut Pool)>,
    request: Request,
    k: &'a mut Kernel,
    source: Candidates<'a>,
    domains: Vec<Id>,
    givens: Vec<usize>,
    grades: Vec<Qty>,
    names: Vec<String>,
    trace: Option<String>,
    blocked: bool,
}

pub fn search(k: &mut Kernel, source: Candidates<'_>, ty: Id) -> Result<Suggestion, String> {
    let mut s = Search {
        address: None,
        request: Request::default(),
        k,
        source,
        blocked: false,
        trace: None,
        domains: Vec::new(),
        givens: Vec::new(),
        grades: Vec::new(),
        names: Vec::new(),
    };
    if let Some(answer) = crate::relational::closed(s.k, source, ty)? {
        return Ok(answer);
    }
    let Some(raw) = s.solve(ty, true, true, 4)? else {
        return Err("unresolved: no inhabitant found within the synthesis bound".to_string());
    };
    let text = s.display(raw)?;
    let term = s.elaborate(raw, ty)?;
    s.k.check_closed(term, ty, true)?;
    Ok(Suggestion { term, text })
}

// A deterministic path interpreter. A choice commits to one rule before
// any of its premises are solved. The scheduler can revisit other choices
// by supplying a different prefix, never by restoring a spent hypothesis.
pub fn walk(
    k: &mut Kernel,
    source: Candidates<'_>,
    ty: Id,
    name: &str,
    mode: &Walk,
    budget: usize,
    proof: bool,
) -> Result<String, String> {
    let mut pool = Pool::new();
    let header = format!("{} = ", name);
    let result = crate::decoder::explore(
        mode,
        &mut pool,
        budget,
        !proof && matches!(mode.mode, crate::decoder::Mode::Tree(_)),
        proof.then_some(header.as_str()),
        |d, p, left| {
            k.trial(left, |k| {
                let mut s = Search {
                    address: Some((d, p)),
                    request: Request::default(),
                    k,
                    source,
                    domains: Vec::new(),
                    givens: Vec::new(),
                    grades: Vec::new(),
                    names: Vec::new(),
                    blocked: false,
                    trace: None,
                };
                let Some(raw) = s.solve(ty, true, true, 4)? else {
                    return Ok(if s.blocked {
                        "unresolved\n"
                    } else {
                        "no_answer\n"
                    }
                    .to_string());
                };
                let term = s.elaborate(raw, ty)?;
                s.k.check_closed(term, ty, true)?;
                Ok(format!("{}{}\n", header, s.display(raw)?))
            })
        },
    )?;
    if proof && !result.starts_with(&header) {
        return Err(result.trim().to_string());
    }
    Ok(result)
}

pub fn short_trace(k: &mut Kernel, source: Candidates<'_>, ty: Id) -> Result<String, String> {
    let mut s = Search {
        address: None,
        request: Request::default(),
        k,
        source,
        domains: Vec::new(),
        givens: Vec::new(),
        grades: Vec::new(),
        names: Vec::new(),
        blocked: false,
        trace: Some(String::new()),
    };
    let raw = s
        .solve(ty, true, false, 0)?
        .ok_or("no winner in short synthesis".to_string())?;
    let term = s.elaborate(raw, ty)?;
    s.k.check_closed(term, ty, true)?;
    Ok(s.trace.unwrap())
}

pub fn display(k: &mut Kernel, t: Id) -> Result<String, String> {
    Search {
        address: None,
        request: Request::default(),
        k,
        source: Candidates {
            objects: &[],
            scope: &Default::default(),
        },
        blocked: false,
        trace: None,
        names: Vec::new(),
        domains: Vec::new(),
        givens: Vec::new(),
        grades: Vec::new(),
    }
    .display(t)
}

impl Search<'_> {
    fn probe(
        &mut self,
        raw: Id,
        expected: Option<Id>,
        grades: Option<&[Qty]>,
        live: bool,
    ) -> Result<Option<(Id, Residual)>, String> {
        self.k.probe_in(
            raw,
            expected,
            Hypotheses {
                domains: &self.domains,
                givens: &self.givens,
            },
            grades.unwrap_or(&self.grades),
            live,
            Some(self.source.scope),
        )
    }

    fn elaborate(&mut self, raw: Id, expected: Id) -> Result<Id, String> {
        crate::elab::candidate(
            self.k,
            raw,
            Some(expected),
            Hypotheses {
                domains: &self.domains,
                givens: &self.givens,
            },
            Some(self.source.scope),
        )
    }

    fn display(&mut self, t: Id) -> Result<String, String> {
        Ok(match self.k.node(t) {
            Lam(..) => {
                let start = self.names.len();
                let mut body = t;
                while let Lam(i, b) = self.k.node(body) {
                    // Moving a witness under fresh evidence binders can
                    // bring two independently chosen names into scope.
                    let name = self.fresh(self.k.binder_name(i));
                    self.names.push(name);
                    body = b;
                }
                let args = self.names[start..].join(" ");
                let rhs = self.display(body);
                self.names.truncate(start);
                format!("{} => {}", args, rhs?)
            }
            App(f, x) => {
                let h = self.display(f)?;
                let a = self.display(x)?;
                if matches!(self.k.node(x), App(_, _) | Lam(_, _)) {
                    format!("{} ({})", h, a)
                } else {
                    format!("{} {}", h, a)
                }
            }
            Proj(l, x) => format!("{} ({})", if l { "fst" } else { "snd" }, self.display(x)?),
            Inj(l, x) => format!("{} ({})", if l { "inl" } else { "inr" }, self.display(x)?),
            Decide => "decide".to_string(),
            Cut(a, b) => format!("cut ({}) ({})", self.display(a)?, self.display(b)?),
            Unpack(s, h) => format!("unpack ({}) ({})", self.display(s)?, self.display(h)?),
            Counter(a, b) => format!("counter ({}) ({})", self.display(a)?, self.display(b)?),
            Cases(s, l, r) => format!(
                "cases ({}) ({}) ({})",
                self.display(s)?,
                self.display(l)?,
                self.display(r)?
            ),
            Pair(a, b) => format!("<{}, {}>", self.display(a)?, self.display(b)?),
            Var(i) => self.names[self.names.len() - 1 - i].clone(),
            Num(_) | Integer(_) | Const => self.k.render(t, 1),
            _ => return Err("unsupported synthesis output form".to_string()),
        })
    }
    fn fresh(&self, hint: &str) -> String {
        let mut name = hint.to_string();
        while self.names.contains(&name) || self.k.lookup(&name).is_ok() {
            name.push('\'');
        }
        name
    }
    fn introduction(&self, goal: Id) -> Option<Intro> {
        match self.k.node(goal) {
            Pi(grade, domain, body, binder) => {
                let hint = match binder {
                    Binder::Named(i) => self.k.binder_name(i),
                    _ => "x",
                };
                let local = Local {
                    given: grade == Qty::Many && binder == Binder::Implicit && self.k.has_classes(),
                    grade,
                    domain,
                    name: self.fresh(hint),
                };
                Some(Intro::Lambda(local, body))
            }
            With(left, right) => Some(Intro::Pair(left, right)),
            _ => None,
        }
    }

    fn enter(&mut self, local: &Local) {
        if local.given {
            self.givens.push(self.domains.len());
        }
        self.domains.push(local.domain);
        self.grades.push(local.grade);
        self.names.push(local.name.clone());
    }

    fn leave(&mut self, depth: usize) {
        while self.givens.last().is_some_and(|&i| i >= depth) {
            self.givens.pop();
        }
        self.domains.truncate(depth);
        self.grades.truncate(depth);
        self.names.truncate(depth);
    }

    fn values(k: &mut Kernel, grades: &[Qty], objects: &[Id]) -> Vec<Id> {
        let mut atoms = Vec::new();
        for (j, &q) in grades.iter().rev().enumerate() {
            if q != Qty::Zero {
                atoms.push(k.push(Var(j)));
            }
        }
        atoms.extend_from_slice(objects);
        atoms
    }
    // Projection paths are neutral heads. The checker charges the
    // original hypothesis when one is selected. Introducing alternatives
    // can reuse that hypothesis in each arm with the same residual.
    fn projections(&mut self, atoms: &mut Vec<Id>) -> Result<(), String> {
        let mut pending = Vec::new();
        for &t in atoms.iter() {
            let ty = match self.k.node(t) {
                Var(i) => self.domains[self.domains.len() - 1 - i],
                Const => self.k.constant_type(t),
                _ => continue,
            };
            pending.push((t, ty));
        }
        let mut i = 0;
        while i < pending.len() {
            let (t, ty) = pending[i];
            i += 1;
            let wh = self.k.whnf(ty)?;
            if let With(l, r) = self.k.node(wh) {
                for (side, part) in [(true, l), (false, r)] {
                    let v = self.k.push(Proj(side, t));
                    atoms.push(v);
                    pending.push((v, part));
                }
            }
        }
        Ok(())
    }
    // Try neutral terms by increasing application count. The linear checker
    // prunes candidates before they can be used to fill another goal.
    // The trace is opt-in. Both modes test exactly the same terms in
    // the same order. Zero means that an argument position is absent.
    fn attempt(
        &mut self,
        t: Id,
        goal: Id,
        head: usize,
        x: usize,
        y: usize,
    ) -> Result<bool, String> {
        let ok = Target::Proof(goal).probe(self, t)?.is_some();
        if let Some(log) = &mut self.trace {
            log.push_str(&format!("{} {} {} {}\n", head + 1, x, y, usize::from(ok)));
        }
        Ok(ok)
    }
    // Discard impossible indexed-tactic spines before enumerating all
    // argument tuples. Instantiation can expose a product under a stuck
    // head, so only rigid heads and known product grades may rule one out.
    fn possible(&mut self, head: Id, mut arity: usize, goal: Id) -> Result<bool, String> {
        let mut ty = match self.k.node(head) {
            Var(i) => self.domains[self.domains.len() - 1 - i],
            Const => self.k.constant_type(head),
            _ => return Ok(true),
        };
        let want = self.k.node(goal);
        loop {
            ty = self.k.whnf(ty)?;
            match self.k.node(ty) {
                Pi(_, _, b, Binder::Implicit)
                    if arity != 0 || !matches!(want, Pi(_, _, _, Binder::Implicit)) =>
                {
                    ty = b
                }
                Pi(_, _, b, _) if arity > 0 => {
                    arity -= 1;
                    ty = b;
                }
                Pi(q, _, _, _) => return Ok(matches!(want,Pi(r,_,_,_) if r==q)),
                _ => {
                    let Some(c) = self.k.rigid_head(ty) else {
                        return Ok(true);
                    };
                    return Ok(arity == 0
                        && !matches!(want, Pi(..))
                        && self.k.rigid_head(goal).is_none_or(|d| d == c));
                }
            }
        }
    }
    fn short(&mut self, goal: Id, atoms: &[Id]) -> Result<Option<Id>, String> {
        // Generate one spine at a time. A wide document must be able to
        // exhaust its fuel before materializing the whole Cartesian product.
        let mut hits = Vec::new();
        for size in 0..=2 {
            for (h, &head) in atoms.iter().enumerate() {
                if self.address.is_some() && !self.possible(head, size, goal)? {
                    continue;
                }
                if size == 0 {
                    if self.attempt(head, goal, h, 0, 0)? {
                        if self.address.is_none() {
                            return Ok(Some(head));
                        }
                        hits.push(head);
                    }
                    continue;
                }
                for (i, &x) in atoms.iter().enumerate() {
                    let f = self.k.push(App(head, x));
                    if size == 1 {
                        if self.attempt(f, goal, h, i + 1, 0)? {
                            if self.address.is_none() {
                                return Ok(Some(f));
                            }
                            hits.push(f);
                        }
                    } else {
                        for (j, &y) in atoms.iter().enumerate() {
                            let t = self.k.push(App(f, y));
                            if self.attempt(t, goal, h, i + 1, j + 1)? {
                                if self.address.is_none() {
                                    return Ok(Some(t));
                                }
                                hits.push(t);
                            }
                        }
                    }
                }
            }
            // The indexed-eliminator tactic uses shortest spines. Decode
            // ties in the same order as ordinary short search.
            if !hits.is_empty() {
                let (decoder, pool) = self.address.as_mut().unwrap();
                return Ok(decoder
                    .select(hits.len(), pool, |i, _| label(self.k, &self.names, hits[i]))
                    .map(|i| hits[i]));
            }
        }
        Ok(None)
    }
    fn solve(
        &mut self,
        ty: Id,
        intro: bool,
        elim: bool,
        depth: usize,
    ) -> Result<Option<Id>, String> {
        // Try the cut rule for void before introducing its erased parameter.
        let goal = if ty == self.k.void() {
            ty
        } else {
            self.k.whnf(ty)?
        };
        let mut atoms = Self::values(self.k, &self.grades, self.source.objects);
        if self.trace.is_none() && (!intro || !matches!(self.k.node(goal), Pi(..))) {
            self.projections(&mut atoms)?;
        }
        if !intro {
            if let Some(t) = self.short(goal, &atoms)? {
                return Ok(Some(t));
            }
            if self.address.as_ref().is_some_and(|(d, _)| d.pending != 0) {
                return Ok(None);
            }
        }
        let introduction = self.introduction(goal);
        if let Some(Intro::Lambda(local, body)) = introduction {
            let level = self.domains.len();
            self.enter(&local);
            let r = self.solve(body, intro, elim, depth);
            self.leave(level);
            return Ok(r?.map(|t| self.k.lambda(local.name, t)));
        }
        let mut evidence = if intro && self.trace.is_none() {
            self.evidence(goal, &atoms, depth)?
        } else {
            Vec::new()
        };
        if self.address.is_some() && intro {
            let mut choices = self.plans(Target::Proof(goal), &atoms, depth)?;
            if elim {
                self.eliminate(goal, &mut choices)?;
            }
            let Some(i) = self.select(&choices, &evidence, introduction.as_ref()) else {
                return Ok(None);
            };
            if i < choices.len() {
                return self.apply(choices.swap_remove(i), goal);
            }
            if i < choices.len() + evidence.len() {
                return self.construct(evidence.swap_remove(i - choices.len()), goal, depth);
            }
        }
        if let Some(Intro::Pair(a, b)) = introduction {
            let original = self.request.clone();
            loop {
                let Some(left) = self.solve(a, true, elim, depth)? else {
                    break;
                };
                let Some((_, rest)) = self.probe(left, Some(a), None, true)? else {
                    break;
                };
                self.request.exact = Some(rest.clone());
                let right = self.solve(b, true, elim, depth)?;
                self.request.exact = original.exact.clone();
                if let Some(r) = right {
                    self.request = original;
                    return Ok(Some(self.k.push(Pair(left, r))));
                }
                if self.address.is_some() || original.limit == 0 || original.exact.is_some() {
                    break;
                }
                self.request.skip.push(rest);
            }
            self.request = original;
            if self.address.is_some() {
                return Ok(None);
            }
        }
        if intro {
            if let Some(t) = self.short(goal, &atoms)? {
                return Ok(Some(t));
            }
        }
        if self.trace.is_some() {
            return Ok(None);
        }
        for rule in evidence {
            if let Some(t) = self.construct(rule, goal, depth)? {
                return Ok(Some(t));
            }
        }
        if elim {
            if let Some(t) = self.eliminate(goal, &mut Vec::new())? {
                return Ok(Some(t));
            }
        }
        for &head in &atoms {
            if let Some(plan) = self.plan(Target::Proof(goal), head, depth)? {
                if let Some(t) = self.apply(plan, goal)? {
                    return Ok(Some(t));
                }
            }
        }
        Ok(None)
    }

    // Choose the rule first, then its premises. A forced rule consumes
    // no bits. An ordinary proof may also offer evidence constructors.
    fn select(
        &mut self,
        plans: &[Plan],
        evidence: &[Evidence],
        intro: Option<&Intro>,
    ) -> Option<usize> {
        let count = plans.len() + evidence.len() + usize::from(intro.is_some());
        if count == 0 {
            return None;
        }
        let (decoder, pool) = self.address.as_mut()?;
        decoder.select(count, pool, |i, _| {
            if let Some(plan) = plans.get(i) {
                return label(self.k, &self.names, plan.head);
            }
            if let Some(rule) = evidence.get(i - plans.len()) {
                return rule.label().to_string();
            }
            intro.unwrap().label().to_string()
        })
    }

    // Forced arguments never introduce decoder choices. Only a live
    // linear argument changes the residual before the next premise.
    fn fixed(&mut self, plan: &mut Plan, live: bool) -> Result<bool, String> {
        while let Some(Premise {
            grade,
            domain,
            argument: Argument::Fixed(arg),
        }) = plan.current()
        {
            self.k.tick()?;
            // A fixed value can still lack a visible spelling. Leave it
            // to witness enumeration. The complete application must check
            // against the original goal, including any fixed arguments.
            if !self.source.visible(self.k, arg)? {
                self.blocked = true;
                break;
            }
            if live && grade == Qty::One {
                let Some((_, rest)) = self.probe(arg, Some(domain), Some(&plan.available), true)?
                else {
                    return Ok(false);
                };
                rest.restrict(&mut plan.available);
            }
            plan.head = self.k.push(App(plan.head, arg));
            plan.next += 1;
        }
        Ok(true)
    }

    // Enter one checked premise. Both ordinary routing and observable
    // witnesses substitute at the original lexical depth.
    fn supply(&mut self, plan: &mut Plan, arg: Id, rest: &Residual) -> Result<(), String> {
        let need = plan.needs[plan.next];
        if need.grade == Qty::One {
            rest.restrict(&mut plan.available);
        }
        plan.next += 1;
        if let Argument::Choose(marker) = need.argument {
            let witness = self.elaborate(arg, need.domain)?;
            let tail = crate::elab::instantiate(
                self.k,
                &self.domains,
                marker,
                witness,
                &plan.needs[plan.next..],
            )?;
            plan.needs = tail.into();
            plan.next = 0;
        }
        plan.head = self.k.push(App(plan.head, arg));
        Ok(())
    }

    // Evidence rules operate on positive proof objects. A failed proof
    // search never supplies the negative evidence needed by a cut.
    fn evidence(&mut self, goal: Id, atoms: &[Id], depth: usize) -> Result<Vec<Evidence>, String> {
        let mut rules = Vec::new();
        if matches!(self.k.node(goal), App(..) | Not(..) | With(..)) {
            let t = self.k.push(Decide);
            if Target::Proof(goal).probe(self, t)?.is_some() {
                rules.push(Evidence::Ready("decide", t));
            }
        }
        if goal == self.k.void() {
            for &x in atoms {
                for &y in atoms {
                    let t = self.k.push(Cut(x, y));
                    if Target::Proof(goal).probe(self, t)?.is_some() {
                        rules.push(Evidence::Ready("cut", t));
                    }
                }
            }
        }
        if depth == 0 {
            return Ok(rules);
        }
        if let Not(a) = self.k.node(goal) {
            let v = self.k.whnf(a)?;
            match self.k.node(v) {
                With(l, r) => {
                    rules.push(Evidence::Inject(true, self.k.push(Not(l))));
                    rules.push(Evidence::Inject(false, self.k.push(Not(r))));
                }
                Pi(q, dom, cod, _) => rules.push(Evidence::Counter(q, dom, cod)),
                _ => (),
            }
        }
        for i in 0..self.domains.len() {
            if self.grades[i] != Qty::One {
                continue;
            }
            let ty = self.k.whnf(self.domains[i])?;
            if let Not(a) = self.k.node(ty) {
                let v = self.k.whnf(a)?;
                if let With(l, r) = self.k.node(v) {
                    let by = self.domains.len() - i;
                    let l = self.k.weaken(l, by)?;
                    let r = self.k.weaken(r, by)?;
                    let left = self.k.push(Not(l));
                    let right = self.k.push(Not(r));
                    rules.push(Evidence::Cases(i, left, right));
                } else if matches!(self.k.node(v), Pi(..)) {
                    let ty = self.k.weaken(ty, self.domains.len() - i)?;
                    let handler = self.k.unpack_handler(ty, goal)?;
                    rules.push(Evidence::Unpack(i, handler));
                }
            }
        }
        Ok(rules)
    }

    fn construct(&mut self, rule: Evidence, goal: Id, depth: usize) -> Result<Option<Id>, String> {
        let term = match rule {
            Evidence::Ready(_, t) => return Ok(Some(t)),
            Evidence::Inject(left, side) => {
                let Some(arg) = self.solve(side, true, false, depth - 1)? else {
                    return Ok(None);
                };
                self.k.push(Inj(left, arg))
            }
            Evidence::Counter(q, dom, cod) => {
                let original = self.grades.clone();
                return self.witnesses(
                    WitnessGoal::new(q, dom, &original, depth - 1),
                    |s, arg, rest| {
                        let v = s.elaborate(arg, dom)?;
                        let instance = s.k.subst(cod, v)?;
                        let target = s.k.push(Not(instance));
                        if q == Qty::One {
                            rest.restrict(&mut s.grades);
                        }
                        let neg = s.solve(target, true, false, depth - 1);
                        s.grades = original.clone();
                        if let Some(n) = neg? {
                            let t = s.k.push(Counter(arg, n));
                            return Ok(Target::Proof(goal).probe(s, t)?.map(|_| t));
                        }
                        Ok(None)
                    },
                );
            }
            Evidence::Unpack(level, ty) => {
                let x = self.k.push(Var(self.grades.len() - 1 - level));
                self.grades[level] = Qty::Zero;
                let found = self.solve(ty, true, false, depth - 1);
                self.grades[level] = Qty::One;
                let Some(h) = found? else { return Ok(None) };
                self.k.push(Unpack(x, h))
            }
            Evidence::Cases(level, l, r) => {
                // The scrutinee is consumed before the two handlers see
                // the remaining resources. Reuse the additive pair rule.
                let x = self.k.push(Var(self.grades.len() - 1 - level));
                let left = self.k.arrow(l, goal)?;
                let right = self.k.arrow(r, goal)?;
                let ty = self.k.push(With(left, right));
                self.grades[level] = Qty::Zero;
                let handlers = self.solve(ty, true, false, depth - 1);
                self.grades[level] = Qty::One;
                let Some(h) = handlers? else { return Ok(None) };
                let (l, r) = match self.k.node(h) {
                    Pair(a, b) => (a, b),
                    _ => (self.k.push(Proj(true, h)), self.k.push(Proj(false, h))),
                };
                self.k.push(Cases(x, l, r))
            }
        };
        Ok(Target::Proof(goal).probe(self, term)?.map(|_| term))
    }

    // Decode a single neutral head before solving its premises. This
    // avoids materializing combinations of arguments just to count them.
    fn plans(
        &mut self,
        target: Target<'_>,
        atoms: &[Id],
        depth: usize,
    ) -> Result<Vec<Plan>, String> {
        let mut choices = Vec::new();
        for &head in atoms {
            if target.probe(self, head)?.is_some() {
                choices.push(Plan::new(head, Vec::new(), Vec::new(), None));
            }
        }
        for &head in atoms {
            if let Some(plan) = self.plan(target, head, depth)? {
                choices.push(plan);
            }
        }
        Ok(choices)
    }

    // A matched head consumes its own resources before exposing any arguments.
    fn plan(&mut self, target: Target<'_>, head: Id, depth: usize) -> Result<Option<Plan>, String> {
        if depth == 0 {
            return Ok(None);
        }
        self.k.tick()?;
        let d = self.domains.len();
        let (goal, mut available, limit) = match target {
            Target::Proof(ty) => (ty, self.grades.clone(), self.request.limit),
            Target::Witness(w) => (w.ty, w.grades.clone(), w.request.limit),
        };
        let ty = match self.k.node(head) {
            Var(i) => {
                if available[d - 1 - i] == Qty::One {
                    available[d - 1 - i] = Qty::Zero;
                }
                self.k.weaken(self.domains[d - 1 - i], i + 1)?
            }
            Const => self.k.constant_type(head),
            Proj(..) => {
                let Some((ty, rest)) = self.probe(head, None, Some(&available), target.live())?
                else {
                    return Ok(None);
                };
                rest.restrict(&mut available);
                ty
            }
            _ => return Ok(None),
        };
        // Decoded paths retain their original alternatives and charges.
        let scope = self.address.is_none().then_some(self.source.scope);
        let needs = crate::elab::premises(
            self.k,
            head,
            ty,
            goal,
            Hypotheses {
                domains: &self.domains,
                givens: &self.givens,
            },
            scope,
        );
        self.k.check_budget()?;
        let Ok(needs) = needs else { return Ok(None) };
        if !needs.iter().any(|p| p.grade == Qty::One) && available[limit..].contains(&Qty::One) {
            return Ok(None);
        }
        Ok(Some(Plan::new(head, needs, available, Some(depth - 1))))
    }

    // For an ordinary arrow premise the continuation can observe only
    // the residual. Under a dependent choice the entire term is observed.
    fn apply(&mut self, mut plan: Plan, goal: Id) -> Result<Option<Id>, String> {
        loop {
            self.k.tick()?;
            if !self.fixed(&mut plan, true)? {
                return Ok(None);
            }
            let Some(need) = plan.current() else {
                return Ok(Target::Proof(goal)
                    .probe(self, plan.head)?
                    .map(|_| plan.head));
            };
            let depth = plan.depth;
            if matches!(need.argument, Argument::Choose(_) | Argument::Fixed(_)) {
                let witness =
                    WitnessGoal::new(need.grade, need.domain, &plan.available, depth.unwrap_or(0));
                return self.witnesses(witness, |s, arg, rest| {
                    let mut next = plan.clone();
                    s.supply(&mut next, arg, &rest)?;
                    s.apply(next, goal)
                });
            }
            let (mut request, later) = plan.request(need.grade, &self.request);
            let mut local = plan.available.clone();
            if need.grade != Qty::One {
                for grade in &mut local {
                    if *grade == Qty::One {
                        *grade = Qty::Zero;
                    }
                }
            }
            let retry = self.address.is_none() && later && local.contains(&Qty::One);
            loop {
                let outer = std::mem::replace(&mut self.request, request);
                let saved = std::mem::replace(&mut self.grades, local.clone());
                let found = self.solve(need.domain, depth.is_some(), false, depth.unwrap_or(0));
                self.grades = saved;
                request = std::mem::replace(&mut self.request, outer);
                let Some(arg) = found? else { return Ok(None) };
                let Some((_, rest)) = self.probe(arg, Some(need.domain), Some(&local), true)?
                else {
                    return Ok(None);
                };
                if !retry {
                    self.supply(&mut plan, arg, &rest)?;
                    break;
                }
                let mut next = plan.clone();
                self.supply(&mut next, arg, &rest)?;
                if let Some(proof) = self.apply(next, goal)? {
                    return Ok(Some(proof));
                }
                request.skip.push(rest);
            }
        }
    }

    // Abstract one local index from a first-order result type. If a dependent
    // eliminator consumes the input, try using this family as its motive.
    fn abstract_index(&mut self, t: Id, index: usize) -> Option<Id> {
        let node = match self.k.node(t) {
            Var(i) => Var(if i == index { 0 } else { i + 1 }),
            App(f, x) => App(
                self.abstract_index(f, index)?,
                self.abstract_index(x, index)?,
            ),
            Const | Num(_) | Integer(_) => return Some(t),
            _ => return None,
        };
        Some(self.k.push(node))
    }
    fn eliminate(&mut self, goal: Id, choices: &mut Vec<Plan>) -> Result<Option<Id>, String> {
        let d = self.domains.len();
        for i in 0..d {
            if self.grades[d - 1 - i] != Qty::One {
                continue;
            }
            let x = self.k.push(Var(i));
            for &f in self.source.objects {
                let fx = self.k.push(App(f, x));
                let Some((ty, _)) = self.probe(fx, None, None, true)? else {
                    continue;
                };
                let wh = self.k.whnf(ty)?;
                let Pi(Qty::Zero, kind, _, _) = self.k.node(wh) else {
                    continue;
                };
                let kt = self.k.whnf(kind)?;
                let Pi(_, index_type, TYPE, _) = self.k.node(kt) else {
                    continue;
                };
                for j in 0..d {
                    let domain = self.k.weaken(self.domains[d - 1 - j], j + 1)?;
                    if !self.k.equal_at(domain, index_type, d)? {
                        continue;
                    }
                    let Some(body) = self.abstract_index(goal, j) else {
                        continue;
                    };
                    if !self.source.visible(self.k, body)? {
                        self.blocked = true;
                        continue;
                    }
                    let hint = self.fresh("i");
                    let motive = self.k.lambda(hint, body);
                    let call = self.k.push(App(fx, motive));
                    let Some((rest, residual)) = self.probe(call, None, None, true)? else {
                        continue;
                    };
                    let mut available = self.grades.clone();
                    residual.restrict(&mut available);
                    if let Some(t) = self.premises(call, rest, goal, available, choices)? {
                        return Ok(Some(t));
                    }
                }
            }
        }
        Ok(None)
    }
    fn premises(
        &mut self,
        f: Id,
        mut ty: Id,
        goal: Id,
        available: Vec<Qty>,
        choices: &mut Vec<Plan>,
    ) -> Result<Option<Id>, String> {
        let mut subgoals = Vec::new();
        loop {
            let t = self.k.whnf(ty)?;
            let Pi(q, dom, cod, Binder::Arrow) = self.k.node(t) else {
                if !self.k.equal_at(t, goal, self.domains.len())? {
                    return Ok(None);
                }
                break;
            };
            subgoals.push(Premise {
                grade: q,
                domain: dom,
                argument: Argument::Search,
            });
            // Arrow codomains cannot mention their anonymous binder.
            ty = self.k.subst(cod, TYPE)?;
        }
        let plan = Plan::new(f, subgoals, available, None);
        if self.address.is_some() {
            choices.push(plan);
            return Ok(None);
        }
        self.apply(plan, goal)
    }
}

// Intern the finite simple-type algebra without testing any candidates.
// Only matching type IDs and usage annotations matter in this fragment.
fn type_id(k: &Kernel, t: Id, types: &mut Vec<String>, term: bool) -> Result<usize, String> {
    let key = match k.node(t) {
        Const if k.constant_type(t) == TYPE => format!("sort {}", k.spelling(t).unwrap()),
        Pi(q, a, b, Binder::Arrow | Binder::Named(_)) if q != Qty::Zero => {
            let x = type_id(k, a, types, term)?;
            let y = type_id(k, b, types, term)?;
            format!("arrow {} {} {}", if q == Qty::One { 1 } else { 2 }, x, y)
        }
        With(a, b) if term => {
            let x = type_id(k, a, types, term)?;
            let y = type_id(k, b, types, term)?;
            format!("with {} {}", x, y)
        }
        _ => return Err(
            "search AIR requires simple explicit linear or unrestricted arrows over atomic types"
                .to_string(),
        ),
    };
    if let Some(i) = types.iter().position(|s| *s == key) {
        return Ok(i + 1);
    }
    types.push(key);
    Ok(types.len())
}
pub fn statement(
    k: &mut Kernel,
    objects: &[Id],
    name: &str,
    mut goal: Id,
    term: bool,
) -> Result<String, String> {
    let mut types = Vec::new();
    let mut entries = Vec::new();
    let mut linear = 0;
    for &o in objects {
        let ty = type_id(k, k.constant_type(o), &mut types, term)?;
        entries.push(format!("object {} {}", k.spelling(o).unwrap(), ty));
    }
    let mut names = Vec::new();
    while let Pi(q, a, b, vis) = k.node(goal) {
        if q == Qty::Zero || vis == Binder::Implicit {
            return Err("search AIR requires explicit runtime parameters".to_string());
        }
        if q == Qty::One {
            linear += 1;
        }
        let ty = type_id(k, a, &mut types, term)?;
        let mut x = if let Binder::Named(i) = vis {
            k.binder_name(i).to_string()
        } else {
            "x".to_string()
        };
        while names.contains(&x) || k.lookup(&x).is_ok() {
            x.push('\'');
        }
        entries.push(format!(
            "arg {} {} {}",
            x,
            if q == Qty::One { 1 } else { 2 },
            ty
        ));
        names.push(x);
        goal = b;
    }
    let ty = type_id(k, goal, &mut types, term)?;
    if entries.is_empty() || entries.len() > 48 || types.len() > 1024 {
        return Err("search AIR requires 1 to 48 candidates and at most 1024 types".to_string());
    }
    if term {
        // Mirror the independent verifier's width bound before exporting.
        let arrows = types.iter().filter(|t| t.starts_with("arrow ")).count();
        let pairs = types.iter().filter(|t| t.starts_with("with ")).count();
        let stride = if pairs == 0 { 1 } else { 12 };
        if 25 + entries.len() + arrows + 3 * pairs + stride * linear >= 255 {
            return Err("term signature exceeds trace capacity".to_string());
        }
    }
    Ok(format!(
        "NO-SEARCH-1\n{}\n{}\ngoal {} {}\n",
        types.join("\n"),
        entries.join("\n"),
        name,
        ty
    ))
}

// A certificate for inhabitation carries no enumeration history. Visit the
// argument before the function so f (g (h x)) takes two stack entries.
pub fn instructions(
    k: &Kernel,
    objects: &[Id],
    mut goal: Id,
    mut term: Id,
) -> Result<String, String> {
    let mut depth = 0;
    while let Pi(_, _, cod, _) = k.node(goal) {
        let Lam(_, body) = k.node(term) else {
            return Err("term AIR expects explicit leading lambdas".to_string());
        };
        depth += 1;
        term = body;
        goal = cod;
    }
    let mut stack = vec![(term, false)];
    let mut out = String::new();
    while let Some((t, ready)) = stack.pop() {
        match k.node(t) {
            Var(i) if i < depth => out.push_str(&format!("push {}\n", i + 1)),
            Const => {
                let i = objects
                    .iter()
                    .position(|&o| o == t)
                    .ok_or("unknown witness constant".to_string())?;
                out.push_str(&format!("push {}\n", depth + 1 + i));
            }
            App(_, _) if ready => out.push_str("apply\n"),
            App(f, x) => {
                stack.push((t, true));
                stack.push((f, false));
                stack.push((x, false));
            }
            Pair(_, _) if ready => out.push_str("pair\n"),
            Pair(l, r) => {
                stack.push((t, true));
                stack.push((l, false));
                stack.push((r, false));
            }
            Proj(left, _) if ready => out.push_str(if left { "fst\n" } else { "snd\n" }),
            Proj(_, v) => {
                stack.push((t, true));
                stack.push((v, false));
            }
            _ => {
                return Err(
                    "term AIR expects a body of applications, pairs and projections".to_string(),
                )
            }
        }
    }
    Ok(out)
}

// A linked edit runs one decoded path across all holes. Earlier
// replacements may leave assumptions for the rest of the declaration.
pub fn fill(
    k: &mut Kernel,
    source: Candidates<'_>,
    goal: crate::elab::Goal,
    address: Option<(&mut Decoder, &mut Pool)>,
    partial: bool,
) -> Result<Option<Suggestion>, String> {
    let mut s = Search {
        address,
        request: Request {
            limit: if partial { goal.domains.len() } else { 0 },
            ..Request::default()
        },
        k,
        source,
        blocked: false,
        trace: None,
        domains: goal.domains,
        givens: goal.givens,
        grades: goal.grades,
        names: goal.names,
    };
    match s.solve(goal.ty, true, true, 4)? {
        Some(term) => Ok(Some(Suggestion {
            term,
            text: s.display(term)?,
        })),
        None => Ok(None),
    }
}
