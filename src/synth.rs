//! Bounded, type-directed synthesis over a document's object declarations.
//! All candidates are ordinary LF syntax, checked by the same elaborator and
//! kernel as handwritten definitions. Failure is inconclusive.
use crate::decoder::{Decoder, Walk};
use crate::elab::{Argument, Premise};
use crate::lf::{Binder, Id, Kernel, Node::*, Residual, TYPE};
use crate::number::Pool;
use crate::usage::Qty;
use std::collections::HashSet;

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

#[derive(Clone)]
struct Plan {
    head: Id,
    needs: Vec<Premise>,
    available: Vec<Qty>,
    depth: Option<usize>,
}

// Ordinary premises observe only residuals. A witness is observed as a
// term by its continuation, so all of its arguments are observable too.
#[derive(Clone)]
struct WitnessGoal {
    ty: Id,
    grades: Vec<Qty>,
    depth: usize,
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
        Self { ty, grades, depth }
    }
}

#[derive(Clone)]
struct Frame {
    goal: WitnessGoal,
    plan: Plan,
    next: usize,
}

struct Alternatives {
    branch: Vec<Frame>,
    goal: WitnessGoal,
    plans: Vec<Plan>,
}

#[derive(Clone, Copy)]
enum Target<'a> {
    Proof(Id),
    Witness(&'a WitnessGoal),
}

impl Target<'_> {
    fn probe(self, s: &mut Search<'_>, term: Id) -> Result<Option<Residual>, String> {
        let (ty, grades) = match self {
            Self::Proof(ty) => (ty, &s.grades),
            Self::Witness(w) => (w.ty, &w.grades),
        };
        let Some((_, rest)) = s.k.probe(term, Some(ty), &s.domains, grades)? else {
            return Ok(None);
        };
        Ok((matches!(self, Self::Witness(_)) || s.request.accepts(&rest)).then_some(rest))
    }
}

struct Search<'a> {
    address: Option<(&'a mut Decoder, &'a mut Pool)>,
    request: Request,
    k: &'a mut Kernel,
    objects: &'a [Id],
    domains: Vec<Id>,
    grades: Vec<Qty>,
    names: Vec<String>,
    trace: Option<String>,
}

pub fn search(k: &mut Kernel, objects: &[Id], ty: Id) -> Result<Suggestion, String> {
    let mut s = Search {
        address: None,
        request: Request::default(),
        k,
        objects,
        trace: None,
        domains: Vec::new(),
        grades: Vec::new(),
        names: Vec::new(),
    };
    if let Some(answer) = crate::relational::closed(s.k, objects, ty)? {
        return Ok(answer);
    }
    let Some(raw) = s.solve(ty, true, true, 4)? else {
        return Err("unresolved: no inhabitant found within the synthesis bound".to_string());
    };
    let text = s.display(raw)?;
    let term = crate::elab::elaborate(s.k, &HashSet::new(), raw, Some(ty))?;
    s.k.check_closed(term, ty, true)?;
    Ok(Suggestion { term, text })
}

// A deterministic path interpreter. A choice commits to one rule before
// any of its premises are solved. The scheduler can revisit other choices
// by supplying a different prefix, never by restoring a spent hypothesis.
pub fn walk(
    k: &mut Kernel,
    objects: &[Id],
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
                    objects,
                    domains: Vec::new(),
                    grades: Vec::new(),
                    names: Vec::new(),
                    trace: None,
                };
                let Some(raw) = s.solve(ty, true, true, 4)? else {
                    return Ok("no_answer\n".to_string());
                };
                let term = crate::elab::elaborate(s.k, &HashSet::new(), raw, Some(ty))?;
                s.k.check_closed(term, ty, true)?;
                Ok(format!("{}{}.\n", header, s.display(raw)?))
            })
        },
    )?;
    if proof && !result.starts_with(&header) {
        return Err(result.trim().to_string());
    }
    Ok(result)
}

pub fn short_trace(k: &mut Kernel, objects: &[Id], ty: Id) -> Result<String, String> {
    let mut s = Search {
        address: None,
        request: Request::default(),
        k,
        objects,
        domains: Vec::new(),
        grades: Vec::new(),
        names: Vec::new(),
        trace: Some(String::new()),
    };
    let raw = s
        .solve(ty, true, false, 0)?
        .ok_or("no winner in short synthesis".to_string())?;
    let term = crate::elab::elaborate(s.k, &HashSet::new(), raw, Some(ty))?;
    s.k.check_closed(term, ty, true)?;
    Ok(s.trace.unwrap())
}

pub fn display(k: &mut Kernel, t: Id) -> Result<String, String> {
    Search {
        address: None,
        request: Request::default(),
        k,
        objects: &[],
        trace: None,
        names: Vec::new(),
        domains: Vec::new(),
        grades: Vec::new(),
    }
    .display(t)
}

impl Search<'_> {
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
        let mut atoms = Self::values(self.k, &self.grades, self.objects);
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
        if let Pi(q, dom, body, b) = self.k.node(goal) {
            let hint = match b {
                Binder::Named(i) => self.k.binder_name(i).to_string(),
                _ => "x".to_string(),
            };
            let name = self.fresh(&hint);
            self.domains.push(dom);
            self.grades.push(q);
            self.names.push(name.clone());
            let r = self.solve(body, intro, elim, depth)?;
            self.names.pop();
            self.grades.pop();
            self.domains.pop();
            return Ok(r.map(|t| self.k.lambda(name, t)));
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
            // The additive introduction rule is a choice alongside
            // matching neutral heads. Both arms share one residual.
            let count =
                choices.len() + evidence.len() + usize::from(matches!(self.k.node(goal), With(..)));
            if count == 0 {
                return Ok(None);
            }
            let (decoder, pool) = self.address.as_mut().unwrap();
            let Some(i) = decoder.select(count, pool, |i, _| {
                if i < choices.len() {
                    return label(self.k, &self.names, choices[i].head);
                }
                if let Some(rule) = evidence.get(i - choices.len()) {
                    return rule.label().to_string();
                }
                "pair-intro".to_string()
            }) else {
                return Ok(None);
            };
            if i < choices.len() {
                return self.apply(choices.swap_remove(i), goal);
            }
            if i < choices.len() + evidence.len() {
                return self.construct(evidence.swap_remove(i - choices.len()), goal, depth);
            }
        }
        if let With(a, b) = self.k.node(goal) {
            let original = self.request.clone();
            loop {
                let Some(left) = self.solve(a, true, elim, depth)? else {
                    break;
                };
                let Some((_, rest)) = self.k.probe(left, Some(a), &self.domains, &self.grades)?
                else {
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

    // A branch contains only the unfinished ancestors of the next term.
    // Returning an argument pops its frame before starting its sibling.
    // A recursive continuation here would keep every earlier sibling on
    // the native stack, even for a shallow tree.
    fn witnesses(
        &mut self,
        goal: WitnessGoal,
        mut accept: impl FnMut(&mut Self, Id, Residual) -> Result<Option<Id>, String>,
    ) -> Result<Option<Id>, String> {
        let mut pending = Vec::new();
        self.expand(goal, Vec::new(), &mut pending)?;
        while let Some(Alternatives {
            mut branch,
            goal,
            mut plans,
        }) = pending.pop()
        {
            let plan = plans.pop().unwrap();
            if !plans.is_empty() {
                // All other heads share a single snapshot of the prefix.
                pending.push(Alternatives {
                    branch: branch.clone(),
                    goal: goal.clone(),
                    plans,
                });
            }
            branch.push(Frame {
                goal,
                plan,
                next: 0,
            });
            while let Some(frame) = branch.last_mut() {
                self.k.tick()?;
                let plan = &mut frame.plan;
                if let Some(&need) = plan.needs.get(frame.next) {
                    if let Argument::Fixed(arg) = need.argument {
                        if !self.fixed(need.grade, need.domain, arg, &mut plan.available)? {
                            break;
                        }
                        plan.head = self.k.push(App(plan.head, arg));
                        frame.next += 1;
                        continue;
                    }
                    let subgoal = WitnessGoal::new(
                        need.grade,
                        need.domain,
                        &plan.available,
                        plan.depth.unwrap_or(0),
                    );
                    self.expand(subgoal, branch, &mut pending)?;
                    break;
                }
                let term = plan.head;
                let Some(rest) = Target::Witness(&frame.goal).probe(self, term)? else {
                    break;
                };
                branch.pop();
                let Some(parent) = branch.last_mut() else {
                    if let Some(answer) = accept(self, term, rest)? {
                        return Ok(Some(answer));
                    }
                    break;
                };
                let plan = &mut parent.plan;
                let need = plan.needs[parent.next];
                if need.grade == Qty::One {
                    rest.restrict(&mut plan.available);
                }
                parent.next += 1;
                if let Argument::Choose(m) = need.argument {
                    plan.needs =
                        self.instantiate(m, term, need.domain, &plan.needs[parent.next..])?;
                    parent.next = 0;
                }
                plan.head = self.k.push(App(plan.head, term));
            }
        }
        Ok(None)
    }

    fn expand(
        &mut self,
        goal: WitnessGoal,
        branch: Vec<Frame>,
        pending: &mut Vec<Alternatives>,
    ) -> Result<(), String> {
        let mut atoms = Self::values(self.k, &goal.grades, self.objects);
        self.projections(&mut atoms)?;
        let mut choices = self.plans(Target::Witness(&goal), &atoms, goal.depth)?;
        if choices.is_empty() {
            return Ok(());
        }
        if let Some((decoder, pool)) = &mut self.address {
            let Some(i) = decoder.select(choices.len(), pool, |j, _| {
                label(self.k, &self.names, choices[j].head)
            }) else {
                return Ok(());
            };
            choices.swap(0, i);
            choices.truncate(1);
        }
        choices.reverse();
        pending.push(Alternatives {
            branch,
            goal,
            plans: choices,
        });
        Ok(())
    }

    // Checking the assembled spine validates erased and unrestricted
    // arguments. Only the linear case changes the next residual.
    fn fixed(&mut self, q: Qty, ty: Id, arg: Id, available: &mut [Qty]) -> Result<bool, String> {
        if q == Qty::One {
            let Some((_, rest)) = self.k.probe(arg, Some(ty), &self.domains, available)? else {
                return Ok(false);
            };
            rest.restrict(available);
        }
        Ok(true)
    }

    fn instantiate(
        &mut self,
        marker: Id,
        arg: Id,
        ty: Id,
        tail: &[Premise],
    ) -> Result<Vec<Premise>, String> {
        let witness =
            crate::elab::in_context(self.k, &HashSet::new(), arg, Some(ty), &self.domains)?;
        crate::elab::instantiate(self.k, &self.domains, marker, witness, tail)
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
                        let v = crate::elab::in_context(
                            s.k,
                            &HashSet::new(),
                            arg,
                            Some(dom),
                            &s.domains,
                        )?;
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
                choices.push(Plan {
                    head,
                    needs: Vec::new(),
                    available: Vec::new(),
                    depth: None,
                });
            }
        }
        for &head in atoms {
            if let Some(plan) = self.plan(target, head, depth)? {
                choices.push(plan);
            }
        }
        Ok(choices)
    }

    fn apply(&mut self, plan: Plan, goal: Id) -> Result<Option<Id>, String> {
        self.route(plan.head, goal, &plan.needs, plan.available, plan.depth)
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
            Target::Witness(w) => (w.ty, w.grades.clone(), d),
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
                let Some((ty, rest)) = self.k.probe(head, None, &self.domains, &available)? else {
                    return Ok(None);
                };
                rest.restrict(&mut available);
                ty
            }
            _ => return Ok(None),
        };
        let Ok(needs) = crate::elab::premises(self.k, head, ty, goal, &self.domains) else {
            return Ok(None);
        };
        if !needs.iter().any(|p| p.grade == Qty::One) && available[limit..].contains(&Qty::One) {
            return Ok(None);
        }
        Ok(Some(Plan {
            head,
            needs,
            available,
            depth: Some(depth - 1),
        }))
    }

    // An arrow premise of a proof can merge equal residuals. Under a
    // witness, the continuation can distinguish the complete application.
    fn route(
        &mut self,
        head: Id,
        goal: Id,
        needs: &[Premise],
        available: Vec<Qty>,
        depth: Option<usize>,
    ) -> Result<Option<Id>, String> {
        self.k.tick()?;
        let Some((
            &Premise {
                grade: q,
                domain: ty,
                argument,
            },
            tail,
        )) = needs.split_first()
        else {
            return Ok(Target::Proof(goal).probe(self, head)?.map(|_| head));
        };
        if let Argument::Fixed(arg) = argument {
            let mut next = available;
            if !self.fixed(q, ty, arg, &mut next)? {
                return Ok(None);
            }
            let t = self.k.push(App(head, arg));
            return self.route(t, goal, tail, next, depth);
        }
        if let Argument::Choose(m) = argument {
            let witness = WitnessGoal::new(q, ty, &available, depth.unwrap_or(0));
            return self.witnesses(witness, |s, arg, rest| {
                let mut next = available.clone();
                if q == Qty::One {
                    rest.restrict(&mut next);
                }
                let following = s.instantiate(m, arg, ty, tail)?;
                let t = s.k.push(App(head, arg));
                s.route(t, goal, &following, next, depth)
            });
        }
        let linear = q == Qty::One;
        let later = tail.iter().any(|p| p.grade == Qty::One);
        let mut request = if linear && later {
            Request {
                limit: available.len(),
                ..Request::default()
            }
        } else if linear {
            self.request.clone()
        } else {
            Request::default()
        };
        let mut local = available.clone();
        if !linear {
            for grade in &mut local {
                if *grade == Qty::One {
                    *grade = Qty::Zero;
                }
            }
        }
        loop {
            let outer = std::mem::replace(&mut self.request, request);
            let saved = std::mem::replace(&mut self.grades, local.clone());
            let found = self.solve(ty, depth.is_some(), false, depth.unwrap_or(0));
            self.grades = saved;
            request = std::mem::replace(&mut self.request, outer);
            let Some(arg) = found? else { return Ok(None) };
            let Some((_, rest)) = self.k.probe(arg, Some(ty), &self.domains, &local)? else {
                return Ok(None);
            };
            let mut next = available.clone();
            if linear {
                rest.restrict(&mut next);
            }
            let t = self.k.push(App(head, arg));
            if let Some(proof) = self.route(t, goal, tail, next, depth)? {
                return Ok(Some(proof));
            }
            if self.address.is_some() || !linear || !later || !local.contains(&Qty::One) {
                return Ok(None);
            }
            request.skip.push(rest);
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
            for &f in self.objects {
                let fx = self.k.push(App(f, x));
                let Some((ty, _)) = self.k.probe(fx, None, &self.domains, &self.grades)? else {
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
                    let hint = self.fresh("i");
                    let motive = self.k.lambda(hint, body);
                    let call = self.k.push(App(fx, motive));
                    let Some((rest, residual)) =
                        self.k.probe(call, None, &self.domains, &self.grades)?
                    else {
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
        if self.address.is_some() {
            choices.push(Plan {
                head: f,
                needs: subgoals,
                available,
                depth: None,
            });
            return Ok(None);
        }
        self.route(f, goal, &subgoals, available, None)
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
    objects: &[Id],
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
        objects,
        trace: None,
        domains: goal.domains,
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
