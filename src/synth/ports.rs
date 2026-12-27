//! Necessary resource conditions for independent ordinary premises.
//! Erase indices to rigid families and admit a free choice everywhere.
//! Failure to classify any possible producer leaves ordinary search alone.
use super::{Argument, Binder, Choice, Id, Kernel, Plan, Premise, Qty, Search, INT, NAT, TYPE};
use crate::lf::Node::{App, Pi};
use crate::matching::{assign, Work};
use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

#[derive(Clone)]
struct Rows {
    // The shallow cover ranks choices even when a scalar goal can
    // combine additional inputs. It cannot exclude such a completion.
    possible_arithmetic: bool,
    // The same support serves different indices of each family.
    suffix: Vec<Id>,
    choices: HashMap<Id, [Vec<usize>; 2]>,
}

#[derive(Clone)]
pub(super) struct Support {
    needs: Rc<[Premise]>,
    rows: Option<Rows>,
}

#[derive(Clone, Copy)]
enum Shape {
    Atom,
    Arrow(Id),
    Other,
}

#[derive(Clone, Copy)]
struct Head {
    result: Id,
    shape: Shape,
    linear: Option<usize>,
}

fn family(k: &Kernel, mut ty: Id, work: &mut Work) -> Option<Id> {
    while let App(f, _) = k.node(ty) {
        work.take(1)?;
        ty = f;
    }
    k.rigid_head(ty)
}

fn accepts(goal: Id, result: Id) -> bool {
    goal == result || (goal == INT && result == NAT)
}

impl Head {
    fn add(
        k: &Kernel,
        work: &mut Work,
        heads: &mut Vec<Self>,
        ty: Id,
        linear: Option<usize>,
    ) -> Option<()> {
        work.take(1)?;
        let mut result = ty;
        while let Pi(_, _, tail, _) = k.node(result) {
            work.take(1)?;
            result = tail;
        }
        if result == TYPE {
            return Some(());
        }
        // No unknown conclusion: transparent names, flexible types,
        // additive offers and negative hypotheses could supply more terms.
        let result = family(k, result, work)?;
        let shape = match k.node(ty) {
            Pi(Qty::One, domain, body, Binder::Arrow) if !matches!(k.node(body), Pi(..)) => {
                family(k, domain, work).map_or(Shape::Other, Shape::Arrow)
            }
            Pi(..) => Shape::Other,
            _ => Shape::Atom,
        };
        // An unrestricted unary loop on this family can be erased:
        // deleting the head preserves the family and every linear use.
        if linear.is_none() && matches!(shape, Shape::Arrow(d) if d == result) {
            return Some(());
        }
        heads.push(Self {
            result,
            shape,
            linear,
        });
        Some(())
    }
}

// Split a shallow term into at most one linear function and one
// linear atom. Track any subgoal where arithmetic can exceed this.
fn options(
    heads: &[Head],
    goal: Id,
    work: &mut Work,
    possible_arithmetic: &mut bool,
) -> Option<[Vec<usize>; 2]> {
    let mut functions = Vec::new();
    let mut atoms = Vec::new();
    let mut domains = HashSet::new();
    for h in heads {
        work.take(1)?;
        if !accepts(goal, h.result) {
            continue;
        }
        match h.shape {
            Shape::Atom => (),
            Shape::Other => return None,
            Shape::Arrow(domain) => {
                *possible_arithmetic |= matches!(domain, NAT | INT);
                functions.extend(h.linear);
                domains.insert((domain, h.result == goal));
            }
        }
    }
    for h in heads {
        work.take(1)?;
        let nested = |exact| {
            domains.contains(&(h.result, exact))
                || (h.result == NAT && domains.contains(&(INT, exact)))
        };
        match h.shape {
            Shape::Atom => {
                if accepts(goal, h.result) || nested(true) || nested(false) {
                    atoms.extend(h.linear);
                }
            }
            // Backward application can nest an arbitrary proof.
            // For the shallow cover, widening takes a short natural
            // producer. Keep hidden producers out.
            Shape::Arrow(_) if nested(true) => return None,
            Shape::Other if nested(true) || nested(false) => return None,
            _ => (),
        }
    }
    Some([functions, atoms])
}

// Only complete classifications of the fixed object list survive to
// another head of this search. Locals and substitutions are per rule.
#[derive(Clone, Default)]
pub(super) struct Globals(Option<Vec<Head>>);
impl Globals {
    pub(super) fn empty(&self) -> bool {
        self.0.is_none()
    }
}

fn prepare(
    k: &Kernel,
    domains: &[Id],
    objects: &[Id],
    globals: &mut Globals,
    plan: &Plan,
    work: &mut Work,
) -> Option<Rows> {
    if k.has_classes() {
        return None;
    }
    let mut heads = Vec::new();
    for (i, &grade) in plan.available.iter().enumerate() {
        work.take(1)?;
        if grade != Qty::Zero {
            Head::add(
                k,
                work,
                &mut heads,
                domains[i],
                (grade == Qty::One).then_some(i),
            )?;
        }
    }
    if globals.0.is_none() {
        let mut fixed = Vec::new();
        for &id in objects {
            Head::add(k, work, &mut fixed, k.constant_type(id), None)?;
        }
        globals.0 = Some(fixed);
    }
    let fixed = globals.0.as_ref()?;
    work.take(fixed.len())?;
    heads.extend_from_slice(fixed);
    let mut choices = HashMap::new();
    let mut possible_arithmetic = false;
    let mut suffix = Vec::new();
    for p in &plan.needs[plan.next..] {
        work.take(1)?;
        if p.grade != Qty::One || !matches!(p.argument, Argument::Search) {
            return None;
        }
        let goal = family(k, p.domain, work)?;
        possible_arithmetic |= matches!(goal, NAT | INT);
        suffix.push(goal);
        if let std::collections::hash_map::Entry::Vacant(entry) = choices.entry(goal) {
            entry.insert(options(&heads, goal, work, &mut possible_arithmetic)?);
        }
    }
    Some(Rows {
        possible_arithmetic,
        suffix,
        choices,
    })
}

// Only prior ordinary work funds this optimization. Budget spent on
// pruning cannot earn fresh credit for further pruning.
#[derive(Clone, Default)]
pub(super) struct Credit {
    initial: usize,
    spent: usize,
}

impl Credit {
    pub(super) fn spent_since_start(&self, left: usize) -> usize {
        self.initial.saturating_sub(left)
    }
    pub(super) fn rebase(&mut self, before: usize, after: usize) {
        self.initial = after.saturating_add(self.spent_since_start(before));
    }
    pub(super) fn new(k: &Kernel) -> Self {
        Self {
            initial: k.remaining_steps(),
            spent: 0,
        }
    }

    fn attempt<T>(
        &mut self,
        k: &mut Kernel,
        run: impl FnOnce(&Kernel, &mut Work) -> Option<T>,
    ) -> Result<Option<T>, String> {
        let left = k.remaining_steps();
        let ordinary = self.initial.saturating_sub(left).saturating_sub(self.spent);
        let credit = ordinary.saturating_sub(self.spent);
        let mut work = Work::new(credit, left);
        let result = run(k, &mut work);
        let cost = if work.exhausted() { left } else { work.spent() };
        for _ in 0..cost {
            k.tick()?;
        }
        k.check_budget()?;
        self.spent += cost;
        Ok(result)
    }
}

// Every finite derivation at a rigid family has a finite tree of
// producers. Forget indices, multiplicities and resource restrictions.
// An unsupported premise can only make its producer easier to use.
// Unknown conclusions could supply arbitrary families, so bail out.
pub(super) fn unproductive(
    s: &mut Search<'_>,
    goal: Id,
    choices: &[Choice],
) -> Result<bool, String> {
    if s.k.has_classes() || choices.is_empty() {
        return Ok(false);
    }
    let possible = s.limits.credit.attempt(s.k, |k, work| {
        for choice in choices {
            work.take(1)?;
            if !matches!(choice, Choice::Rule(p) if p.current().is_some()) {
                return None;
            }
        }
        let target = family(k, goal, work)?;
        let primitive = |f| matches!(f, NAT | INT) || k.comparison_head(f);
        if primitive(target) {
            return Some(true);
        }
        let mut users = HashMap::<Id, Vec<usize>>::new();
        let mut clauses = Vec::new();
        let mut ready = Vec::new();
        let mut inputs = Vec::new();
        // Include even unavailable, erased and implicit hypotheses.
        let globals = s.source.objects.iter().map(|&id| k.constant_type(id));
        for mut ty in s.domains.iter().copied().chain(globals) {
            work.take(1)?;
            let mut direct = true;
            inputs.clear();
            while let Pi(q, domain, body, binder) = k.node(ty) {
                work.take(1)?;
                direct &= q != Qty::Zero
                    && binder == Binder::Arrow
                    && matches!(k.node(domain), super::Const | App(..));
                if direct {
                    let f = family(k, domain, work)?;
                    if !primitive(f) {
                        inputs.push(f);
                    }
                }
                ty = body;
            }
            if ty == TYPE {
                continue;
            }
            let out = family(k, ty, work)?;
            if !direct || inputs.is_empty() {
                ready.push(out);
            } else {
                work.take(inputs.len())?;
                for &f in &inputs {
                    users.entry(f).or_default().push(clauses.len());
                }
                clauses.push((out, inputs.len()));
            }
        }
        // Removing a family fires each incident premise just once,
        // including repeated occurrences in the same declaration.
        while let Some(f) = ready.pop() {
            work.take(1)?;
            if f == target {
                return Some(true);
            }
            if let Some(edges) = users.remove(&f) {
                work.take(edges.len())?;
                for i in edges {
                    let (out, missing) = &mut clauses[i];
                    *missing -= 1;
                    if *missing == 0 {
                        ready.push(*out);
                    }
                }
            }
        }
        Some(false)
    })?;
    Ok(possible == Some(false))
}

impl Support {
    pub(super) fn new(s: &mut Search<'_>, plan: &Plan) -> Result<Self, String> {
        let rows = s.limits.credit.attempt(s.k, |k, work| {
            prepare(
                k,
                &s.domains,
                s.source.objects,
                &mut s.limits.globals,
                plan,
                work,
            )
        })?;
        Ok(Self {
            needs: plan.needs.clone(),
            rows,
        })
    }

    pub(super) fn applies(&self, plan: &Plan) -> bool {
        Rc::ptr_eq(&self.needs, &plan.needs)
    }

    pub(super) fn impossible(
        &self,
        k: &mut Kernel,
        credit: &mut Credit,
        plan: &Plan,
    ) -> Result<bool, String> {
        // At depth zero a premise cannot open another rule. With
        // more depth, even an int can be a widened arithmetic tree.
        if plan.depth != Some(0) && self.rows.as_ref().is_some_and(|r| r.possible_arithmetic) {
            return Ok(false);
        }
        self.unlikely(k, credit, plan)
    }

    pub(super) fn unlikely(
        &self,
        k: &mut Kernel,
        credit: &mut Credit,
        plan: &Plan,
    ) -> Result<bool, String> {
        let Some(rows) = &self.rows else {
            return Ok(false);
        };
        Ok(credit.attempt(k, |_, work| blocked(plan, rows, work, None))? == Some(true))
    }

    // Rank the first fresh draw using the outer rule's shallow cover.
    // A bare head removes its local resource. A unary linear rule replaces
    // the current demand by its domain. Other shapes retain their priority.
    // This is scheduling only. Every original interval stays reachable.
    pub(super) fn preferred(
        &self,
        k: &mut Kernel,
        credit: &mut Credit,
        parent: &Plan,
        choices: &[Choice],
    ) -> Result<usize, String> {
        let Some(rows) = self.rows.as_ref().filter(|_| self.applies(parent)) else {
            return Ok(0);
        };
        for (i, choice) in choices
            .iter()
            .take(choices.len().saturating_sub(1))
            .enumerate()
        {
            let Choice::Rule(child) = choice else {
                return Ok(i);
            };
            let unlikely = credit.attempt(k, |k, work| {
                work.take(parent.available.len())?;
                let mut projected = parent.clone();
                match k.node(child.head) {
                    super::Var(j) => {
                        let slot = projected.available.len() - 1 - j;
                        projected.available[slot] = Qty::Zero;
                    }
                    super::Const => (),
                    _ => return None,
                }
                let replacement = match child.needs.as_ref() {
                    [] => {
                        projected.next += 1;
                        None
                    }
                    [Premise {
                        grade: Qty::One,
                        domain,
                        argument: Argument::Search,
                    }] => Some(family(k, *domain, work)?),
                    _ => return None,
                };
                blocked(&projected, rows, work, replacement)
            })?;
            if unlikely != Some(true) {
                return Ok(i);
            }
        }
        Ok(choices.len().saturating_sub(1))
    }
}

// Restrict the table to the actual residual before asking for a cover.
// Every completion within the two-role model supplies a cover.
// A timeout never certifies a missing cover.
fn blocked(plan: &Plan, rows: &Rows, work: &mut Work, replacement: Option<Id>) -> Option<bool> {
    work.take(plan.available.len())?;
    let mut linear = 0;
    let ids = plan
        .available
        .iter()
        .map(|q| {
            let i = linear;
            linear += usize::from(*q == Qty::One);
            (*q == Qty::One).then_some(i)
        })
        .collect::<Vec<_>>();
    let start = rows
        .suffix
        .len()
        .checked_sub(plan.needs.len() - plan.next)?;
    let tail = &rows.suffix[start..];
    work.take(tail.len())?;
    let mut updated;
    let tail = if let Some(demand) = replacement {
        updated = tail.to_vec();
        *updated.first_mut()? = demand;
        updated.as_slice()
    } else {
        tail
    };
    let mut counts = HashMap::new();
    for p in tail {
        let count = counts.entry(*p).or_insert(0usize);
        *count += 1;
    }
    let mut roles = Vec::new();
    let mut columns = 0;
    let mut covered = vec![false; linear];
    let families = counts.len();
    // First-occurrence order fixes the matching walk and its step cost.
    for p in tail {
        let Some(count) = counts.remove(p) else {
            continue;
        };
        for levels in rows.choices.get(p)? {
            work.take(levels.len())?;
            let choices = levels
                .iter()
                .filter_map(|&level| ids[level])
                .collect::<Vec<_>>();
            // Equal roles have identical edges. They can accommodate at
            // most one copy per distinct resource, and may be unused.
            let copies = count.min(choices.len());
            // If this role can host every resource on its own list,
            // assign each one here unless another such role already did.
            if copies == choices.len() {
                work.take(copies)?;
                for &i in &choices {
                    covered[i] = true;
                }
            }
            columns += copies;
            roles.push((copies, choices));
        }
    }
    if columns < linear {
        return Some(true);
    }
    if families <= 1 || covered.iter().all(|x| *x) {
        return Some(false);
    }
    let slices = roles
        .iter()
        .flat_map(|(n, row)| std::iter::repeat_n(row.as_slice(), *n))
        .collect::<Vec<_>>();
    Some(!assign(linear, &slices, work)?)
}

#[test]
fn recursive_families_need_a_leaf() -> Result<(), String> {
    use crate::lf_parse::replay;
    let rules = "go : a -o b\nback : b -o a\nagain : b -o a\n";
    let check = |source: &str, succeeds: bool| -> Result<(), String> {
        let mut k = Kernel::new(50_000);
        let mut p = crate::discovery::parser(source)?;
        let outcome = crate::discovery::run(&mut p, &mut k, false, Some(super::Depth(32)));
        if succeeds {
            outcome?;
            replay(&Default::default(), source, &p.certificates, 50_000)?;
        } else {
            assert!(outcome.unwrap_err().starts_with("unresolved"));
            assert!(k.remaining_steps() > 0);
        }
        Ok(())
    };
    let prefix = "a : type\nb : type\n";
    check(&format!("{prefix}{rules}%synth result : b"), false)?;
    for scope in [format!("{rules}seed : a\n"), format!("seed : a\n{rules}")] {
        check(&format!("{prefix}{scope}%synth result : b"), true)?;
    }
    check(&format!("{prefix}{rules}%synth result : a -o b"), true)?;
    let indexed = "p : nat -> type\nleft : p 0 -o p 1\nright : p 1 -o p 0\nmore : p 0 -o p 1\n";
    check(&format!("{indexed}%synth result : p 1"), false)?;
    check(&format!("{indexed}seed : p 0\n%synth result : p 1"), true)
}
