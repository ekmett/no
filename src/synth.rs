//! Bounded, type-directed synthesis over a document's object declarations.
//! All candidates are ordinary LF syntax, checked by the same elaborator and
//! kernel as handwritten definitions. Failure is inconclusive.
use crate::lf::{Binder, Id, Kernel, Node::*, TYPE};
use crate::usage::Qty;
use std::collections::HashSet;

pub struct Suggestion {
    pub term: Id,
    pub text: String,
}

struct Search<'a> {
    k: &'a mut Kernel,
    objects: &'a [Id],
    domains: Vec<Id>,
    grades: Vec<Qty>,
    names: Vec<String>,
    trace: Option<String>,
}

pub fn search(k: &mut Kernel, objects: &[Id], ty: Id) -> Result<Suggestion, String> {
    let mut s = Search {
        k,
        objects,
        trace: None,
        domains: Vec::new(),
        grades: Vec::new(),
        names: Vec::new(),
    };
    let Some(raw) = s.solve(ty, true, true, 4)? else {
        return Err("unresolved: no inhabitant found within the synthesis bound".to_string());
    };
    let text = s.display(raw)?;
    let term = crate::elab::elaborate(s.k, &HashSet::new(), raw, Some(ty))?;
    s.k.check(term, ty, true)?;
    Ok(Suggestion { term, text })
}

pub fn short_trace(k: &mut Kernel, objects: &[Id], ty: Id) -> Result<String, String> {
    let mut s = Search {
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
    s.k.check(term, ty, true)?;
    Ok(s.trace.unwrap())
}

pub fn display(k: &mut Kernel, t: Id) -> Result<String, String> {
    Search {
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
            Lam(i, b) => {
                let name = self.k.binder_name(i).to_string();
                self.names.push(name.clone());
                let rhs = self.display(b)?;
                self.names.pop();
                format!("fn {} => {}", name, rhs)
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
            Counter(a, b) => format!("counter ({}) ({})", self.display(a)?, self.display(b)?),
            Cases(s, l, r) => format!(
                "cases ({}) ({}) ({})",
                self.display(s)?,
                self.display(l)?,
                self.display(r)?
            ),
            Pair(a, b) => format!("<{}, {}>", self.display(a)?, self.display(b)?),
            Var(i) => self.names[self.names.len() - 1 - i].clone(),
            Num(_) | Const => self.k.render(t, 1),
            _ => return Err("unsupported synthesis output form".to_string()),
        })
    }
    fn fresh(&mut self, hint: &str) -> String {
        let mut name = hint.to_string();
        while self.names.contains(&name) || self.k.lookup(&name).is_ok() {
            name.push('\'');
        }
        name
    }
    fn test(&mut self, t: Id, want: Option<Id>) -> Result<Option<Id>, String> {
        self.k.probe(t, want, &self.domains, &self.grades)
    }
    fn values(&mut self) -> Vec<Id> {
        let mut atoms = Vec::new();
        for (j, &q) in self.grades.iter().rev().enumerate() {
            if q != Qty::Zero {
                atoms.push(self.k.push(Var(j)));
            }
        }
        atoms.extend_from_slice(self.objects);
        atoms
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
        let ok = self.test(t, Some(goal))?.is_some();
        if let Some(log) = &mut self.trace {
            log.push_str(&format!("{} {} {} {}\n", head + 1, x, y, usize::from(ok)));
        }
        Ok(ok)
    }
    fn short(&mut self, goal: Id, atoms: &[Id]) -> Result<Option<Id>, String> {
        // Generate one spine at a time. A wide document must be able to
        // exhaust its fuel before materializing the whole Cartesian product.
        for (h, &head) in atoms.iter().enumerate() {
            if self.attempt(head, goal, h, 0, 0)? {
                return Ok(Some(head));
            }
        }
        for size in 1..=2 {
            for (h, &head) in atoms.iter().enumerate() {
                for (i, &x) in atoms.iter().enumerate() {
                    let f = self.k.push(App(head, x));
                    if size == 1 {
                        if self.attempt(f, goal, h, i + 1, 0)? {
                            return Ok(Some(f));
                        }
                    } else {
                        for (j, &y) in atoms.iter().enumerate() {
                            let t = self.k.push(App(f, y));
                            if self.attempt(t, goal, h, i + 1, j + 1)? {
                                return Ok(Some(t));
                            }
                        }
                    }
                }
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
        let goal = self.k.whnf(ty)?;
        let atoms = self.values();
        if !intro {
            if let Some(t) = self.short(goal, &atoms)? {
                return Ok(Some(t));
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
        if let With(a, b) = self.k.node(goal) {
            // Each side sees exactly the same linear context.
            if let Some(left) = self.solve(a, true, elim, depth)? {
                if let Some(right) = self.solve(b, true, elim, depth)? {
                    return Ok(Some(self.k.push(Pair(left, right))));
                }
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
        if elim {
            if let Some(t) = self.eliminate(goal)? {
                return Ok(Some(t));
            }
        }
        if depth > 0 {
            return self.backchain(goal, &atoms, depth);
        }
        Ok(None)
    }

    // Match a conclusion, then assign every remaining linear input to
    // precisely one linear premise. Only the selected inputs are visible
    // to that premise at grade one. Grade-zero dependencies stay in scope.
    fn backchain(&mut self, goal: Id, atoms: &[Id], depth: usize) -> Result<Option<Id>, String> {
        let d = self.grades.len();
        for &head in atoms {
            self.k.tick()?;
            let mut available = self.grades.clone();
            let ty = match self.k.node(head) {
                Var(i) => {
                    if available[d - 1 - i] == Qty::One {
                        available[d - 1 - i] = Qty::Zero;
                    }
                    self.k.weaken(self.domains[d - 1 - i], i + 1)?
                }
                Const => self.k.constant_type(head),
                _ => continue,
            };
            let Ok(needs) = crate::elab::premises(self.k, head, ty, goal, &self.domains) else {
                continue;
            };
            let linear: Vec<_> = available
                .iter()
                .enumerate()
                .filter(|(_, q)| **q == Qty::One)
                .map(|(i, _)| i)
                .collect();
            let slots: Vec<_> = needs
                .iter()
                .enumerate()
                .filter(|(_, p)| p.0 == Qty::One)
                .map(|(i, _)| i)
                .collect();
            if slots.is_empty() && !linear.is_empty() {
                continue;
            }
            let mut choice = vec![0; linear.len()];
            loop {
                self.k.tick()?;
                let mut t = head;
                let mut complete = true;
                for (j, &(_, ty)) in needs.iter().enumerate() {
                    let mut grades = available.clone();
                    for (i, &slot) in linear.iter().enumerate() {
                        if slots[choice[i]] != j {
                            grades[slot] = Qty::Zero;
                        }
                    }
                    let saved = std::mem::replace(&mut self.grades, grades);
                    let found = self.solve(ty, true, false, depth - 1);
                    self.grades = saved;
                    let Some(arg) = found? else {
                        complete = false;
                        break;
                    };
                    t = self.k.push(App(t, arg));
                }
                if complete && self.test(t, Some(goal))?.is_some() {
                    return Ok(Some(t));
                }
                let mut i = 0;
                while i < choice.len() && choice[i] + 1 == slots.len() {
                    choice[i] = 0;
                    i += 1;
                }
                if i == choice.len() {
                    break;
                }
                choice[i] += 1;
            }
        }
        Ok(None)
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
            Const | Num(_) => return Some(t),
            _ => return None,
        };
        Some(self.k.push(node))
    }
    fn eliminate(&mut self, goal: Id) -> Result<Option<Id>, String> {
        let d = self.domains.len();
        for i in 0..d {
            if self.grades[d - 1 - i] != Qty::One {
                continue;
            }
            let x = self.k.push(Var(i));
            for &f in self.objects {
                let fx = self.k.push(App(f, x));
                let Some(ty) = self.test(fx, None)? else {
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
                    if !self.k.equal(domain, index_type)? {
                        continue;
                    }
                    let Some(body) = self.abstract_index(goal, j) else {
                        continue;
                    };
                    let hint = self.fresh("i");
                    let motive = self.k.lambda(hint, body);
                    let call = self.k.push(App(fx, motive));
                    let Some(rest) = self.test(call, None)? else {
                        continue;
                    };
                    // The prefix has consumed all linear inputs. Any remaining
                    // nondependent premises can use only unrestricted locals.
                    let saved = self.grades.clone();
                    for q in &mut self.grades {
                        if *q == Qty::One {
                            *q = Qty::Zero;
                        }
                    }
                    let found = self.premises(call, rest, goal)?;
                    self.grades = saved;
                    if let Some(t) = found {
                        if self.test(t, Some(goal))?.is_some() {
                            return Ok(Some(t));
                        }
                    }
                }
            }
        }
        Ok(None)
    }
    fn premises(&mut self, mut f: Id, mut ty: Id, goal: Id) -> Result<Option<Id>, String> {
        let mut subgoals = Vec::new();
        loop {
            let t = self.k.whnf(ty)?;
            let Pi(_, dom, cod, Binder::Arrow) = self.k.node(t) else {
                if !self.k.equal(t, goal)? {
                    return Ok(None);
                }
                break;
            };
            subgoals.push(dom);
            // Arrow codomains cannot mention their anonymous binder.
            ty = self.k.subst(cod, TYPE)?;
        }
        for dom in subgoals {
            let Some(arg) = self.solve(dom, false, false, 0)? else {
                return Ok(None);
            };
            f = self.k.push(App(f, arg));
        }
        Ok(Some(f))
    }
}

// Intern the finite simple-type algebra without testing any candidates.
// Only matching type IDs and usage annotations matter in this fragment.
fn type_id(k: &Kernel, t: Id, types: &mut Vec<String>) -> Result<usize, String> {
    let key = match k.node(t) {
        Const if k.constant_type(t) == TYPE => format!("sort {}", k.spelling(t).unwrap()),
        Pi(q, a, b, Binder::Arrow | Binder::Named(_)) if q != Qty::Zero => {
            let x = type_id(k, a, types)?;
            let y = type_id(k, b, types)?;
            format!("arrow {} {} {}", if q == Qty::One { 1 } else { 2 }, x, y)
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
) -> Result<String, String> {
    let mut types = Vec::new();
    let mut entries = Vec::new();
    for &o in objects {
        let ty = type_id(k, k.constant_type(o), &mut types)?;
        entries.push(format!("object {} {}", k.spelling(o).unwrap(), ty));
    }
    let mut names = Vec::new();
    while let Pi(q, a, b, vis) = k.node(goal) {
        if q == Qty::Zero || vis == Binder::Implicit {
            return Err("search AIR requires explicit runtime parameters".to_string());
        }
        let ty = type_id(k, a, &mut types)?;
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
    let ty = type_id(k, goal, &mut types)?;
    if entries.is_empty() || entries.len() > 48 || types.len() > 1024 {
        return Err("search AIR requires 1 to 48 candidates and at most 1024 types".to_string());
    }
    Ok(format!(
        "CLANK-SEARCH-1\n{}\n{}\ngoal {} {}\n",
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
            _ => return Err("term AIR expects an applicative body".to_string()),
        }
    }
    Ok(out)
}

// Enumerate local proposals for a single term hole. A linear variable can
// already have been consumed by a sibling, so try subsets and recheck the
// entire enclosing declaration before publishing any candidate.
pub fn fill(
    k: &mut Kernel,
    objects: &[Id],
    goal: crate::elab::Goal,
) -> Result<Vec<String>, String> {
    let mut s = Search {
        k,
        objects,
        trace: None,
        domains: goal.domains,
        grades: goal.grades.clone(),
        names: goal.names,
    };
    let linear: Vec<_> = goal
        .grades
        .iter()
        .enumerate()
        .filter(|(_, q)| **q == Qty::One)
        .map(|(i, _)| i)
        .collect();
    let mut proposals = Vec::new();
    let combinations = 1usize << linear.len().min(6);
    for mask in 0..combinations {
        for (i, &j) in linear.iter().enumerate() {
            s.grades[j] = if i < 6 && mask & (1 << i) != 0 {
                Qty::Zero
            } else {
                Qty::One
            };
        }
        let candidate = s.solve(goal.ty, true, true, 4);
        match candidate {
            Ok(Some(v)) => {
                let text = s.display(v)?;
                if !proposals.contains(&text) {
                    proposals.push(text);
                }
            }
            Ok(None) => (),
            Err(_) if !proposals.is_empty() => break,
            Err(e) => return Err(e),
        }
    }
    Ok(proposals)
}
