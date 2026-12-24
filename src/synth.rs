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
}

pub fn search(k: &mut Kernel, objects: &[Id], ty: Id) -> Result<Suggestion, String> {
    let mut s = Search {
        k,
        objects,
        domains: Vec::new(),
        grades: Vec::new(),
        names: Vec::new(),
    };
    let Some(raw) = s.solve(ty, true, true)? else {
        return Err("unresolved: no inhabitant found within the synthesis bound".to_string());
    };
    let text = s.display(raw)?;
    let term = crate::elab::elaborate(s.k, &HashSet::new(), raw, Some(ty))?;
    s.k.check(term, ty, true)?;
    Ok(Suggestion { term, text })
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
    fn short(&mut self, goal: Id, atoms: &[Id]) -> Result<Option<Id>, String> {
        // Generate one spine at a time. A wide document must be able to
        // exhaust its fuel before materializing the whole Cartesian product.
        for &head in atoms {
            if self.test(head, Some(goal))?.is_some() {
                return Ok(Some(head));
            }
        }
        for size in 1..=2 {
            for &head in atoms {
                for &x in atoms {
                    let f = self.k.push(App(head, x));
                    if size == 1 {
                        if self.test(f, Some(goal))?.is_some() {
                            return Ok(Some(f));
                        }
                    } else {
                        for &y in atoms {
                            let t = self.k.push(App(f, y));
                            if self.test(t, Some(goal))?.is_some() {
                                return Ok(Some(t));
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }
    fn solve(&mut self, ty: Id, intro: bool, elim: bool) -> Result<Option<Id>, String> {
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
            let r = self.solve(body, intro, elim)?;
            self.names.pop();
            self.grades.pop();
            self.domains.pop();
            return Ok(r.map(|t| self.k.lambda(name, t)));
        }
        if let With(a, b) = self.k.node(goal) {
            // Each side sees exactly the same linear context.
            if let Some(left) = self.solve(a, true, elim)? {
                if let Some(right) = self.solve(b, true, elim)? {
                    return Ok(Some(self.k.push(Pair(left, right))));
                }
            }
        }
        if intro {
            if let Some(t) = self.short(goal, &atoms)? {
                return Ok(Some(t));
            }
        }
        if elim {
            return self.eliminate(goal);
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
            let Some(arg) = self.solve(dom, false, false)? else {
                return Ok(None);
            };
            f = self.k.push(App(f, arg));
        }
        Ok(Some(f))
    }
}
