//! Bidirectional elaboration for implicit LF arguments. Holes exist for one
//! declaration only. Every result goes back through the explicit checker.
//! A hole is an opaque symbol during conversion. The kernel rejects symbols.
use crate::lf::{Binder, Id, Kernel, Node::*, KIND, NAT, TYPE, VOID};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy)]
struct Hole {
    depth: usize,
    solution: Option<Id>,
}

struct Elab<'a> {
    k: &'a mut Kernel,
    written: &'a HashSet<Id>,
    locals: Vec<Id>,
    holes: HashMap<Id, Hole>,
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
    let mut e = Elab {
        k,
        written,
        locals: locals.to_vec(),
        holes: HashMap::new(),
    };
    let (v, _) = e.term(term, expected)?;
    if e.holes.is_empty() {
        return Ok(v);
    }
    e.copy(v, locals.len(), locals.len(), None, true)
}

impl Elab<'_> {
    fn fresh(&mut self, head: Id, pos: usize) -> Id {
        let name = format!("argument {} of {}", pos, self.k.render(head, 4));
        let id = self.k.symbol(name);
        self.holes.insert(
            id,
            Hole {
                depth: self.locals.len(),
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
        self.copy_at(t, from, to, 0, avoid, finish)
    }
    fn copy_at(
        &mut self,
        t: Id,
        from: usize,
        to: usize,
        under: usize,
        avoid: Option<Id>,
        finish: bool,
    ) -> Result<Id, String> {
        self.k.tick()?;
        if Some(t) == avoid {
            return Err("occurs check in implicit argument".to_string());
        }
        if let Some(h) = self.holes.get(&t).copied() {
            if let Some(v) = h.solution {
                return self.copy(v, h.depth, to + under, avoid, finish);
            }
            if finish {
                return Err(format!(
                    "cannot infer implicit {}. Supply it in braces",
                    self.k.render(t, 2)
                ));
            }
            if h.depth > to {
                return Err("implicit argument escapes its scope".to_string());
            }
            return Ok(t);
        }
        let n = match self.k.node(t) {
            Var(i) if i >= under => {
                if i - under >= from {
                    return Err("unbound index in implicit argument".to_string());
                }
                if from == to {
                    return Ok(t);
                }
                if from > to && i - under < from - to {
                    return Err("implicit argument captures a younger binder".to_string());
                }
                Var(i + to - from)
            }
            Lam(s, b) => Lam(s, self.copy_at(b, from, to, under + 1, avoid, finish)?),
            Pi(q, a, b, vis) => Pi(
                q,
                self.copy_at(a, from, to, under, avoid, finish)?,
                self.copy_at(b, from, to, under + 1, avoid, finish)?,
                vis,
            ),
            App(f, x) => App(
                self.copy_at(f, from, to, under, avoid, finish)?,
                self.copy_at(x, from, to, under, avoid, finish)?,
            ),
            With(a, b) => With(
                self.copy_at(a, from, to, under, avoid, finish)?,
                self.copy_at(b, from, to, under, avoid, finish)?,
            ),
            Pair(a, b) => Pair(
                self.copy_at(a, from, to, under, avoid, finish)?,
                self.copy_at(b, from, to, under, avoid, finish)?,
            ),
            Cut(a, b) => Cut(
                self.copy_at(a, from, to, under, avoid, finish)?,
                self.copy_at(b, from, to, under, avoid, finish)?,
            ),
            Counter(a, b) => Counter(
                self.copy_at(a, from, to, under, avoid, finish)?,
                self.copy_at(b, from, to, under, avoid, finish)?,
            ),
            Proj(l, a) => Proj(l, self.copy_at(a, from, to, under, avoid, finish)?),
            Not(a) => Not(self.copy_at(a, from, to, under, avoid, finish)?),
            _ => return Ok(t),
        };
        Ok(self.k.push(n))
    }

    fn normal(&mut self, x: Id, d: usize) -> Result<Id, String> {
        let y = if self.holes.is_empty() {
            x
        } else {
            self.copy(x, d, d, None, false)?
        };
        self.k.whnf(y)
    }
    fn bind(&mut self, m: Id, t: Id, d: usize) -> Result<(), String> {
        let depth = self.holes[&m].depth;
        let v = self.copy(t, d, depth, Some(m), false)?;
        self.holes.insert(
            m,
            Hole {
                depth,
                solution: Some(v),
            },
        );
        Ok(())
    }

    // Collect information from matching spines. The kernel subsequently
    // decides conversion, including arithmetic that was stuck on a hole.
    fn constrain(&mut self, l: Id, r: Id, d: usize) -> Result<(), String> {
        if l == r || self.holes.is_empty() {
            return Ok(());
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
        match (self.k.node(a), self.k.node(b)) {
            (App(f, x), App(g, y)) | (With(f, x), With(g, y)) | (Pair(f, x), Pair(g, y)) => {
                self.constrain(f, g, d)?;
                self.constrain(x, y, d)
            }
            (Pi(_, s, x, _), Pi(_, t, y, _)) => {
                self.constrain(s, t, d)?;
                self.constrain(x, y, d + 1)
            }
            (Lam(_, x), Lam(_, y)) => self.constrain(x, y, d + 1),
            (Not(x), Not(y)) => self.constrain(x, y, d),
            (Proj(i, x), Proj(j, y)) if i == j => self.constrain(x, y, d),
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
        let (v, ty) = match self.k.node(t) {
            App(_, _) | Var(_) | Const => self.spine(t, want)?,
            Lam(name, b) => {
                let Some(Pi(_, a, c, _)) = want.map(|x| self.k.node(x)) else {
                    return Err("lambda requires an expected pi type".to_string());
                };
                self.locals.push(a);
                let (body, _) = self.term(b, Some(c))?;
                self.locals.pop();
                (self.k.push(Lam(name, body)), want.unwrap())
            }
            Pi(q, a, b, vis) => {
                let (dom, _) = self.term(a, None)?;
                self.locals.push(dom);
                let (cod, sort) = self.term(b, None)?;
                self.locals.pop();
                (self.k.push(Pi(q, dom, cod, vis)), sort)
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
                let (x, s) = self.term(a, None)?;
                let neg = self.k.push(Not(s));
                let (y, _) = self.term(b, Some(neg))?;
                (self.k.push(Cut(x, y)), VOID)
            }
            Counter(a, b) => {
                let Some(Not(p)) = want.map(|x| self.k.node(x)) else {
                    return Err("counter requires a negated dependent product".to_string());
                };
                let prod = self.normal(p, d)?;
                let Pi(_, dom, cod, _) = self.k.node(prod) else {
                    return Err("expected a dependent product".to_string());
                };
                let (x, _) = self.term(a, Some(dom))?;
                let inst = self.k.subst(cod, x)?;
                let neg = self.k.push(Not(inst));
                let (y, _) = self.term(b, Some(neg))?;
                (self.k.push(Counter(x, y)), want.unwrap())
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
            _ => return Err("invalid LF term".to_string()),
        };
        if let Some(a) = want {
            self.constrain(ty, a, d)?;
        }
        Ok((v, ty))
    }
    fn spine(&mut self, mut head: Id, want: Option<Id>) -> Result<(Id, Id), String> {
        let mut args = Vec::new();
        while let App(f, x) = self.k.node(head) {
            args.push((x, self.written.contains(&head)));
            head = f;
        }
        let d = self.locals.len();
        let mut f = head;
        let mut ty = match self.k.node(head) {
            Var(i) => self.k.weaken(self.locals[d - 1 - i], i + 1)?,
            Const => self.k.constant_type(head),
            _ => {
                let (g, a) = self.term(head, None)?;
                f = g;
                a
            }
        };
        let mut pos = 0;
        loop {
            let t = self.normal(ty, d)?;
            let Pi(_, dom, cod, vis) = self.k.node(t) else {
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
                    args.pop();
                    self.term(a, Some(dom))?.0
                }
                _ => self.fresh(head, pos),
            };
            f = self.k.push(App(f, x));
            ty = self.k.subst(cod, x)?;
        }
        Ok((f, ty))
    }
}
