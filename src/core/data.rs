//! One-layer elimination and structural induction for direct recursion.
//! The elaborator builds ordinary applications, lambdas and additive
//! pairs. Only saturated eliminations on a known constructor reduce.
use super::*;

#[derive(Clone)]
pub struct Constructor {
    pub cases: [Id; 3],
    // Field number and the family indices in the preceding field context.
    pub recursive: Vec<(usize, Vec<Id>)>,
    pub position: usize,
    pub count: usize,
    pub implicit: Vec<bool>,
}

fn telescope(k: &Kernel, mut t: Id) -> (Vec<(Qty, Id, Binder)>, Id) {
    let mut args = Vec::new();
    while let Pi(q, a, b, vis) = k.node(t) {
        args.push((q, a, vis));
        t = b;
    }
    (args, t)
}
fn spine(k: &Kernel, mut t: Id) -> (Id, Vec<Id>) {
    let mut args = Vec::new();
    while let App(f, x) = k.node(t) {
        args.push(x);
        t = f;
    }
    args.reverse();
    (t, args)
}

impl Kernel {
    pub fn constructor(&self, c: Id) -> Result<Constructor, String> {
        self.constructors
            .get(&c)
            .cloned()
            .ok_or("expected a data constructor".to_string())
    }
    fn free_of(&mut self, t: Id, family: Id) -> Result<(), String> {
        self.tick()?;
        if t == family {
            return Err("recursive occurrence must be a direct constructor field".to_string());
        }
        match self.node(t) {
            Pi(_, x, y, _)
            | App(x, y)
            | With(x, y)
            | Pair(x, y)
            | Cut(x, y)
            | Counter(x, y)
            | Unpack(x, y) => {
                self.free_of(x, family)?;
                self.free_of(y, family)
            }
            Lam(_, x) | Not(x) | Proj(_, x) | Inj(_, x) => self.free_of(x, family),
            Cases(s, l, r) => {
                self.free_of(s, family)?;
                self.free_of(l, family)?;
                self.free_of(r, family)
            }
            _ => Ok(()),
        }
    }
    fn apply_vars(&mut self, mut f: Id, n: usize, skip: usize) -> Id {
        for i in (0..n).rev() {
            let x = self.push(Var(i + skip));
            f = self.push(App(f, x));
        }
        f
    }
    pub(crate) fn close_data(&mut self, family: Id, ctors: &[Id]) -> Result<(), String> {
        if ctors.is_empty() {
            return Err("expected at least one constructor".to_string());
        }
        let name = self.spelling(family).unwrap().to_string();
        let (indices, sort) = telescope(self, self.constant_type(family));
        if sort != TYPE {
            return Err("data family must end in type".to_string());
        }
        let n = indices.len();
        let mut rows = Vec::new();
        for &c in ctors {
            let (fields, end) = telescope(self, self.constant_type(c));
            let (head, values) = spine(self, end);
            if head != family || values.len() != n {
                return Err(format!("constructor must return {}", name));
            }
            for &t in &values {
                self.free_of(t, family)?;
            }
            let mut recursive = Vec::new();
            for (i, &(_, a, _)) in fields.iter().enumerate() {
                let (h, args) = spine(self, a);
                if h == family && args.len() == n {
                    for &x in &args {
                        self.free_of(x, family)?;
                    }
                    recursive.push((i, args));
                } else {
                    self.free_of(a, family)?;
                }
            }
            rows.push((c, fields, values, recursive));
        }
        let subject = self.apply_vars(family, n, 0);
        let mut cases = [0; 3];
        for (dependent, slot) in cases.iter_mut().enumerate() {
            let dep = dependent != 0;
            let induction = dependent == 2;
            // P, the family indices and the scrutinee surround each arm.
            let mut arms = None;
            for (c, fields, values, recursive) in rows.iter().rev() {
                let mut arm = self.push(Var(n + 1 + fields.len()));
                if dep {
                    for &idx in values {
                        arm = self.push(App(arm, idx));
                    }
                    let value = self.apply_vars(*c, fields.len(), 0);
                    arm = self.push(App(arm, value));
                }
                // Keep each recursive input available only in types.
                // Its induction hypothesis inherits the original grade.
                if induction {
                    for (i, indices) in recursive.iter().rev() {
                        let mut ih = self.push(Var(n + 1 + fields.len()));
                        for &idx in indices {
                            let arg = self.weaken(idx, fields.len() - i)?;
                            ih = self.push(App(ih, arg));
                        }
                        let x = self.push(Var(fields.len() - i - 1));
                        ih = self.push(App(ih, x));
                        let cod = self.weaken(arm, 1)?;
                        arm = self.push(Pi(fields[*i].0, ih, cod, Binder::Arrow));
                    }
                }
                for (i, &(q, a, vis)) in fields.iter().enumerate().rev() {
                    let q = if induction && recursive.iter().any(|r| r.0 == i) {
                        Qty::Zero
                    } else {
                        q
                    };
                    let binder = if dep || vis == Binder::Implicit {
                        Binder::Named(self.remember_name("field".to_string()))
                    } else {
                        vis
                    };
                    arm = self.push(Pi(q, a, arm, binder));
                }
                arms = Some(match arms {
                    None => arm,
                    Some(rest) => self.push(With(arm, rest)),
                });
            }
            // P, indices, subject and handler tuple are now in scope.
            let mut result = self.push(Var(n + 2));
            if dep {
                result = self.apply_vars(result, n, 2);
                let x = self.push(Var(1));
                result = self.push(App(result, x));
            }
            // Induction invokes the algebra at multiple nodes.
            let grade = if induction { Qty::Many } else { Qty::One };
            let handlers = self.push(Pi(grade, arms.unwrap(), result, Binder::Arrow));
            let scrut = Binder::Named(self.remember_name("scrutinee".to_string()));
            let mut ty = self.push(Pi(Qty::One, subject, handlers, scrut));
            let mut motive = if dep {
                self.push(Pi(Qty::Zero, subject, TYPE, Binder::Arrow))
            } else {
                TYPE
            };
            for &(_, a, _) in indices.iter().rev() {
                ty = self.push(Pi(Qty::Zero, a, ty, Binder::Implicit));
                if dep {
                    let index = Binder::Named(self.remember_name("index".to_string()));
                    motive = self.push(Pi(Qty::Zero, a, motive, index));
                }
            }
            let vis = if dep {
                Binder::Named(self.remember_name("motive".to_string()))
            } else {
                Binder::Implicit
            };
            ty = self.push(Pi(Qty::Zero, motive, ty, vis));
            self.check_closed(ty, TYPE, false)?;
            let suffix = ["case", "caseDep", "ind"][dependent];
            *slot = self.declare(&format!("{}_{}", name, suffix), ty, None)?;
            self.eliminators.insert(*slot, n + 1);
        }
        for (position, (c, fields, _, recursive)) in rows.into_iter().enumerate() {
            self.constructors.insert(
                c,
                Constructor {
                    cases,
                    recursive,
                    position,
                    count: ctors.len(),
                    implicit: fields.iter().map(|f| f.2 == Binder::Implicit).collect(),
                },
            );
        }
        self.has_implicits = true;
        Ok(())
    }

    pub(super) fn data_step(&mut self, g: Id, handlers: Id) -> Result<Option<Id>, String> {
        if self.eliminators.is_empty() {
            return Ok(None);
        }
        let App(prefix, s) = self.node(g) else {
            return Ok(None);
        };
        let (head, params) = spine(self, prefix);
        if self.eliminators.get(&head) != Some(&params.len()) {
            return Ok(None);
        }
        let value = self.whnf(s)?;
        let (c, args) = spine(self, value);
        let Some(info) = self.constructors.get(&c) else {
            return Ok(None);
        };
        if !info.cases.contains(&head) || args.len() != info.implicit.len() {
            return Ok(None);
        }
        let (position, count) = (info.position, info.count);
        let recursive = (head == info.cases[2]).then(|| info.recursive.clone());
        let mut h = handlers;
        for _ in 0..position {
            h = self.push(Proj(false, h));
        }
        if position + 1 < count {
            h = self.push(Proj(true, h));
        }
        for &x in &args {
            h = self.push(App(h, x));
        }
        if let Some(fields) = recursive {
            for (i, indices) in fields {
                let mut recur = self.push(App(head, params[0]));
                for mut ty in indices {
                    for j in (0..i).rev() {
                        let actual = self.weaken(args[j], j)?;
                        ty = self.subst(ty, actual)?;
                    }
                    recur = self.push(App(recur, ty));
                }
                let on_child = self.push(App(recur, args[i]));
                let result = self.push(App(on_child, handlers));
                h = self.push(App(h, result));
            }
        }
        Ok(Some(h))
    }
}
