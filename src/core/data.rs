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

// Both evaluators select the same method. Only induction needs a copy
// of the child indices while the evaluator mutates its arena.
pub(super) struct Method {
    position: usize,
    count: usize,
    pub(super) recursive: Option<Vec<(usize, Vec<Id>)>>,
}

impl Method {
    // The final arm is the tail itself. Every other arm takes the left
    // projection after skipping one right projection per older sibling.
    pub(super) fn route(&self) -> impl Iterator<Item = bool> {
        std::iter::repeat_n(false, self.position)
            .chain((self.position + 1 < self.count).then_some(true))
    }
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
        let name = self.spelling(family).unwrap().to_string();
        self.close_data_named(family, ctors, &name).map(|_| ())
    }

    // Compiler-generated families keep their eliminators private.
    pub(crate) fn close_data_named(
        &mut self,
        family: Id,
        ctors: &[Id],
        name: &str,
    ) -> Result<[Id; 3], String> {
        if ctors.is_empty() {
            return Err("expected at least one constructor".to_string());
        }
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
        Ok(cases)
    }

    pub(super) fn case_method(&self, head: Id, ctor: Id, arity: usize) -> Option<Method> {
        let info = self.constructors.get(&ctor)?;
        if !info.cases.contains(&head) || arity != info.implicit.len() {
            return None;
        }
        Some(Method {
            position: info.position,
            count: info.count,
            recursive: (head == info.cases[2]).then(|| info.recursive.clone()),
        })
    }

    // Exactly the motive and declared indices precede a demanded subject.
    fn eliminator_prefix(&self, prefix: Id) -> Option<(Id, Vec<Id>)> {
        let (head, params) = spine(self, prefix);
        (self.eliminators.get(&head) == Some(&params.len())).then_some((head, params))
    }

    // Checked projection traverses the supplied arguments in application
    // order. Charge each edge before extending the scratch buffer.
    pub(crate) fn read_spine(&mut self, mut t: Id, args: &mut Vec<Id>) -> Result<Id, String> {
        args.clear();
        while let App(f, x) = self.node(t) {
            self.tick()?;
            args.push(x);
            t = f;
        }
        args.reverse();
        Ok(t)
    }

    // The subject follows the motive and family indices, with at least
    // one argument (the handlers) to its right.
    pub(crate) fn subject_slot(&self, head: Id, arity: usize) -> Option<usize> {
        let slot = *self.eliminators.get(&head)?;
        (arity >= slot + 2).then_some(slot)
    }

    // Follow only the subjects of saturated, registered eliminators.
    // Reducing an outer case can expose a second case whose subject
    // becomes a wire only after choosing the first branch.
    pub(crate) fn data_subject(&mut self, mut term: Id) -> Result<Option<(Id, usize)>, String> {
        let mut args = Vec::new();
        while let App(..) = self.node(term) {
            // The registered prefix fixes the subject slot. An eliminator
            // returning a function may be applied again after its handlers.
            let head = self.read_spine(term, &mut args)?;
            let Some(slot) = self.subject_slot(head, args.len()) else {
                break;
            };
            term = self.whnf(args[slot])?;
            if let Var(slot) = self.node(term) {
                return Ok(Some((head, slot)));
            }
        }
        Ok(None)
    }

    pub fn nullary_method(&self, head: Id, name: &str) -> Option<(usize, usize)> {
        let method = self.case_method(head, self.global(name)?, 0)?;
        Some((method.position, method.count))
    }

    pub(super) fn data_step(&mut self, g: Id, handlers: Id) -> Result<Option<Id>, String> {
        if self.eliminators.is_empty() {
            return Ok(None);
        }
        let App(prefix, s) = self.node(g) else {
            return Ok(None);
        };
        let Some((head, params)) = self.eliminator_prefix(prefix) else {
            return Ok(None);
        };
        #[cfg(all(test, feature = "bench"))]
        let pending = self.observed_case.is_none();
        let value = self.whnf(s)?;
        #[cfg(all(test, feature = "bench"))]
        self.retain_frame(pending, method::Frame::Subject(prefix, handlers));
        let (c, args) = spine(self, value);
        let Some(method) = self.case_method(head, c, args.len()) else {
            return Ok(None);
        };
        let mut h = handlers;
        for left in method.route() {
            h = self.push(Proj(left, h));
        }
        for &x in &args {
            h = self.push(App(h, x));
        }
        if let Some(fields) = method.recursive {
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
        #[cfg(all(test, feature = "bench"))]
        self.record_case(prefix, value, handlers, h);
        Ok(Some(h))
    }
}

#[cfg(all(test, feature = "bench"))]
#[path = "../../tests/bench/method.rs"]
pub(super) mod method;

#[test]
fn only_saturated_registered_cases_select_methods() -> Result<(), String> {
    use crate::lf_parse::Parser;
    let mut k = Kernel::new(100_000);
    let signature = "%data token : type where
          put : nat -o token
          empty : token\n\
        %data other : type where
          unrelated : nat -o other\n\
        box : nat -o token = put\n\
        wrap : nat -o token = box\n\
        opaque : nat -o token\n\
        h : (nat -o nat) & nat\n\
        target : type = nat -o nat";
    let mut parser = Parser::new(signature)?;
    parser.run(&mut k, false)?;
    let case = k.lookup("token_case")?;
    let ctor = k.lookup("put")?;
    // Same position in a different family, and the right constructor at
    // the wrong arity, must both be ineligible.
    assert!(k.case_method(case, k.lookup("unrelated")?, 1).is_none());
    assert!(k.case_method(case, ctor, 0).is_none());
    assert!(k.case_method(case, ctor, 2).is_none());
    let ty = k.lookup("target")?;
    let direct = parser.witness(&mut k, "use", ty, "use = x => fst h x")?;
    for (name, same) in [("put", true), ("wrap", true), ("opaque", false)] {
        let text = format!("use = x => token_case {{nat}} ({name} x) h");
        let source = parser.witness(&mut k, "use", ty, &text)?;
        assert_eq!(k.syntax_equal(source, direct)?, same);
        assert_eq!(k.equal(source, direct)?, same);
        let normal = k.normal(source, ty, true)?.term;
        assert_eq!(k.equal(normal, direct)?, same);
    }
    Ok(())
}
