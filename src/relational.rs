//! Bounded LF resolution for indexed judgments with higher-order rules.
//! Premises share the same elaborator. Only the finished object is trusted,
//! after fresh elaboration and a kernel check of its type and usage.
use super::*;
use crate::frontend::{Query, Term};
use crate::synth::Suggestion;

#[derive(Clone)]
enum Work {
    Goal(Id, Vec<Id>, usize),
    Apply(Id, usize),
    Bind(String),
}

struct Answer {
    claim: Id,
    proof: Suggestion,
}

// The ordinary solver handles first-order relations. Use this path
// only for a family with a function parameter or a hypothetical premise.
fn higher(k: &Kernel, objects: &[Id], family: Id) -> bool {
    objects.iter().any(|&c| {
        let mut ty = k.constant_type(c);
        let mut found = false;
        while let Pi(_, a, b, _) = k.node(ty) {
            found |= matches!(k.node(a), Pi(..));
            ty = b;
        }
        found && k.rigid_head(ty) == Some(family)
    })
}

impl Elab<'_> {
    // A constructor clash cannot disappear after solving another hole.
    // Keep stuck computations and unsolved applications for the final check.
    pub(super) fn compatible(&mut self, x: Id, y: Id, d: usize) -> Result<bool, String> {
        let x = self.normal(x, d)?;
        let y = self.normal(y, d)?;
        if let (Num(m), Num(n)) = (self.k.node(x), self.k.node(y)) {
            return Ok(m.same(n));
        }
        // Under an LF binder the parameter itself is rigid. A constructor
        // cannot become that local by solving other indices. Without this
        // clash test, a later failure could recursively try every object
        // constructor as the typing derivation for a fresh variable.
        match (self.k.node(x), self.k.node(y)) {
            (Var(i), Var(j)) => return Ok(i == j),
            (Var(_), _) if self.k.rigid_head(y).is_some() => return Ok(false),
            (_, Var(_)) if self.k.rigid_head(x).is_some() => return Ok(false),
            _ => (),
        }
        if let (Some(a), Some(b)) = (self.k.rigid_head(x), self.k.rigid_head(y)) {
            if a != b {
                return Ok(false);
            }
            if let (App(f, u), App(g, v)) = (self.k.node(x), self.k.node(y)) {
                return Ok(self.compatible(f, g, d)? && self.compatible(u, v, d)?);
            }
        }
        Ok(true)
    }

    fn clause(
        &mut self,
        head: Id,
        ty: Id,
        goal: Id,
        depth: usize,
        todo: &mut Vec<Work>,
    ) -> Result<bool, String> {
        let mut result = ty;
        let mut domains = Vec::new();
        let mut pos = 0;
        while let Pi(_, dom, body, vis) = self.k.node(result) {
            pos += 1;
            let arg = match vis {
                Binder::Implicit => self.fresh(head, pos),
                Binder::Arrow if depth > 0 => {
                    domains.push(dom);
                    TYPE // absent from the codomain of a nondependent arrow
                }
                _ => return Ok(false),
            };
            result = self.k.subst(body, arg)?;
        }
        let d = self.locals.len();
        if !self.compatible(result, goal, d)? {
            return Ok(false);
        }
        self.constrain(result, goal, d)?;
        todo.push(Work::Apply(head, domains.len()));
        for premise in domains.into_iter().rev() {
            todo.push(Work::Goal(premise, self.locals.clone(), depth - 1));
        }
        Ok(true)
    }

    fn resolve(
        &mut self,
        objects: &[Id],
        original: Id,
        mut todo: Vec<Work>,
        mut stack: Vec<Id>,
        left: usize,
    ) -> Result<Option<Answer>, String> {
        while let Some(task) = todo.pop() {
            self.k.tick()?;
            match task {
                Work::Apply(mut f, arity) => {
                    for x in stack.drain(stack.len() - arity..) {
                        f = self.k.push(App(f, x));
                    }
                    stack.push(f);
                }
                Work::Bind(name) => {
                    let body = stack.pop().ok_or("missing LF search body")?;
                    stack.push(self.k.lambda(name, body));
                }
                Work::Goal(goal, mut locals, depth) => {
                    if left == 0 {
                        return Ok(None);
                    }
                    let d = locals.len();
                    let goal = self.normal(goal, d)?;
                    if let Pi(_, dom, body, _) = self.k.node(goal) {
                        if depth == 0 {
                            return Ok(None);
                        }
                        let mut name = format!("hyp{}", d);
                        while self.k.declared(&name) {
                            name.push('\'');
                        }
                        locals.push(dom);
                        todo.push(Work::Bind(name));
                        todo.push(Work::Goal(body, locals, depth - 1));
                        continue;
                    }
                    let Some(family) = self.k.rigid_head(goal) else {
                        return Ok(None);
                    };
                    for idx in 0..d + objects.len() {
                        self.k.tick()?;
                        let mark = self.k.mark();
                        let (head, ty) = if idx < d {
                            let ty = self.k.weaken(locals[d - 1 - idx], idx + 1)?;
                            (self.k.push(Var(idx)), ty)
                        } else {
                            let c = objects[idx - d];
                            (c, self.k.constant_type(c))
                        };
                        let mut result = ty;
                        while let Pi(_, _, b, _) = self.k.node(result) {
                            result = b;
                        }
                        if self.k.rigid_head(result) != Some(family) {
                            self.k.discard_failed(mark);
                            continue;
                        }
                        let holes = self.holes.clone();
                        let pending = self.pending.clone();
                        let solved = self.solved;
                        self.locals = locals.clone();
                        let mut rest = todo.clone();
                        if let Ok(true) = self.clause(head, ty, goal, depth, &mut rest) {
                            if let Ok(Some(found)) =
                                self.resolve(objects, original, rest, stack.clone(), left - 1)
                            {
                                return Ok(Some(found));
                            }
                        }
                        self.k.discard_failed(mark);
                        self.holes = holes;
                        self.pending = pending;
                        self.solved = solved;
                    }
                    return Ok(None);
                }
            }
        }
        let [raw] = stack.as_slice() else {
            return Ok(None);
        };
        let claim = self.copy(original, 0, 0, None, true)?;
        self.k.check_closed(claim, TYPE, false)?;
        let term = elaborate(self.k, &HashSet::new(), *raw, Some(claim))?;
        self.k.check_closed(term, claim, true)?;
        let text = crate::synth::display(self.k, *raw)?;
        Ok(Some(Answer {
            claim,
            proof: Suggestion { term, text },
        }))
    }

    fn solve_family(&mut self, objects: &[Id], goal: Id) -> Result<Option<Answer>, String> {
        let Some(family) = self.k.rigid_head(goal) else {
            return Ok(None);
        };
        if !higher(self.k, objects, family) {
            return Ok(None);
        }
        for depth in 0..=8 {
            let jobs = vec![Work::Goal(goal, Vec::new(), depth)];
            if let Some(found) = self.resolve(objects, goal, jobs, Vec::new(), 96)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    fn pattern_goal(
        &mut self,
        q: &Query,
        i: usize,
        seen: &mut HashMap<usize, Id>,
    ) -> Result<Id, String> {
        self.k.tick()?;
        if let Some(&t) = seen.get(&i) {
            return Ok(t);
        }
        let out = match &q.nodes[i] {
            Term::Free => self.fresh(TYPE, i),
            Term::Num(n) => self.k.push(Num(*n)),
            Term::Call(name, args) => {
                let mut t = self.k.lookup(name)?;
                for &x in args {
                    let arg = self.pattern_goal(q, x, seen)?;
                    t = self.k.push(App(t, arg));
                }
                t
            }
            _ => return Err("not a direct LF query".into()),
        };
        seen.insert(i, out);
        Ok(out)
    }
}

pub fn closed(k: &mut Kernel, objects: &[Id], goal: Id) -> Result<Option<Suggestion>, String> {
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, &[], None);
    Ok(e.solve_family(objects, goal)?.map(|a| a.proof))
}

// Claims have fully instantiated indices. Print implicit arguments in
// braces so the fresh replay elaborator sees exactly that application.
fn claim_text(k: &mut Kernel, t: Id) -> Result<String, String> {
    k.tick()?;
    let mut h = t;
    let mut args = Vec::new();
    while let App(f, x) = k.node(h) {
        args.push(x);
        h = f;
    }
    if !matches!(k.node(h), Const) || args.is_empty() {
        return Ok(k.pretty(t, &mut Vec::new(), 256));
    }
    let mut ty = k.constant_type(h);
    let mut out = k.render(h, 1);
    for x in args.into_iter().rev() {
        let head = k.whnf(ty)?;
        let Pi(_, _, body, vis) = k.node(head) else {
            return Err("bad answer spine".into());
        };
        let text = claim_text(k, x)?;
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
    Ok(out)
}

pub fn answer(
    k: &mut Kernel,
    objects: &[Id],
    q: &Query,
    proof: bool,
    left: &mut usize,
) -> Result<Option<String>, String> {
    if q.all || !q.setup.is_empty() {
        return Ok(None);
    }
    let Term::Call(name, _) = &q.nodes[q.root] else {
        return Ok(None);
    };
    let family = k.lookup(name)?;
    if !higher(k, objects, family) {
        return Ok(None);
    }
    let result = k.trial(left, |k| {
        let written = HashSet::new();
        let mut e = Elab::new(k, &written, &[], None);
        let Ok(goal) = e.pattern_goal(q, q.root, &mut HashMap::new()) else {
            return Ok(String::new());
        };
        let Some(a) = e.solve_family(objects, goal)? else {
            return Ok(String::new());
        };
        let claim = claim_text(e.k, a.claim)?;
        let text = format!("%check {} : {}.\n", a.proof.text, claim);
        crate::lf_parse::check_answer(e.k, q, &text)?;
        Ok(if proof { text } else { format!("{}\n", claim) })
    })?;
    if proof && *left == 0 {
        return Err("certificate search budget exhausted".into());
    }
    Ok((!result.is_empty()).then_some(result))
}
