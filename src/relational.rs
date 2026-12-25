//! Bounded LF resolution for indexed judgments with higher-order rules.
//! Premises share the same elaborator. Only the finished object is trusted,
//! after fresh elaboration and a kernel check of its type and usage.
use crate::elab::{elaborate, matching, Matcher};
use crate::frontend::{Query, Term};
use crate::lf::{Binder, Id, Kernel, Node::*, TYPE};
use crate::synth::Suggestion;
use std::collections::{HashMap, HashSet};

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

fn clause(
    m: &mut Matcher<'_>,
    head: Id,
    ty: Id,
    goal: Id,
    depth: usize,
    scope: usize,
) -> Result<Option<Vec<Id>>, String> {
    let mut result = ty;
    let mut domains = Vec::new();
    let mut pos = 0;
    while let Pi(_, dom, body, vis) = m.kernel().node(result) {
        pos += 1;
        let arg = match vis {
            Binder::Implicit => m.fresh(head, pos, scope),
            Binder::Arrow if depth > 0 => {
                domains.push(dom);
                TYPE // absent from the codomain of a nondependent arrow
            }
            _ => return Ok(None),
        };
        result = m.kernel().subst(body, arg)?;
    }
    Ok(m.constrain(result, goal, scope)?.then_some(domains))
}

fn resolve(
    m: &mut Matcher<'_>,
    objects: &[Id],
    original: Id,
    mut todo: Vec<Work>,
    mut stack: Vec<Id>,
    left: usize,
) -> Result<Option<Answer>, String> {
    while let Some(task) = todo.pop() {
        m.kernel().tick()?;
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
                if left == 0 {
                    return Ok(None);
                }
                let d = locals.len();
                let goal = m.normal(goal, d)?;
                if let Pi(_, dom, body, _) = m.kernel().node(goal) {
                    if depth == 0 {
                        return Ok(None);
                    }
                    let mut name = format!("hyp{}", d);
                    while m.kernel().declared(&name) {
                        name.push('\'');
                    }
                    locals.push(dom);
                    todo.push(Work::Bind(name));
                    todo.push(Work::Goal(body, locals, depth - 1));
                    continue;
                }
                let Some(family) = m.kernel().rigid_head(goal) else {
                    return Ok(None);
                };
                for idx in 0..d + objects.len() {
                    let k = m.kernel();
                    k.tick()?;
                    let ty = if idx < d {
                        locals[d - 1 - idx]
                    } else {
                        k.constant_type(objects[idx - d])
                    };
                    // Weakening cannot change the rigid family, so filter
                    // candidates before allocating terms or copying state.
                    let mut result = ty;
                    while let Pi(_, _, b, _) = k.node(result) {
                        result = b;
                    }
                    if k.rigid_head(result) != Some(family) {
                        continue;
                    }
                    let candidate = m.attempt(|m| {
                        let (head, ty) = if idx < d {
                            let k = m.kernel();
                            (k.push(Var(idx)), k.weaken(ty, idx + 1)?)
                        } else {
                            (objects[idx - d], ty)
                        };
                        let Some(domains) = clause(m, head, ty, goal, depth, d)? else {
                            return Ok(None);
                        };
                        let mut rest = todo.clone();
                        rest.push(Work::Apply(head, domains.len()));
                        for premise in domains.into_iter().rev() {
                            rest.push(Work::Goal(premise, locals.clone(), depth - 1));
                        }
                        resolve(m, objects, original, rest, stack.clone(), left - 1)
                    });
                    if let Ok(Some(found)) = candidate {
                        return Ok(Some(found));
                    }
                }
                return Ok(None);
            }
        }
    }
    let [raw] = stack.as_slice() else {
        return Ok(None);
    };
    let claim = m.finish(original)?;
    m.kernel().check_closed(claim, TYPE, false)?;
    let term = elaborate(m.kernel(), &HashSet::new(), *raw, Some(claim))?;
    m.kernel().check_closed(term, claim, true)?;
    let text = crate::synth::display(m.kernel(), *raw)?;
    Ok(Some(Answer {
        claim,
        proof: Suggestion { term, text },
    }))
}

fn solve_family(m: &mut Matcher<'_>, objects: &[Id], goal: Id) -> Result<Option<Answer>, String> {
    let Some(family) = m.kernel().rigid_head(goal) else {
        return Ok(None);
    };
    if !higher(m.kernel(), objects, family) {
        return Ok(None);
    }
    for depth in 0..=8 {
        let jobs = vec![Work::Goal(goal, Vec::new(), depth)];
        if let Some(found) = resolve(m, objects, goal, jobs, Vec::new(), 96)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

fn pattern_goal(
    m: &mut Matcher<'_>,
    q: &Query,
    i: usize,
    expected: Id,
    seen: &mut HashMap<usize, Id>,
) -> Result<Id, String> {
    m.kernel().tick()?;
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
                let arg = pattern_goal(m, q, x, dom, seen)?;
                ty = m.kernel().subst(body, arg)?;
                t = m.kernel().push(App(t, arg));
            }
            Ok(t)
        }
        _ => Err("not a direct LF query".into()),
    }
}

pub fn closed(k: &mut Kernel, objects: &[Id], goal: Id) -> Result<Option<Suggestion>, String> {
    matching(k, |m| Ok(solve_family(m, objects, goal)?.map(|a| a.proof)))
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
        let candidate = matching(k, |m| {
            let Ok(goal) = pattern_goal(m, q, q.root, TYPE, &mut HashMap::new()) else {
                return Ok(None);
            };
            solve_family(m, objects, goal)
        })?;
        let Some(a) = candidate else {
            return Ok(String::new());
        };
        let claim = claim_text(k, a.claim)?;
        let text = format!("%check {} : {}.\n", a.proof.text, claim);
        crate::lf_parse::check_answer(k, q, &text)?;
        Ok(if proof { text } else { format!("{}\n", claim) })
    })?;
    if proof && *left == 0 {
        return Err("certificate search budget exhausted".into());
    }
    Ok((!result.is_empty()).then_some(result))
}
