//! Bounded LF resolution for indexed judgments with higher-order rules.
//! Premises share the same elaborator. Only the finished object is trusted,
//! after fresh elaboration and a kernel check of its type and usage.
use crate::elab::{elaborate, matching, Matcher};
use crate::frontend::{Program, Query, Term};
use crate::lf::{Binder, Id, Kernel, Node::*, TYPE};
use crate::synth::Suggestion;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

#[derive(Clone)]
enum Work {
    Goal(Id, Rc<Vec<Id>>, usize),
    Select(Goal),
    Apply(Id, usize),
    Bind(String),
}

type Accept<'a, T> = dyn FnMut(&mut Kernel, Id, Suggestion) -> Result<Option<T>, String> + 'a;

// The ordinary solver handles first-order relations. Use this path
// only for a family with a function parameter or a hypothetical premise.
fn higher(k: &Kernel, object: Id, family: Id) -> bool {
    let mut ty = k.constant_type(object);
    let mut found = false;
    while let Pi(_, mut a, b, vis) = k.node(ty) {
        if matches!(k.node(a), Pi(..)) {
            // Predicate-valued callback parameters lower to ordinary
            // applications. An unused variable stays open in the proof
            // spine. A hypothetical premise always needs a derivation.
            while let Pi(_, _, tail, _) = k.node(a) {
                a = tail;
            }
            found |= vis == Binder::Arrow || (a != TYPE && !k.fixed_under(b, 0));
        }
        ty = b;
    }
    found && k.rigid_head(ty) == Some(family)
}

fn clause(
    m: &mut Matcher<'_>,
    head: Id,
    ty: Id,
    goal: Id,
    scope: usize,
) -> Result<Option<Vec<Id>>, String> {
    let mut result = ty;
    let mut domains = Vec::new();
    let mut pos = 0;
    while let Pi(_, dom, body, vis) = m.kernel().node(result) {
        pos += 1;
        let arg = match vis {
            Binder::Implicit => m.fresh(head, pos, scope),
            Binder::Arrow => {
                domains.push(dom);
                TYPE // absent from the codomain of a nondependent arrow
            }
            Binder::Named(_) => return Err("unsupported explicit LF argument".into()),
        };
        result = m.kernel().subst(body, arg)?;
    }
    if !m.constrain(result, goal, scope)? {
        return Ok(None);
    }
    if domains.is_empty() && pos != 0 && m.solved_clash(result, goal, scope)? {
        return Ok(None);
    }
    Ok(Some(domains))
}

#[derive(Default)]
struct Frontier {
    truncated: bool,
    unresolved: bool,
}

// A goal resumes at the next local or declaration. All term IDs saved
// here belong to the prefix protected by the matching alternative.
#[derive(Clone)]
struct Goal {
    term: Id,
    family: Id,
    locals: Rc<Vec<Id>>,
    depth: usize,
    next: usize,
}

fn resolve<T>(
    m: &mut Matcher<'_>,
    objects: &[Id],
    original: Id,
    limit: usize,
    search: &mut Frontier,
    accept: &mut Accept<'_, T>,
) -> Result<Option<T>, String> {
    let mut todo = vec![Work::Goal(original, Default::default(), limit)];
    let mut stack = Vec::<Id>::new();
    let mut choices = Vec::new();
    loop {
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
                    let d = locals.len();
                    let Ok(goal) = m.normal(goal, d) else {
                        search.unresolved = true;
                        break;
                    };
                    if let Pi(_, dom, body, _) = m.kernel().node(goal) {
                        if depth == 0 {
                            search.truncated = true;
                            break;
                        }
                        let mut name = format!("hyp{}", d);
                        while m.kernel().declared(&name) {
                            m.kernel().tick()?;
                            name.push('\'');
                        }
                        Rc::make_mut(&mut locals).push(dom);
                        todo.push(Work::Bind(name));
                        todo.push(Work::Goal(body, locals, depth - 1));
                    } else if let Some(family) = m.kernel().rigid_head(goal) {
                        todo.push(Work::Select(Goal {
                            term: goal,
                            family,
                            locals,
                            depth,
                            next: 0,
                        }));
                    } else {
                        search.unresolved = true;
                        break;
                    }
                }
                Work::Select(mut goal) => {
                    let d = goal.locals.len();
                    let mut chosen = false;
                    while goal.next < d + objects.len() {
                        let idx = goal.next;
                        goal.next += 1;
                        let k = m.kernel();
                        k.tick()?;
                        let ty = if idx < d {
                            goal.locals[d - idx - 1]
                        } else {
                            k.constant_type(objects[idx - d])
                        };
                        let mut result = ty;
                        while let Pi(_, _, body, _) = k.node(result) {
                            result = body;
                        }
                        if k.rigid_head(result) != Some(goal.family) {
                            continue;
                        }
                        m.save()?;
                        let candidate = (|| {
                            let (head, ty) = if idx < d {
                                let k = m.kernel();
                                (k.push(Var(idx)), k.weaken(ty, idx + 1)?)
                            } else {
                                (objects[idx - d], ty)
                            };
                            clause(m, head, ty, goal.term, d).map(|ds| ds.map(|ds| (head, ds)))
                        })();
                        match candidate {
                            Ok(Some((head, domains))) if domains.len() <= goal.depth => {
                                // Charge the restored continuation once at capture.
                                for _ in 0..todo.len() + stack.len() {
                                    m.kernel().tick()?;
                                }
                                choices.push((goal.clone(), todo.clone(), stack.clone()));
                                todo.push(Work::Apply(head, domains.len()));
                                for (i, premise) in domains.into_iter().rev().enumerate() {
                                    todo.push(Work::Goal(
                                        premise,
                                        goal.locals.clone(),
                                        goal.depth - 1 - i,
                                    ));
                                }
                                chosen = true;
                                break;
                            }
                            Ok(Some(_)) => search.truncated = true,
                            Ok(None) => (),
                            Err(_) => search.unresolved = true,
                        }
                        m.reject()?;
                        m.kernel().check_budget()?;
                    }
                    if !chosen {
                        break;
                    }
                }
            }
            if todo.is_empty() {
                let [raw] = stack.as_slice() else {
                    return Err("missing LF search result".into());
                };
                match complete(m, original, *raw) {
                    Ok(Some((claim, term))) => {
                        // A finished proof still has to replay against the source.
                        // Propagate checker errors, including its independent limit.
                        if let Some(answer) = accept(m.kernel(), claim, term)? {
                            return Ok(Some(answer));
                        }
                        search.unresolved = true;
                    }
                    Ok(None) => (),
                    Err(_) => search.unresolved = true,
                }
            }
        }
        m.kernel().check_budget()?;
        let Some((goal, rest, values)) = choices.pop() else {
            return Ok(None);
        };
        m.reject()?;
        todo = rest;
        stack = values;
        todo.push(Work::Select(goal));
    }
}

fn complete(
    m: &mut Matcher<'_>,
    original: Id,
    raw: Id,
) -> Result<Option<(Id, Suggestion)>, String> {
    let claim = m.finish(original)?;
    m.kernel().check_closed(claim, TYPE, false)?;
    let term = elaborate(m.kernel(), &HashSet::new(), raw, Some(claim))?;
    if m.kernel().check_closed(term, claim, true).is_err() {
        m.kernel().check_budget()?;
        return Ok(None);
    }
    let text = crate::synth::display(m.kernel(), raw)?;
    Ok(Some((claim, Suggestion { term, text })))
}

fn solve_family<T>(
    m: &mut Matcher<'_>,
    objects: &[Id],
    goal: Id,
    unresolved: &mut bool,
    mut accept: impl FnMut(&mut Kernel, Id, Suggestion) -> Result<Option<T>, String>,
) -> Result<Option<T>, String> {
    let Some(family) = m.kernel().rigid_head(goal) else {
        return Ok(None);
    };
    if !objects.iter().any(|&id| higher(m.kernel(), id, family)) {
        return Ok(None);
    }
    // A head has depth one. Each lambda and each binary application
    // adds one layer to its body or argument in reconstructed evidence.
    let mut depth = 1;
    loop {
        let mut pass = Frontier::default();
        let found = m.attempt(|m| resolve(m, objects, goal, depth - 1, &mut pass, &mut accept))?;
        if found.is_some() {
            return Ok(found);
        }
        if !pass.truncated || depth == crate::lf::MAX_CHECK_DEPTH {
            *unresolved |= pass.unresolved || pass.truncated;
            return Ok(None);
        }
        depth = (depth * 2).min(crate::lf::MAX_CHECK_DEPTH);
    }
}

fn pattern_goal(
    m: &mut Matcher<'_>,
    q: &Query,
    i: usize,
    expected: Id,
    seen: &mut HashMap<usize, Id>,
    remaining: usize,
) -> Result<Id, String> {
    m.kernel().tick()?;
    let Some(depth) = remaining.checked_sub(1) else {
        return Err("LF query exceeds the reconstruction depth".into());
    };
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
                let arg = pattern_goal(m, q, x, dom, seen, depth)?;
                ty = m.kernel().subst(body, arg)?;
                t = m.kernel().push(App(t, arg));
            }
            Ok(t)
        }
        _ => Err("not a direct LF query".into()),
    }
}

pub fn closed(k: &mut Kernel, objects: &[Id], goal: Id) -> Result<Option<Suggestion>, String> {
    matching(k, |m| {
        solve_family(m, objects, goal, &mut false, |_, _, proof| Ok(Some(proof)))
    })
}

// Preserve written indices where possible. Only an erased implicit may
// infer a private argument, and replay must reconstruct the original claim.
fn claim_text(
    k: &mut Kernel,
    t: Id,
    query: &Query,
    hidden: &mut bool,
    remaining: usize,
) -> Result<Option<String>, String> {
    k.tick()?;
    let Some(depth) = remaining.checked_sub(1) else {
        return Err("LF answer exceeds the reconstruction depth".into());
    };
    let mut h = t;
    let mut args = Vec::new();
    while let App(f, x) = k.node(h) {
        args.push(x);
        h = f;
    }
    if k.spelling(h).is_some_and(|name| !query.in_scope(name)) {
        *hidden = true;
        return Ok(None);
    }
    if !matches!(k.node(h), Const) || args.is_empty() {
        return Ok(Some(k.pretty(t, &mut Vec::new(), 256)));
    }
    let mut ty = k.constant_type(h);
    let mut out = k.render(h, 1);
    let mut omitted = false;
    for x in args.into_iter().rev() {
        let head = k.whnf(ty)?;
        let Pi(q, _, body, vis) = k.node(head) else {
            return Err("bad answer spine".into());
        };
        let text = claim_text(k, x, query, hidden, depth)?;
        // Braces always select the next implicit field. After a gap
        // the rest of that run must also be reconstructed by LF.
        omitted = vis == Binder::Implicit && (omitted || text.is_none());
        if omitted {
            if q != crate::usage::Qty::Zero {
                return Ok(None);
            }
            ty = k.subst(body, x)?;
            continue;
        }
        let Some(text) = text else {
            return Ok(None);
        };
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
    Ok(Some(out))
}

pub enum Resolution {
    Answer(String),
    FirstOrder,
    Incomplete,
}

// A missing or incomplete clause still cannot apply across a rigid
// constructor clash. Use the checked declaration IDs on the original
// spines. A per-clause realignment may change the caller's coordinates.
fn excluded(k: &Kernel, program: &Program, q: &Query, args: &[Id], object: Id) -> bool {
    if q.plans().is_some() || !q.setup.is_empty() {
        return false;
    }
    let mut ty = k.constant_type(object);
    while let Pi(_, _, body, _) = k.node(ty) {
        ty = body;
    }
    let mut clash = false;
    for &slot in args.iter().rev() {
        let App(head, field) = k.node(ty) else {
            return false;
        };
        if let Term::Call(name, _) = &q.pattern()[slot] {
            if let (Some(a), Some(b)) = (k.rigid_head(field), program.rigid_head(name)) {
                clash |= a != b;
            }
        }
        ty = head;
    }
    clash && matches!(k.node(ty), Const)
}

// The scalar projection can retain a blocked premise or index as an
// explicit suspension. Its other fields and guards may still refute the
// branch. Only that projection knows which suspensions are reachable.
pub fn needs_resolution(k: &Kernel, objects: &[Id], program: &Program, q: &Query) -> bool {
    let Term::Call(name, args) = &q.pattern()[q.root] else {
        return false;
    };
    let Ok(family) = k.lookup(name) else {
        return false;
    };
    objects.iter().copied().any(|id| {
        higher(k, id, family)
            && !excluded(k, program, q, args, id)
            && !program.clauses.iter().any(|c| {
                c.name == *name
                    && c.head.len() == args.len()
                    && c.constructor.as_deref() == k.spelling(id)
                    && c.head
                        .iter()
                        .chain(&c.body)
                        .any(|&i| matches!(c.nodes[i], Term::Pending))
            })
    })
}

pub fn answer(
    k: &mut Kernel,
    objects: &[Id],
    program: &Program,
    q: &Query,
    proof: bool,
    witness: bool,
    left: &mut usize,
) -> Result<Resolution, String> {
    let Term::Call(name, args) = &q.pattern()[q.root] else {
        return Ok(Resolution::FirstOrder);
    };
    let family = k.lookup(name)?;
    if !objects.iter().any(|&id| higher(k, id, family)) {
        return Ok(Resolution::FirstOrder);
    }
    let mut hidden = false;
    let mut incomplete = q.all || !q.setup.is_empty();
    let result = if incomplete {
        String::new()
    } else {
        k.trial(left, |k| {
            let candidate = matching(k, |m| {
                let Ok(goal) = pattern_goal(
                    m,
                    q,
                    q.root,
                    TYPE,
                    &mut HashMap::new(),
                    crate::lf::MAX_CHECK_DEPTH,
                ) else {
                    m.kernel().check_budget()?;
                    incomplete = true;
                    return Ok(None);
                };
                solve_family(
                    m,
                    objects,
                    goal,
                    &mut incomplete,
                    |k, original, proposal| {
                        let Some(claim) =
                            claim_text(k, original, q, &mut hidden, crate::lf::MAX_CHECK_DEPTH)?
                        else {
                            return Ok(None);
                        };
                        if !proof && !witness && !hidden {
                            let same = crate::lf_parse::check_resolved(
                                k,
                                q,
                                &claim,
                                original,
                                proposal.term,
                                &proposal.text,
                            )?;
                            return Ok(same.then(|| format!("{claim}\n")));
                        }
                        let text = format!("%check {} : {}.\n", proposal.text, claim);
                        let same = crate::lf_parse::read_answer(k, q, &text, |k, goal| {
                            k.equal(original, goal)
                        })?;
                        Ok(same.then(|| {
                            if proof {
                                text
                            } else if witness {
                                format!("{claim}\n  {text}")
                            } else {
                                format!("{claim}\n")
                            }
                        }))
                    },
                )
            })?;
            Ok(candidate.unwrap_or_default())
        })?
    };
    if (hidden || incomplete)
        && result.is_empty()
        && !program
            .clauses
            .iter()
            .any(|c| c.name == *name && c.head.len() == args.len())
    {
        return if proof {
            Err("no ground certificate found".into())
        } else {
            Ok(Resolution::Answer("unresolved\n".into()))
        };
    }
    if proof && *left == 0 {
        return Err("certificate search budget exhausted".into());
    }
    Ok(if !result.is_empty() {
        Resolution::Answer(result)
    } else if hidden || incomplete && needs_resolution(k, objects, program, q) {
        Resolution::Incomplete
    } else {
        Resolution::FirstOrder
    })
}
