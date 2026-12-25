//! Refine a selected nullary constructor against all domains of the
//! original wire. Only the branch owns the bindings and the retry.
use super::{Reader, Structure};
use crate::frontend::{HashMap, HeadIndex, Id, Kernel, Node, Program, Term, View};
use crate::lf::{INT, NAT, TYPE};
use crate::number::Pool;
use std::collections::HashSet;

pub enum SubjectIndices {
    Checked(bool),
    Pending,
    Bind(Vec<(Id, Structure, Option<HeadIndex>)>),
}

impl Program {
    // A free subject may occupy several typed positions. Collect them
    // before committing the candidate, including paths through lists.
    fn subject_domains(
        &self,
        k: &mut Kernel,
        reader: &mut Reader<'_, '_>,
        wire: Id,
        refine: bool,
        coordinates: &mut Vec<Option<Id>>,
        computed: &mut HashSet<Id>,
    ) -> Result<Option<Vec<Id>>, String> {
        let mut domains = Vec::new();
        let mut work = Vec::new();
        let mut visited = HashSet::new();
        let mut sites = Vec::new();
        for node in reader.heap {
            k.tick()?;
            if let Term::Define(out, _) | Term::Calculate(out, _) = node {
                computed.insert(*out);
                continue;
            }
            let Term::Call(name, args) = node else {
                continue;
            };
            sites.clear();
            for (pos, &arg) in args.iter().enumerate() {
                visited.clear();
                work.push((arg, 0));
                while let Some((id, layers)) = work.pop() {
                    k.tick()?;
                    if !visited.insert((id, layers)) {
                        continue;
                    }
                    if id == wire {
                        sites.push((pos, layers));
                        continue;
                    }
                    match &reader.heap[id] {
                        Term::Link(x) => work.push((*x, layers)),
                        Term::Call(name, xs) => {
                            if let Some(View::Argument(i)) = self.view(name, xs.len()) {
                                work.push((xs[*i], layers));
                            }
                        }
                        Term::Cons(_, x, xs) => work.extend([(*xs, layers), (*x, layers + 1)]),
                        _ => (),
                    }
                }
            }
            let Some(&(last, _)) = sites.last() else {
                continue;
            };
            let Ok(head) = k.lookup(name) else { continue };
            let mut ty = k.constant_type(head);
            let mut slots = sites.iter().peekable();
            for (i, &arg) in args[..=last].iter().enumerate() {
                let kind = k.whnf(ty)?;
                let Node::Pi(_, domain, body, _) = k.node(kind) else {
                    return Ok(None);
                };
                while let Some(&(_, layers)) = slots.next_if(|(slot, _)| *slot == i) {
                    let mut ty = domain;
                    for _ in 0..layers {
                        let list = k.whnf(ty)?;
                        let Some(elem) = k.list_element(list) else {
                            return Ok(None);
                        };
                        ty = elem;
                    }
                    domains.push(ty);
                }
                if i == last {
                    break;
                }
                if k.fixed_under(body, 0) {
                    ty = body;
                    continue;
                }
                reader.open = false;
                let fixed = k.fixed_under(domain, 0);
                let value = match reader.term(k, arg, Some(domain), 0)? {
                    Some(t) if fixed => t,
                    // Even a closed argument can require a coercion once
                    // an earlier type argument is known. Do not compare
                    // that syntax until rechecking at its actual domain.
                    _ if refine && (reader.open || !fixed) => {
                        let placeholder = k.push(Node::Var(coordinates.len()));
                        coordinates.push(reader.open.then_some(arg));
                        placeholder
                    }
                    _ => return Ok(None),
                };
                ty = k.subst(body, value)?;
            }
        }
        Ok((!domains.is_empty()).then_some(domains))
    }

    pub fn subject_indices(
        &self,
        k: &mut Kernel,
        p: &mut Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        (wire, rule, refine): (Id, usize, bool),
        left: &mut usize,
    ) -> Result<SubjectIndices, String> {
        k.isolated(left, |k| {
            let mut reader = Reader::new(p, heap, indices, &self.scope);
            let mut coordinates = Vec::new();
            let mut computed = HashSet::new();
            let Some(domains) = self.subject_domains(
                k,
                &mut reader,
                wire,
                refine,
                &mut coordinates,
                &mut computed,
            )?
            else {
                return Ok(SubjectIndices::Pending);
            };
            let Some(ctor) = self.clauses[rule].constructor.as_ref() else {
                return Ok(SubjectIndices::Pending);
            };
            let actual = k.constant_type(k.lookup(ctor)?);
            let mut todo = Vec::new();
            for domain in domains {
                if k.fixed_under(domain, 0) && k.check_closed(domain, TYPE, false).is_err() {
                    k.check_budget()?;
                    return Ok(SubjectIndices::Pending);
                }
                todo.push((domain, actual));
            }
            // As in input coverage, only a rigid disagreement can exclude
            // a constructor. Compare closed subterms by LF conversion.

            let mut known = HashMap::<_, usize>::new();
            let mut equations = Vec::<(Id, Vec<Id>)>::new();
            let mut blocked = false;
            while let Some((goal, value)) = todo.pop() {
                let mut goal = k.whnf(goal)?;
                if k.fixed_under(goal, 0) {
                    if !k.equal(goal, value)? {
                        return Ok(SubjectIndices::Checked(false));
                    }
                    continue;
                }
                if let Node::Var(i) = k.node(goal) {
                    let Some(wire) = coordinates[i] else {
                        blocked = true;
                        continue;
                    };
                    // Only a free input denotes one LF variable. ANF can share
                    // an expression at coordinates of different scalar sorts.
                    let key = (
                        wire,
                        (!matches!(heap[wire], Term::Free) || computed.contains(&wire))
                            .then_some(i),
                    );
                    if let Some(&at) = known.get(&key) {
                        let spellings = &mut equations[at].1;
                        if !k.equal(spellings[0], value)? {
                            return Ok(SubjectIndices::Checked(false));
                        }
                        spellings.push(value);
                    } else {
                        known.insert(key, equations.len());
                        equations.push((wire, vec![value]));
                    }
                    continue;
                }
                let mut value = k.whnf(value)?;
                let (Some(a), Some(b)) = (k.rigid_head(goal), k.rigid_head(value)) else {
                    blocked = true;
                    continue;
                };
                if a != b {
                    return Ok(SubjectIndices::Checked(false));
                }
                while let (Node::App(f, x), Node::App(g, y)) = (k.node(goal), k.node(value)) {
                    k.tick()?;
                    todo.push((x, y));
                    goal = f;
                    value = g;
                }
                if goal != value {
                    return Ok(SubjectIndices::Checked(false));
                }
            }
            if equations.is_empty() {
                return Ok(if blocked {
                    SubjectIndices::Pending
                } else {
                    SubjectIndices::Checked(true)
                });
            }
            let mut rows = Vec::new();
            for (slot, spellings) in equations {
                // Equal indices can expose different public names. Try the
                // spellings actually supplied by this declaration in order.
                let mut selected = None;
                for value in spellings {
                    let Some(shape) = self.closed_value(k, value, 1)? else {
                        continue;
                    };
                    if shape.private.is_empty()
                        && !shape.nodes.iter().any(|t| matches!(t, Term::Pending))
                    {
                        selected = Some((value, shape));
                        break;
                    }
                    selected.get_or_insert((value, shape));
                }
                let Some((value, mut shape)) = selected else {
                    return Ok(SubjectIndices::Pending);
                };
                for node in &mut shape.nodes {
                    match node {
                        Term::Num(n) | Term::Integer(n) => {
                            *n = super::super::import_number(k, p, *n)?
                        }
                        Term::Link(_) => return Ok(SubjectIndices::Pending),
                        _ => (),
                    }
                }
                // A constructor can determine the domain selector of
                // a shared arithmetic expression as well as its value.
                let sort = match k.whnf(value)? {
                    NAT => Some(HeadIndex::NatType),
                    INT => Some(HeadIndex::IntType),
                    _ => None,
                };
                rows.push((slot, shape, sort));
            }
            Ok(SubjectIndices::Bind(rows))
        })
    }
}
