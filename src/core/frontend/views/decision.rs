//! A direct call keeps its own arithmetic decision. A named proof
//! matches by conversion of its conclusion, not by predicate spelling.
use super::{arithmetic, visible, HashMap, Id, Kernel, Node, Program, Term, INT, NAT};
use crate::frontend::{Argument, Clause, Query};
use crate::lf::TYPE;
use crate::number::Word;
use std::sync::Arc;

#[derive(Hash, Eq, PartialEq)]
enum Part {
    With,
    Not,
    Compare(Id),
}

pub(in crate::frontend) const RAW: &str = "$judgment";

struct Formula {
    shape: Vec<Part>,
    operands: Vec<Id>,
}

// Prefix order retains every connective and comparison direction.
// The operator identity fixes the operand sorts. Only the values vary.
fn parts(k: &mut Kernel, t: Id) -> Result<Option<Formula>, String> {
    let mut key = Vec::new();
    let mut fields = Vec::new();
    let mut todo = vec![t];
    while let Some(term) = todo.pop() {
        let id = k.whnf(term)?;
        key.push(match k.node(id) {
            Node::With(a, b) => {
                todo.extend([b, a]);
                Part::With
            }
            Node::Not(x) => {
                todo.push(x);
                Part::Not
            }
            Node::App(f, y) => {
                let Node::App(op, x) = k.node(f) else {
                    return Ok(None);
                };
                if !k.comparison_head(op) {
                    return Ok(None);
                }
                fields.extend([x, y]);
                Part::Compare(op)
            }
            _ => return Ok(None),
        });
    }
    Ok(Some(Formula {
        shape: key,
        operands: fields,
    }))
}

// Projection trials are rewound. No temporary expression or integer
// handle escapes this check; compile from the stable declaration later.
pub(in crate::frontend) fn raw(k: &mut Kernel, t: Id) -> Result<bool, String> {
    Ok(parts(k, t)?.is_some())
}
fn owner(c: &Clause) -> &str {
    if c.name == RAW {
        &c.label
    } else {
        &c.name
    }
}

pub struct Decision {
    group: Id,
    primitive: bool,
    decide: Option<usize>,
    named: Arc<[usize]>,
    template: arithmetic::Template,
    pub fields: Vec<Id>,
    pub cost: usize,
}

impl Decision {
    fn project(
        k: &mut Kernel,
        head: Id,
        arity: usize,
        raw: bool,
    ) -> Result<Option<(Vec<Part>, Self)>, String> {
        let mut kind = k.constant_type(head);
        let mut t = head;
        let mut domains = Vec::new();
        if raw {
            // Raw conclusion slots already follow the declaration's
            // de Bruijn indices. Its original guards remain in the clause.
            for _ in 0..arity {
                k.tick()?;
                let Node::Pi(_, _, body, _) = k.node(kind) else {
                    return Ok(None);
                };
                kind = body;
            }
            t = kind;
        } else {
            // Distinct neutral arguments preserve the mapping to the
            // caller's slots even if the body permutes or omits them.
            for i in 0..arity {
                let Node::Pi(_, domain, body, _) = k.node(kind) else {
                    return Ok(None);
                };
                match k.whnf(domain)? {
                    sort @ (NAT | INT) => domains.push(sort),
                    _ => return Ok(None),
                }
                let x = k.push(Node::Var(i));
                t = k.push(Node::App(t, x));
                kind = body;
            }
            if kind != TYPE {
                return Ok(None);
            }
        }
        let Some(Formula {
            shape: key,
            operands: mut fields,
        }) = parts(k, t)?
        else {
            return Ok(None);
        };
        let template = arithmetic::Template::project(k, arity, domains, &mut fields)?;
        let cost = template.cost() + fields.len();
        Ok(Some((
            key,
            Self {
                group: head,
                primitive: k.comparison_head(head),
                decide: None,
                named: Arc::default(),
                template,
                fields,
                cost,
            },
        )))
    }
    pub fn literal(&self, slot: Id, arg: impl FnOnce(usize) -> Option<Word>) -> Option<Word> {
        if slot < self.template.arity {
            return arg(slot);
        }
        match self.template.nodes[slot] {
            Term::Num(n) | Term::Integer(n) => Some(n),
            _ => None,
        }
    }
    pub fn instantiate(&self, args: &[Id], heap: &mut Vec<Term>, post: impl FnMut(Id)) -> usize {
        self.template.instantiate(args, heap, post)
    }
}

// An operand is fixed only when every named alternative supplies
// that same literal. Learn input constants per owner first so that
// even a large alias body is inspected once, not once per fact.
#[derive(Default)]
struct Fixed(Vec<Option<Word>>);

impl Fixed {
    fn observe(&mut self, values: impl Iterator<Item = Option<Word>>) {
        if self.0.is_empty() {
            self.0.extend(values);
        } else {
            for (old, new) in self.0.iter_mut().zip(values) {
                if *old != new {
                    *old = None;
                }
            }
        }
    }
}

impl Program {
    pub fn operands(&self, name: &str, arity: usize, c: &Clause) -> Option<(&Decision, &Decision)> {
        if self.decisions.is_empty() || !named(c) {
            return None;
        }
        let target = self.decisions.get(name)?;
        let source = self.decisions.get(owner(c))?;
        (target.decide.is_some()
            && target.template.arity == arity
            && source.template.arity == c.head.len()
            && target.group == source.group)
            .then_some((target, source))
    }

    pub fn admits(&self, name: &str, arity: usize, c: &Clause) -> bool {
        c.name == name && c.head.len() == arity || self.operands(name, arity, c).is_some()
    }

    // A single shared list contains the named alternatives for this
    // logical shape. Merge exactly one local decide at its source index.
    pub fn decision_rules(
        &self,
        name: &str,
        arity: usize,
    ) -> Option<(usize, impl Iterator<Item = usize> + '_)> {
        let d = self
            .decisions
            .get(name)
            .filter(|d| d.template.arity == arity)?;
        let decide = d.decide?;
        let cost = d
            .named
            .len()
            .saturating_mul(1 + d.fields.len())
            .saturating_add(arity);
        // A primitive exists before any user declarations. Its synthetic
        // frame is appended so the original clause indices stay stable.
        let i = if d.primitive {
            0
        } else {
            d.named.partition_point(|&r| r < decide)
        };
        let (before, after) = d.named.split_at(i);
        Some((
            cost,
            before
                .iter()
                .copied()
                .chain([decide])
                .chain(after.iter().copied()),
        ))
    }

    pub fn shared_decision(&self, name: &str) -> bool {
        self.decisions.get(name).is_some_and(|d| d.decide.is_some())
    }

    pub fn primitive_proofs(&self, q: &Query) -> Option<&[usize]> {
        let Term::Call(name, _) = &q.nodes[q.root] else {
            return None;
        };
        let plan = self.decisions.get(name)?;
        (q.checked_head && plan.primitive).then_some(&plan.named)
    }

    pub fn positive_premise(&self, rule: usize, slot: Id) -> bool {
        self.positive.contains(&(rule, slot))
    }

    pub fn resolve_decisions(&mut self, k: &mut Kernel) -> Result<(), String> {
        self.share_decisions(k)?;
        let active = self.decisions.values().any(|d| d.primitive);
        // Use the proof spine, never a scan for comparison spellings.
        // Generated arithmetic has no such slot. Untyped rules have no
        // checked constructor, even if the rule uses the same spelling.
        for (rule, c) in self.clauses.iter_mut().enumerate() {
            if c.constructor.is_none() {
                continue;
            }
            for a in &mut c.spine {
                let Argument::Premise(slot) = *a else {
                    continue;
                };
                match &c.nodes[slot] {
                    Term::Call(name, _) if k.lookup(name).is_ok_and(|id| k.comparison_head(id)) => {
                        if self.decisions.contains_key(name) {
                            self.positive.insert((rule, slot));
                        } else {
                            *a = Argument::Decide;
                        }
                    }
                    Term::Apply(..) if active => {
                        self.positive.insert((rule, slot));
                    }
                    _ => (),
                }
            }
        }
        Ok(())
    }

    fn share_decisions(&mut self, k: &mut Kernel) -> Result<(), String> {
        // No constructor can be gained if all calls are decision-only.
        let eligible = |k: &Kernel, c: &Clause| {
            let id = k.lookup(owner(c)).ok()?;
            (c.name == RAW || k.comparison_head(id) || k.definition(id).is_some()).then_some(id)
        };
        if !self
            .clauses
            .iter()
            .any(|c| named(c) && eligible(k, c).is_some())
        {
            return Ok(());
        }

        let mut groups = HashMap::new();
        let mut visited = super::HashSet::new();
        let mut named_rules = HashMap::<Id, Vec<usize>>::new();
        let mut inputs = HashMap::<&str, Fixed>::new();
        for (index, c) in self.clauses.iter().enumerate() {
            if c.constructor.is_none() || !visible(&self.scope, &c.label) {
                continue;
            }
            let name = owner(c);
            if visited.insert(name) {
                let Some(id) = eligible(k, c) else { continue };
                let Some((key, mut plan)) = Decision::project(k, id, c.head.len(), c.name == RAW)?
                else {
                    continue;
                };
                plan.group = *groups.entry(key).or_insert(id);
                self.decisions.insert(name.to_owned(), plan);
            }
            let Some(plan) = self.decisions.get_mut(name) else {
                continue;
            };
            if named(c) {
                named_rules.entry(plan.group).or_default().push(index);
                for _ in &c.head {
                    k.tick()?;
                }
                inputs
                    .entry(name)
                    .or_default()
                    .observe(c.head.iter().map(|&i| match c.nodes[i] {
                        Term::Num(w) | Term::Integer(w) => Some(w),
                        _ => None,
                    }));
            } else {
                plan.decide = Some(index);
            }
        }
        let mut columns = HashMap::<Id, Fixed>::new();
        for (name, fixed) in inputs {
            let plan = &self.decisions[name];
            for _ in &plan.fields {
                k.tick()?;
            }
            columns
                .entry(plan.group)
                .or_default()
                .observe(plan.fields.iter().map(|&i| plan.literal(i, |j| fixed.0[j])));
        }
        // A named proof can project to the primitive even when every
        // declaration used a transparent alias. Supply one decide arm
        // per checked primitive, with a guard that cannot recurse.
        let mut primitives = Vec::new();
        for (shape, group) in groups {
            if let [Part::Compare(op)] = shape.as_slice() {
                if named_rules.contains_key(&group) {
                    primitives.push((*op, group));
                }
            }
        }
        primitives.sort_unstable();
        for (op, group) in primitives {
            let name = k.spelling(op).ok_or("missing primitive")?.to_string();
            let (_, mut plan) =
                Decision::project(k, op, 2, false)?.ok_or("invalid primitive telescope")?;
            plan.group = group;
            plan.decide = Some(self.clauses.len());
            self.decisions.insert(name.clone(), plan);
            self.clauses.push(Clause {
                label: name.clone(),
                name: name.clone(),
                line: 0,
                constructor: Some("decide".into()),
                head: vec![0, 1],
                nodes: vec![Term::Free, Term::Free, Term::Call(name, vec![0, 1])],
                indices: Vec::new(),
                body: vec![2],
                spine: Vec::new(),
            });
        }
        let lists: HashMap<_, Arc<[usize]>> = named_rules
            .into_iter()
            .map(|(id, list)| (id, list.into()))
            .collect();
        self.decisions.retain(|_, plan| {
            let Some(list) = lists.get(&plan.group) else {
                return false;
            };
            // Preserve singleton compilation and census when even one
            // operand rules out all named proofs in this bucket.
            if columns[&plan.group].0.iter().zip(&plan.fields).any(
                |(&x, &i)| matches!((x,plan.literal(i,|_|None)),(Some(a),Some(b)) if !a.same(b)),
            ) {
                return false;
            }
            plan.named = list.clone();
            true
        });
        Ok(())
    }
}

fn named(c: &Clause) -> bool {
    c.constructor.as_deref().is_some_and(|n| n != "decide")
}
