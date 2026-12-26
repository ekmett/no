//! A direct call keeps its own arithmetic decision. A named proof
//! matches by conversion of its conclusion, not by predicate spelling.
use super::{arithmetic, visible, HashMap, Id, Kernel, Node, Program, Term};
use crate::frontend::{aliases, Argument, Clause, Frame, Query};
use crate::lf::TYPE;
use crate::number::Word;
use std::sync::Arc;

#[derive(Clone, Copy, Hash, Eq, PartialEq)]
pub(super) enum Part {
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

pub(super) fn operands(k: &mut Kernel, t: Id) -> Result<Option<Vec<Id>>, String> {
    Ok(parts(k, t)?.map(|f| f.operands))
}

// Projection trials are rewound. No temporary expression or integer
// handle escapes this check; compile from the stable declaration later.
pub(in crate::frontend) fn raw(k: &mut Kernel, t: Id) -> Result<bool, String> {
    Ok(parts(k, t)?.is_some())
}
fn owner(c: &Clause) -> &str {
    if c.name == RAW {
        c.identity()
    } else {
        &c.name
    }
}

pub struct Decision {
    group: Id,
    primitive: bool,
    decide: Option<usize>,
    extendable: bool,
    pub(super) recovered: bool,
    extra_only: bool,
    introductions: Vec<usize>,
    named: Arc<[usize]>,
    pub(super) template: arithmetic::Template,
    pub(super) compound: Option<Vec<Part>>,
    pub fields: Vec<Id>,
    pub cost: usize,
}

impl Decision {
    // An introduction can need the same opaque value as its caller.
    // Recover visible closed values and rigid applications. A link
    // to an open input is a caller slot, not a fresh pattern variable.
    fn caller_fields(
        &mut self,
        k: &mut Kernel,
        name: &str,
        scope: &super::Scope,
    ) -> Result<(), String> {
        if !self
            .fields
            .iter()
            .any(|&i| matches!(self.template.nodes[i], Term::Pending))
        {
            return Ok(());
        }
        let mut t = k.lookup(name)?;
        for i in 0..self.template.arity {
            k.tick()?;
            let arg = k.push(Node::Var(i));
            t = k.push(Node::App(t, arg));
        }
        let Some(formula) = parts(k, t)? else {
            return Ok(());
        };
        for (slot, t) in self.fields.iter_mut().zip(formula.operands) {
            if !matches!(self.template.nodes[*slot], Term::Pending) {
                continue;
            }
            let exposed = k.whnf(t)?;
            let (term, depth) = if k.rigid_head(exposed).is_some() {
                (exposed, 0)
            } else if k.fixed_under(t, 0) {
                (t, 1)
            } else {
                continue;
            };
            let mut b = super::Builder::default();
            let root = b.lower(k, scope, term, depth)?;
            if b.nodes.iter().any(|node| match node {
                Term::Pending => true,
                Term::Link(i) => *i >= self.template.arity,
                Term::Call(f, _) => !visible(scope, f),
                _ => false,
            }) {
                continue;
            }
            let off = self.template.nodes.len();
            self.template
                .nodes
                .extend(b.nodes.into_iter().map(|n| match n {
                    Term::Link(_) => n,
                    // All scalar lowering shares the natural wire.
                    // The checked comparison restores the widening.
                    Term::Call(f, args) if f == "of_nat" && args.len() == 1 => {
                        Term::Link(args[0] + off)
                    }
                    _ => n.shift(off),
                }));
            *slot = off + root;
            self.recovered = true;
        }
        Ok(())
    }

    fn project(
        k: &mut Kernel,
        head: Id,
        arity: usize,
        raw: Option<Id>,
    ) -> Result<Option<(Vec<Part>, Self)>, String> {
        let mut kind = raw.unwrap_or_else(|| k.constant_type(head));
        let mut t = head;
        let mut domains = Vec::new();
        if raw.is_some() {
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
            // A nonscalar input can still determine a numeric operand.
            for i in 0..arity {
                let Node::Pi(_, domain, body, _) = k.node(kind) else {
                    return Ok(None);
                };
                domains.push(k.whnf(domain)?);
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
        let template = arithmetic::Template::project(k, arity, domains, &mut fields, true)?;
        let cost = template.cost() + fields.len();
        Ok(Some((
            key,
            Self {
                group: head,
                primitive: k.comparison_head(head),
                compound: None,
                decide: None,
                extendable: false,
                recovered: false,
                extra_only: false,
                introductions: Vec::new(),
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
            .saturating_add(d.introductions.len())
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
                .chain((!d.extra_only).then_some(decide))
                .chain(after.iter().copied())
                .chain(d.introductions.iter().copied()),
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

    // Keep flattened arithmetic guards unless a visible source can
    // supply a whole judgment or evidence for an introduction.
    fn compound_calls(
        &mut self,
        k: &mut Kernel,
        groups: &mut HashMap<Vec<Part>, Id>,
        producers: &Producers<'_>,
    ) -> Result<(), String> {
        let mut compiled = HashMap::new();
        for index in 0..self.clauses.len() {
            let c = &self.clauses[index];
            if !named(c)
                || !visible(&self.scope, &c.label)
                || !c.spine.iter().any(|a| matches!(a, Argument::Decide))
            {
                continue;
            }
            let label = c.label.clone();
            let line = c.line;
            let ty = self
                .projections
                .get(c.identity())
                .map(|p| p.ty)
                .unwrap_or(k.constant_type(k.lookup(&label)?));
            let ty = aliases::premises(k, ty)?;
            let mut rest = ty;
            let mut calls = HashMap::new();
            for i in 0..self.clauses[index].spine.len() {
                k.tick()?;
                let Node::Pi(_, domain, body, _) = k.node(rest) else {
                    break;
                };
                rest = body;
                if !matches!(self.clauses[index].spine[i], Argument::Decide) {
                    continue;
                }
                let Some(Formula { shape, operands }) = parts(k, domain)? else {
                    continue;
                };
                let active = producers.extends(k, &shape, |k, j| match k.node(operands[j]) {
                    Node::Num(n) | Node::Integer(n) => Some(n),
                    _ => None,
                })?;
                let group = match groups.get(&shape) {
                    Some(&id) if active || producers.whole.contains_key(&id) => id,
                    None if active => {
                        let id = groups.len();
                        groups.insert(shape.clone(), id);
                        id
                    }
                    _ => continue,
                };
                // LF conversion cancels double negation. Reuse the
                // primitive itself, including its decision weight.
                if let [Part::Compare(op)] = shape.as_slice() {
                    let name = k.spelling(*op).ok_or("missing primitive")?;
                    calls.insert(i, (name.to_owned(), operands));
                    continue;
                }
                let name = match compiled.entry((group, active)) {
                    std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                    std::collections::hash_map::Entry::Vacant(e) => {
                        let name = format!("$judgment{}", self.clauses.len());
                        let (clause, mut plan) = compound(k, &name, &shape, operands.len(), group)?;
                        plan.decide = Some(self.clauses.len());
                        self.clauses.push(clause);
                        plan.extendable = active;
                        self.decisions.insert(name.clone(), plan);
                        e.insert(name)
                    }
                };
                calls.insert(i, (name.clone(), operands));
            }
            if !calls.is_empty() {
                let mut projected = Program::default();
                projected.project_clause(k, ty, line, &label, true, &calls)?;
                let mut replacement = projected.clauses.pop().ok_or("invalid compound premise")?;
                replacement.constructor = self.clauses[index].constructor.clone();
                self.clauses[index] = replacement;
            }
        }
        Ok(())
    }

    fn share_decisions(&mut self, k: &mut Kernel) -> Result<(), String> {
        // No constructor can be gained if all calls are decision-only.
        let eligible = |k: &Kernel, c: &Clause| {
            let id = k
                .lookup(if c.name == RAW { &c.label } else { &c.name })
                .ok()?;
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
                let Some((key, mut plan)) = Decision::project(
                    k,
                    id,
                    c.head.len(),
                    (c.name == RAW).then(|| {
                        self.projections
                            .get(c.identity())
                            .map_or_else(|| k.constant_type(id), |p| p.ty)
                    }),
                )?
                else {
                    continue;
                };
                let next = groups.len();
                plan.group = *groups.entry(key).or_insert(next);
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
        if !columns.is_empty() {
            let producers = Producers::new(k, &groups, &columns)?;
            let shapes: HashMap<_, _> = groups.iter().map(|(shape, &id)| (id, shape)).collect();
            for index in 0..self.clauses.len() {
                let name = &self.clauses[index].name;
                let Some(plan) = self.decisions.get_mut(name) else {
                    continue;
                };
                if plan.decide == Some(index)
                    && producers.extends(k, shapes[&plan.group], |_, j| {
                        plan.literal(plan.fields[j], |_| None)
                    })?
                {
                    plan.extendable = true;
                    plan.caller_fields(k, name, &self.scope)?;
                }
            }
            self.compound_calls(k, &mut groups, &producers)?;
        }
        // A named proof can project to the primitive even when every
        // declaration used a transparent alias. Supply one decide arm
        // per checked primitive, with a guard that cannot recurse.
        let mut primitives = Vec::new();
        for (shape, &group) in &groups {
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
                Decision::project(k, op, 2, None)?.ok_or("invalid primitive telescope")?;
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
                returned: Vec::new(),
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
                return plan.extendable;
            };
            // Preserve singleton compilation and census when even one
            // operand rules out all named proofs in this bucket.
            if columns[&plan.group].0.iter().zip(&plan.fields).any(
                |(&x, &i)| matches!((x,plan.literal(i,|_|None)),(Some(a),Some(b)) if !a.same(b)),
            ) {
                return plan.extendable;
            }
            plan.named = list.clone();
            true
        });
        self.introductions(k, groups, &lists)
    }
}

fn named(c: &Clause) -> bool {
    c.constructor.as_deref().is_some_and(|n| n != "decide")
}

// One private call per shape. The formal fields are exactly the two
// operands of each comparison in preorder. Only the decide arm unfolds
// the connectives, using the same guard lowering as a direct premise.
fn compound(
    k: &mut Kernel,
    name: &str,
    shape: &[Part],
    arity: usize,
    group: Id,
) -> Result<(Clause, Decision), String> {
    let mut fields: Vec<_> = (0..arity).map(|i| k.push(Node::Var(i))).collect();
    let term = assemble(k, shape, &fields)?;
    let mut f = Frame {
        checked: true,
        binders: (0..arity).rev().map(Some).collect(),
        nodes: vec![Term::Free; arity],
        ..Frame::default()
    };
    let mut body = Vec::new();
    f.decision(k, term, &mut body)
        .ok_or("invalid compound decision")?;
    // Structural equality can compare neutral fields of a named
    // proof. An arithmetic decision still needs actual numbers.
    for slot in 0..arity {
        body.push(f.put(Term::Call("$integer".into(), vec![slot])));
    }
    let clause = Clause {
        label: "decide".into(),
        name: name.to_owned(),
        line: 0,
        constructor: Some("decide".into()),
        head: (0..arity).collect(),
        nodes: f.nodes,
        indices: Vec::new(),
        returned: Vec::new(),
        body,
        spine: Vec::new(),
    };
    let template = arithmetic::Template::project(k, arity, Vec::new(), &mut fields, true)?;
    let cost = template.cost() + fields.len();
    Ok((
        clause,
        Decision {
            group,
            primitive: true,
            compound: Some(shape.to_vec()),
            decide: None,
            extendable: false,
            recovered: false,
            extra_only: false,
            introductions: Vec::new(),
            named: Arc::default(),
            template,
            fields,
            cost,
        },
    ))
}

// The same checked shape builds the decision on neutral fields and
// the caller judgment on the current branch's closed fields.
pub(super) fn assemble(k: &mut Kernel, shape: &[Part], fields: &[Id]) -> Result<Id, String> {
    let mut stack = Vec::new();
    let mut i = fields.len();
    for part in shape.iter().rev() {
        k.tick()?;
        let node = match *part {
            Part::With => Node::With(stack.pop().unwrap(), stack.pop().unwrap()),
            Part::Not => Node::Not(stack.pop().unwrap()),
            Part::Compare(op) => {
                i -= 2;
                let f = k.push(Node::App(op, fields[i]));
                Node::App(f, fields[i + 1])
            }
        };
        stack.push(k.push(node));
    }
    Ok(stack[0])
}

// Intern only subexpressions of visible producer shapes. Comparing
// one node then needs a fixed-size key, even for a long right spine.
#[derive(Hash, PartialEq, Eq)]
enum Shape {
    Compare(Id),
    Not(Id),
    With(Id, Id),
}

fn identify(
    k: &mut Kernel,
    shape: &[Part],
    mut lookup: impl FnMut(Shape) -> Option<Id>,
) -> Result<Vec<Option<Id>>, String> {
    let mut stack = Vec::<Option<Id>>::new();
    let mut ids = Vec::with_capacity(shape.len());
    for part in shape.iter().rev() {
        k.tick()?;
        let node = match *part {
            Part::Compare(op) => Some(Shape::Compare(op)),
            Part::Not => stack.pop().unwrap().map(Shape::Not),
            Part::With => {
                let left = stack.pop().unwrap();
                let right = stack.pop().unwrap();
                left.zip(right).map(|(a, b)| Shape::With(a, b))
            }
        };
        // An unknown child excludes its parent from the index. Keep
        // the IDs of the other children for independent introductions.
        let id = node.and_then(&mut lookup);
        ids.push(id);
        stack.push(id);
    }
    Ok(ids)
}

struct Producers<'a> {
    whole: &'a HashMap<Id, Fixed>,
    nodes: HashMap<Shape, Id>,
    groups: HashMap<Id, Id>,
}

impl<'a> Producers<'a> {
    fn new(
        k: &mut Kernel,
        groups: &HashMap<Vec<Part>, Id>,
        whole: &'a HashMap<Id, Fixed>,
    ) -> Result<Self, String> {
        let mut nodes = HashMap::new();
        let mut indexed = HashMap::new();
        for (shape, &group) in groups {
            if whole.contains_key(&group) {
                let ids = identify(k, shape, |node| {
                    let next = nodes.len();
                    Some(*nodes.entry(node).or_insert(next))
                })?;
                let root = ids
                    .last()
                    .copied()
                    .flatten()
                    .ok_or("missing producer shape")?;
                indexed.insert(root, group);
            }
        }
        Ok(Self {
            whole,
            nodes,
            groups: indexed,
        })
    }

    // Each negation flips the polarity passed to the two children.
    // Their operands always keep the source order. Visit each part
    // twice, plus one charge per actual fixed-column comparison.
    fn extends(
        &self,
        k: &mut Kernel,
        shape: &[Part],
        literal: impl Fn(&Kernel, usize) -> Option<Word>,
    ) -> Result<bool, String> {
        if !matches!(shape, [Part::With, ..] | [Part::Not, Part::With, ..]) {
            return Ok(false);
        }
        let ids = identify(k, shape, |node| self.nodes.get(&node).copied())?;
        let mut signs = vec![false];
        let mut offset = 0;
        let mut root = true;
        for (part, id) in shape.iter().zip(ids.into_iter().rev()) {
            k.tick()?;
            let negative = signs.pop().unwrap();
            let start = offset;
            match part {
                Part::Not => {
                    signs.push(!negative);
                    continue;
                }
                Part::With => signs.extend([negative, negative]),
                Part::Compare(_) => offset += 2,
            }
            if root {
                root = false;
                continue;
            }
            let key = if negative {
                id.and_then(|i| self.nodes.get(&Shape::Not(i)).copied())
            } else {
                id
            };
            let Some(group) = key.and_then(|i| self.groups.get(&i)) else {
                continue;
            };
            let mut clash = false;
            for (i, &slot) in self.whole[group].0.iter().enumerate() {
                k.tick()?;
                if matches!((slot, literal(k, start + i)), (Some(a), Some(b)) if !a.same(b)) {
                    clash = true;
                    break;
                }
            }
            if !clash {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

struct Children {
    sum: bool,
    left: Vec<Part>,
    right: Vec<Part>,
}

// Keep comparison fields in their original order. The additive sum
// not (L & R) expects not L or not R. WHNF already cancelled all
// double negations inside the source, so toggle just the leading Not.
fn children(k: &mut Kernel, parts: &[Part]) -> Result<Option<Children>, String> {
    let (sum, rest) = match parts {
        [Part::With, rest @ ..] => (false, rest),
        [Part::Not, Part::With, rest @ ..] => (true, rest),
        _ => return Ok(None),
    };
    let component = |child: &[Part]| {
        if !sum {
            return child.to_vec();
        }
        if let [Part::Not, body @ ..] = child {
            return body.to_vec();
        }
        std::iter::once(Part::Not)
            .chain(child.iter().copied())
            .collect()
    };
    let mut open = 1;
    let mut split = 0;
    for part in rest {
        k.tick()?;
        split += 1;
        match part {
            Part::With => open += 1,
            Part::Not => (),
            Part::Compare(_) => {
                open -= 1;
                if open == 0 {
                    break;
                }
            }
        }
    }

    // The left prefix was charged while finding the split.
    for _ in &rest[split..] {
        k.tick()?;
    }
    Ok(Some(Children {
        sum,
        left: component(&rest[..split]),
        right: component(&rest[split..]),
    }))
}

struct Component {
    all: String,
    decision: String,
    extra: Option<String>,
    width: usize,
    introductions: Vec<usize>,
}

impl Program {
    // Process each required judgment once, children before parents.
    // The fields follow the original prefix order through every call.
    fn introductions(
        &mut self,
        k: &mut Kernel,
        mut groups: HashMap<Vec<Part>, Id>,
        named: &HashMap<Id, Arc<[usize]>>,
    ) -> Result<(), String> {
        let mut required: super::HashSet<_> = self
            .decisions
            .values()
            .filter(|d| d.extendable)
            .map(|d| d.group)
            .collect();
        if required.is_empty() {
            return Ok(());
        }
        let mut queue: Vec<_> = groups
            .iter()
            .filter(|(_, id)| required.contains(*id))
            .map(|(s, &id)| (id, s.clone()))
            .collect();
        queue.sort_unstable_by_key(|(id, _)| *id);
        let mut branches = HashMap::new();
        let mut i = 0;
        while i < queue.len() {
            let (id, shape) = &queue[i];
            if let Some(split) = children(k, shape)? {
                let mut insert = |child: Vec<Part>| {
                    let next = groups.len();
                    let id = *groups.entry(child.clone()).or_insert(next);
                    (id, child)
                };
                let children = [insert(split.left), insert(split.right)];
                branches.insert(*id, (split.sum, children[0].0, children[1].0));
                queue.extend(children.into_iter().filter(|(id, _)| required.insert(*id)));
            }
            i += 1;
        }
        // A child producer written through an alias can expose the
        // same rigid application as the parent. Retain both spines so
        // either side can bind the missing argument of the other.
        let mut seen = super::HashSet::new();
        for c in &self.clauses {
            if c.name != RAW
                && c.constructor.as_deref().is_some_and(|x| x != "decide")
                && seen.insert(&c.name)
            {
                if let Some(plan) = self.decisions.get_mut(&c.name) {
                    if !plan.extendable && plan.decide.is_some() && required.contains(&plan.group) {
                        plan.caller_fields(k, &c.name, &self.scope)?;
                    }
                }
            }
        }
        queue.sort_by_key(|(_, shape)| shape.len());
        let mut built = HashMap::<Id, Component>::new();
        for (id, shape) in queue {
            let name = format!("$with{id}");
            let width = 2 * shape
                .iter()
                .filter(|p| matches!(p, Part::Compare(_)))
                .count();
            let mut introductions = Vec::new();
            if let Some(&(sum, l, r)) = branches.get(&id) {
                let (left, right) = (&built[&l], &built[&r]);
                let mut introduce = |label: &str, a: Option<&str>, b: Option<&str>| {
                    let mut nodes = vec![Term::Free; width];
                    let mut body = Vec::new();
                    for (call, fields) in [(a, 0..left.width), (b, left.width..width)] {
                        if let Some(call) = call {
                            body.push(nodes.len());
                            nodes.push(Term::Call(call.to_owned(), fields.collect()));
                        }
                    }
                    introductions.push(self.clauses.len());
                    self.clauses.push(Clause {
                        label: label.into(),
                        constructor: Some(format!("${label}")),
                        spine: body.iter().copied().map(Argument::Premise).collect(),
                        name: name.clone(),
                        head: (0..width).collect(),
                        indices: Vec::new(),
                        returned: Vec::new(),
                        body,
                        nodes,
                        line: 0,
                    });
                };
                // Partition pairs by the first non-decision child.
                // For an injection only the selected side contributes.
                // All arithmetic-only proofs share the original decide.
                if let Some(extra) = &left.extra {
                    if sum {
                        introduce("inl", Some(extra), None)
                    } else {
                        introduce("pair", Some(extra), Some(&right.all))
                    }
                }
                if let Some(extra) = &right.extra {
                    if sum {
                        introduce("inr", None, Some(extra))
                    } else {
                        introduce("pair", Some(&left.decision), Some(extra))
                    }
                }
            }
            let mut install =
                |label: &str, extra_only: bool, decide_only: bool| -> Result<(), String> {
                    let (clause, mut plan) = compound(k, label, &shape, width, id)?;
                    plan.decide = Some(self.clauses.len());
                    plan.extra_only = extra_only;
                    if !decide_only {
                        plan.introductions = introductions.clone();
                        if let Some(list) = named.get(&id) {
                            plan.named = list.clone();
                        }
                    }
                    self.decisions.insert(label.to_owned(), plan);
                    self.clauses.push(clause);
                    Ok(())
                };
            install(&name, false, false)?;
            let mut decision = name.clone();
            let mut extra = None;
            if named.contains_key(&id) || !introductions.is_empty() {
                decision = format!("{name}d");
                install(&decision, false, true)?;
                let label = format!("{name}e");
                install(&label, true, false)?;
                extra = Some(label);
            }
            built.insert(
                id,
                Component {
                    all: name,
                    decision,
                    extra,
                    width,
                    introductions,
                },
            );
        }
        for plan in self.decisions.values_mut().filter(|d| d.extendable) {
            plan.introductions = built[&plan.group].introductions.clone();
            if plan.introductions.is_empty() {
                return Err("missing additive introduction".into());
            }
        }
        Ok(())
    }
}

impl Clause {
    // Only the selected component of a generated injection has a proof
    // argument. Its consecutive slots index the original comparison list.
    pub fn injection(&self) -> Option<(bool, &str, &[Id])> {
        let left = match self.constructor.as_deref()? {
            "$inl" => true,
            "$inr" => false,
            _ => return None,
        };
        let Term::Call(name, fields) = &self.nodes[self.body[0]] else {
            unreachable!()
        };
        Some((left, name, fields))
    }
}
