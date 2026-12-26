//! Resolve neutral application domains without branching over arities.
use super::applications::{Expansions, Signatures};
use super::{FieldConstraint, Frame, Id, Kernel, Node, Program, Query, Scope, Term};
use crate::lf::{MAX_CHECK_DEPTH, TYPE};
use std::collections::HashMap;
use std::sync::Arc;

// A short application at a neutral domain can be either a function
// value or a fully applied constructor with omitted indices. Retain its
// source coordinates so both selection and replay can resolve the prefix.
pub struct Plans {
    choices: HashMap<String, Option<Arc<Alignment>>>,
    pending: Alignment,
}

impl Plans {
    // Several clauses can share an alignment. Inspect each edit set once.
    pub(super) fn edits(&self) -> impl Iterator<Item = &(Id, Term)> {
        let mut seen = std::collections::HashSet::new();
        self.choices
            .values()
            .flatten()
            .filter(move |a| seen.insert(Arc::as_ptr(a)))
            .flat_map(|a| &a.edits)
    }

    pub fn prepared(&self, label: &str) -> bool {
        self.choices.contains_key(label)
    }

    pub fn select(&self, label: &str) -> Option<&Alignment> {
        match self.choices.get(label) {
            Some(choice) => choice.as_deref(),
            None => Some(&self.pending),
        }
    }
}

// Only checked type arguments influence a later field's shape. Retain
// their declaration identities and the paths to nested occurrences.
// Unrecognized telescopes use exact arena identity and cannot be merged.
#[derive(Hash, PartialEq, Eq)]
enum Prefix {
    Exact(Id),
    Call(Id, Vec<Prefix>),
    Unused,
}

fn prefix(k: &mut Kernel, term: Id, exact: bool, depth: usize) -> Result<Prefix, String> {
    k.tick()?;
    if depth >= MAX_CHECK_DEPTH {
        return Ok(Prefix::Exact(term));
    }
    let mut args = Vec::new();
    let head = k.read_spine(term, &mut args)?;
    if args.is_empty() || !matches!(k.node(head), Node::Const) {
        return Ok(if exact {
            Prefix::Exact(term)
        } else {
            Prefix::Unused
        });
    }
    let mut ty = k.constant_type(head);
    let mut fields = Vec::new();
    for x in args {
        let Node::Pi(_, domain, body, _) = k.node(ty) else {
            return Ok(Prefix::Exact(term));
        };
        fields.push(prefix(k, x, exact || domain == TYPE, depth + 1)?);
        ty = body;
    }
    Ok(Prefix::Call(head, fields))
}

// Every choice starts from the same heap. Only retain offsets that
// change with the selected type, including any newly inserted indices.
pub struct Alignment {
    len: usize,
    edits: Vec<(Id, Term)>,
    pub setup: Vec<Id>,
    pub fields: Vec<FieldConstraint>,
    pub returned: super::Returned,
}

impl Alignment {
    fn new(base: &[Term], q: Query) -> Self {
        let (heap, setup) = q.instantiate();
        let len = heap.len();
        let edits = heap
            .into_iter()
            .enumerate()
            .filter(|(i, t)| base.get(*i) != Some(t))
            .collect();
        Self {
            len,
            edits,
            setup,
            fields: q.fields,
            returned: q.returned,
        }
    }

    pub fn apply(&self, heap: &mut Vec<Term>) {
        heap.resize(self.len, Term::Free);
        for (i, node) in &self.edits {
            heap[*i] = node.clone();
        }
    }
}

pub(super) struct Delayed {
    frame: Frame<'static>,
    root: Id,
    scope: Scope,
    ids: Vec<Id>,
    signed: Vec<bool>,
    slots: Vec<Id>,
    plans: Option<Arc<Plans>>,
}

impl Expansions {
    pub(super) fn delayed(
        &self,
        frame: &Frame<'_>,
        root: Id,
        scope: &Scope,
    ) -> Option<Box<Delayed>> {
        (!self.neutral.is_empty()).then(|| {
            Box::new(Delayed {
                frame: Frame {
                    nodes: frame.nodes.clone(),
                    braced: frame.braced.clone(),
                    applied: frame.applied.clone(),
                    ..Frame::default()
                },
                root,
                scope: scope.clone(),
                ids: Vec::new(),
                signed: Vec::new(),
                slots: self.neutral.clone(),
                plans: None,
            })
        })
    }
}

impl Delayed {
    fn align(
        &self,
        k: &mut Kernel,
        signatures: &mut Signatures,
        source: &Query,
        claim: Id,
        replay: bool,
    ) -> Result<Option<Query>, String> {
        let mut fields =
            self.frame
                .expansions(k, signatures, self.root, &self.scope, Some(claim))?;
        if fields.conflict || replay && !fields.neutral.is_empty() {
            return Ok(None);
        }
        let mut q = Query::new(
            source.nodes.clone(),
            source.setup.clone(),
            source.root,
            source.all,
        );
        q.public.clone_from(&source.public);
        q.scope = self.scope.clone();
        let neutral = std::mem::take(&mut fields.neutral);
        q.computed.install(&self.frame.applied, &self.ids);
        q.expand(k, fields, &self.ids, &self.signed)?;
        if q.computed.signed.contains(&None) {
            return Ok(None);
        }
        if !neutral.is_empty() {
            let pattern = q.pattern.get_or_insert_with(|| q.nodes.clone());
            for slot in neutral {
                pattern[self.ids[slot]] = Term::Free;
            }
            // Other coordinates and guards must still be able to refute
            // this branch before an undecided shape reaches the result.
            q.setup.push(pattern.len());
            pattern.push(Term::Pending);
        }
        Ok(Some(q))
    }

    pub(super) fn bind(mut self: Box<Self>, ids: Vec<Id>, signed: Vec<bool>) -> Box<Self> {
        self.ids = ids;
        self.signed = signed;
        self
    }

    // Discovery alone needs constructor plans. Evidence replay aligns
    // against the actual claim in checked(), without consulting this index.
    pub(super) fn prepare(
        mut self: Box<Self>,
        k: &mut Kernel,
        program: &mut Program,
        index: usize,
    ) -> Result<Box<Self>, String> {
        let source = &program.queries[index];
        let Term::Call(name, args) = &source.pattern()[source.root] else {
            unreachable!()
        };
        let view = program
            .predicates
            .get(name)
            .filter(|p| p.accepts(args.len()));
        let family = view.map_or(name.as_str(), |p| &p.family);
        let caller = k.lookup(name)?;
        let (base, mut setup) = source.instantiate();
        let mut edits: Vec<_> = self
            .slots
            .iter()
            .map(|&slot| (self.ids[slot], Term::Free))
            .collect();
        setup.push(base.len());
        edits.push((base.len(), Term::Pending));
        let pending = Alignment {
            returned: source.returned.clone(),
            len: base.len() + 1,
            edits,
            setup,
            fields: source.fields.clone(),
        };
        let mut choices = HashMap::new();
        let mut domains = Vec::new();
        let mut cache = HashMap::new();
        for clause in program.clauses.iter().filter(|c| {
            c.name == family
                && c.constructor
                    .as_deref()
                    .is_some_and(|label| label != "decide")
        }) {
            let decl = k.lookup(&clause.label)?;
            let mut ty = program
                .projections
                .get(clause.identity())
                .map_or_else(|| k.constant_type(decl), |p| p.ty);
            while let Node::Pi(_, _, body, _) = k.node(ty) {
                k.tick()?;
                ty = body;
            }
            // Keep same-spelling conclusions intact. For a mixed clause
            // observe its indices in the caller's argument order.
            let mut head = ty;
            while let Node::App(f, _) = k.node(head) {
                k.tick()?;
                head = f;
            }
            if head != caller {
                ty = k.whnf(ty)?;
                if let Some(view) = view {
                    let Some(observed) = view.observe(k, caller, ty)? else {
                        continue;
                    };
                    ty = observed;
                }
            }
            let key = prefix(k, ty, false, 0)?;
            let plan = match cache.entry(key) {
                std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::hash_map::Entry::Vacant(e) => {
                    let branch = self.align(k, &mut program.signatures, source, ty, false)?;
                    e.insert(branch.map(|mut q| {
                        // An alignment owns fresh slots. Intern its checks
                        // once in the query that outlives solver checkpoints.
                        for field in &mut q.fields {
                            if let FieldConstraint::Domain(i) = field {
                                *i += source.domains.len() + domains.len();
                            }
                        }
                        domains.append(&mut q.domains);
                        Arc::new(Alignment::new(&base, q))
                    }))
                }
            };
            choices.insert(clause.identity().to_owned(), plan.clone());
        }
        program.queries[index].domains.extend(domains);
        self.plans = Some(Arc::new(Plans { choices, pending }));
        Ok(self)
    }

    pub(super) fn checked(
        &self,
        k: &mut Kernel,
        source: &Query,
        goal: Id,
    ) -> Result<Query, String> {
        self.align(k, &mut Signatures::default(), source, goal, true)?
            .ok_or_else(|| "certificate does not determine the query application".into())
    }
}

impl Query {
    pub fn plans(&self) -> Option<Arc<Plans>> {
        self.delayed.as_ref().and_then(|d| d.plans.clone())
    }
}
