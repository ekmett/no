// Source -> flat clause templates. Occurrences of the same variable in one
// clause share an ID. Every call instantiates the local IDs at a fresh offset.
use crate::lf::{Binder, Kernel, Node};
use crate::lf_parse::Scope;
use crate::number::Word;
use std::collections::{HashMap, HashSet};
mod aliases;
mod projections;
mod support;
pub use projections::Projection;
mod views;
pub use views::{Reduction, SubjectIndices, View};
mod applications;
pub use applications::{Element, ForcedType};
mod delayed;
pub use delayed::Plans;
pub mod builtin;
mod computed;
pub type Id = usize;

// Native list syntax leaves the element parameter to its context. A
// checked list carries its actual element type. For constructor patterns
// retain the complete caller application for readback as well.
#[derive(Clone, Copy, PartialEq)]
pub enum ListIndex {
    Inferred,
    Checked(Id),
    Unsupported,
    Written { ty: Id, call: Id },
}

impl ListIndex {
    pub fn slot(self) -> Option<Id> {
        match self {
            Self::Checked(i) | Self::Written { ty: i, .. } => Some(i),
            _ => None,
        }
    }

    pub(crate) fn map(self, f: impl Fn(Id) -> Id) -> Self {
        match self {
            Self::Checked(i) => Self::Checked(f(i)),
            Self::Written { ty, call } => Self::Written {
                ty: f(ty),
                call: f(call),
            },
            other => other,
        }
    }
}

// A class argument is never a source variable. Selected IDs name
// permanent evidence declarations. Deferred carriers are heap slots,
// and must reach a named type before the same registry can be used.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Dictionary<C = Id> {
    Selected(Id),
    Deferred { class: Id, carrier: C },
}

impl<C> Dictionary<C> {
    pub fn map(self, slot: impl FnOnce(C) -> Id) -> Dictionary {
        match self {
            Self::Selected(id) => Dictionary::Selected(id),
            Self::Deferred { class, carrier } => Dictionary::Deferred {
                class,
                carrier: slot(carrier),
            },
        }
    }
}

impl Dictionary {
    // Both conversion and replay have the actual LF application prefix.
    // Its instantiated domain is authoritative. A deferred carrier is a
    // heap coordinate, never an LF syntax address.
    fn at(self, k: &mut Kernel, domain: Id, scope: &Scope) -> Result<Option<Id>, String> {
        let Some((family, carrier)) = k.class_goal(domain)? else {
            return Ok(None);
        };
        Ok(k.instance(family, carrier, Some(scope))?
            .filter(|&value| match self {
                Self::Selected(id) => id == value,
                Self::Deferred { class, .. } => class == family,
            }))
    }
}

#[derive(Clone, PartialEq)]
pub enum Term {
    Dictionary(Dictionary),
    // An omitted erased type fixed by a visible parent's raw argument
    // domain. No private name or temporary LF index enters the heap.
    Forced(Box<ForcedType>),
    Free,
    Link(Id),
    Num(Word),
    // A source integer keeps its sort even when its magnitude is zero.
    Integer(Word),
    // Retain the checked declaration and actual operand slots until
    // projection has stopped rewinding the number pool.
    Scalar(Id, Vec<Id>),
    // A named LF field is also a structural value when it is opaque.
    // Keep its declaration until LF projection has finished rewinding.
    Atom(Id, String),
    Pending,
    Nil(ListIndex),
    Cons(ListIndex, Id, Id),
    Call(String, Vec<Id>),
    Apply(Id, Vec<Id>),
    Define(Id, Id),
    // A decision needs the numeric result even if a free variable
    // could instead bind directly to the original application.
    Calculate(Id, Id),
}
impl Term {
    // Only a previously checked constant from the caller's scope can
    // escape a conversion trial as known evidence.
    fn evidence(k: &Kernel, scope: &Scope, id: Id) -> Self {
        if k.visible_instance(id, scope) {
            Self::Dictionary(Dictionary::Selected(id))
        } else {
            Self::Pending
        }
    }

    // The search heap only needs the value. Source replay checks the
    // original sort and the original cast sites before accepting a result.
    pub fn shift(&self, off: usize) -> Term {
        self.remap(|i| i + off)
    }

    fn remap(&self, slot: impl Fn(Id) -> Id + Copy) -> Term {
        match self {
            Self::Free => Self::Free,
            Self::Dictionary(d) => Self::Dictionary(d.map(slot)),
            Self::Forced(info) => Self::Forced(info.clone()),
            Self::Nil(t) => Self::Nil(t.map(slot)),
            Self::Num(v) | Self::Integer(v) => Self::Num(*v),
            Self::Scalar(id, args) => Self::Scalar(*id, args.iter().map(|i| slot(*i)).collect()),
            Self::Atom(id, name) => Self::Atom(*id, name.clone()),
            Self::Pending => Self::Pending,
            Self::Link(i) => Self::Link(slot(*i)),
            Self::Define(x, e) => Self::Define(slot(*x), slot(*e)),
            Self::Calculate(x, e) => Self::Calculate(slot(*x), slot(*e)),
            Self::Cons(a, h, t) => Self::Cons(a.map(slot), slot(*h), slot(*t)),
            Self::Call(name, args) => {
                Self::Call(name.clone(), args.iter().map(|i| slot(*i)).collect())
            }
            Self::Apply(f, args) => Self::Apply(slot(*f), args.iter().map(|i| slot(*i)).collect()),
        }
    }
}

#[derive(Clone, Copy)]
pub enum Tree {
    Leaf(usize),
    Both(usize, usize),
}
#[derive(Clone)]
pub struct Candidate {
    pub clause: usize,
    pub shape: Vec<Tree>,
}

// The proof spine follows the LF telescope. One arithmetic proof may
// generate many search constraints, none of which is a proof argument.
#[derive(Clone, Copy)]
pub enum Argument {
    Explicit(Id),
    Implicit(Id),
    Premise(Id),
    Decide,
}
impl Argument {
    pub fn map(self, f: impl FnOnce(Id) -> Id) -> Self {
        match self {
            Self::Explicit(x) => Self::Explicit(f(x)),
            Self::Implicit(x) => Self::Implicit(f(x)),
            Self::Premise(x) => Self::Premise(f(x)),
            Self::Decide => Self::Decide,
        }
    }
}

#[derive(Clone, Copy)]
pub enum HeadIndex {
    Named(Word),
    Applied(Option<Word>),
    // A checked numeric application which remains stuck in LF.
    Neutral,
    NatType,
    IntType,
    Private,
}

#[derive(Clone)]
pub struct Clause {
    pub label: String,
    pub constructor: Option<String>,
    pub spine: Vec<Argument>,
    pub name: String,
    pub head: Vec<Id>,
    // Sorted field occurrences in both heads and premises.
    pub indices: Vec<(Id, HeadIndex)>,
    pub returned: Returned,
    pub body: Vec<Id>,
    pub nodes: Vec<Term>,
    pub line: usize,
}
// The checked declaration controls the admissible replay shapes. A
// polynomial expression still requires a separate coverage argument.
pub struct ScalarFields {
    pub signed: Vec<bool>,
    pub coupled: bool,
}

impl Clause {
    pub fn scalar_fields(&self, k: &Kernel, query: &Query) -> Option<ScalarFields> {
        use crate::lf::{INT, NAT, TYPE};
        // Return whether this operand is a literal. Reject named
        // definitions, opaque leaves and unsupported arithmetic at any depth.
        fn literal(k: &Kernel, t: Id, coupled: &mut bool, pending: &mut Vec<Id>) -> Option<bool> {
            let mut fixed = true;
            pending.push(t);
            while let Some(u) = pending.pop() {
                match Operand::read(k, u)? {
                    Operand::Variable(_) => fixed = false,
                    Operand::Literal(..) => (),
                    Operand::Widen(x) => pending.push(x),
                    Operand::Binary(op, _, x, y) if k.polynomial_head(op) => {
                        *coupled = true;
                        fixed = false;
                        pending.extend([x, y]);
                    }
                    _ => return None,
                }
            }
            Some(fixed)
        }
        fn guards(k: &Kernel, t: Id, coupled: &mut bool) -> Option<()> {
            let mut todo = vec![t];
            let mut operands = Vec::new();
            while let Some(u) = todo.pop() {
                match Arithmetic::read(k, u)? {
                    Arithmetic::Both(a, b) => todo.extend([a, b]),
                    Arithmetic::Compare(op, x, y) => {
                        let a = literal(k, x, coupled, &mut operands)?;
                        let b = literal(k, y, coupled, &mut operands)?;
                        if op == "=" || a == b {
                            *coupled = true;
                        }
                    }
                    Arithmetic::Negated(_) => return None,
                }
            }
            Some(())
        }
        let head = k.lookup(&self.name).ok()?;
        // The proof's choice of numeral signs must not switch elaboration
        // modes, including when only a private argument is signed.
        let scalar = |domain| domain == NAT || domain == INT && k.signed;
        // Use the saturated LF spine in order, including every implicit
        // occurrence. Query replay compares repeated variables as terms
        // of one sort. A literal may widen but may never narrow, even -0.
        let pattern = query.pattern();
        let Term::Call(name, args) = &pattern[query.root] else {
            return None;
        };
        if name != &self.name || args.len() != self.head.len() {
            return None;
        }
        let mut signed = Vec::with_capacity(args.len());
        let mut sorts = HashMap::new();
        let results: HashSet<_> = query.result_slots().collect();
        let mut kind = k.constant_type(head);
        for &slot in args {
            let Node::Pi(_, domain, rest, _) = k.node(kind) else {
                return None;
            };
            if !scalar(domain) {
                return None;
            }
            match pattern[slot] {
                Term::Free
                    if results.contains(&slot)
                        || *sorts.entry(slot).or_insert(domain) == domain => {}
                Term::Num(_) => (),
                Term::Integer(_) if domain == INT => (),
                _ => return None,
            }
            signed.push(domain == INT);
            kind = rest;
        }
        if kind != TYPE {
            return None;
        }
        let name = self.constructor.as_deref()?;
        let mut coupled = false;
        if name == "decide" {
            let mut t = k.definition(head)?;
            for _ in &self.head {
                let Node::Lam(_, rest) = k.node(t) else {
                    return None;
                };
                t = rest;
            }
            guards(k, t, &mut coupled)?;
        } else {
            let constructor = k.lookup(name).ok()?;
            if k.definition(head).is_some() {
                return None;
            }
            let mut ty = k.constant_type(constructor);
            for a in &self.spine {
                let Node::Pi(_, domain, body, binder) = k.node(ty) else {
                    return None;
                };
                match (a, binder) {
                    (Argument::Explicit(_), Binder::Named(_))
                    | (Argument::Implicit(_), Binder::Implicit)
                        if scalar(domain) => {}
                    (Argument::Decide, Binder::Arrow) => guards(k, domain, &mut coupled)?,
                    _ => return None,
                }
                ty = body;
            }
            for &slot in self.head.iter().rev() {
                let Node::App(f, x) = k.node(ty) else {
                    return None;
                };
                let Node::Var(i) = k.node(x) else {
                    return None;
                };
                if !matches!(self.spine.iter().rev().nth(i),Some(Argument::Explicit(v)|Argument::Implicit(v)) if *v==slot)
                {
                    return None;
                }
                ty = f;
            }
            if ty != head {
                return None;
            }
        }
        Some(ScalarFields { signed, coupled })
    }
}

#[derive(Clone, Copy)]
pub enum FieldConstraint {
    // Element sorts use the list and scalar comparison path.
    Element(Id, Id),
    // An LF coordinate forced by two matching family applications.
    Index(Id, Id),
    Domain(usize),
}

enum DomainCheck {
    Shared(Vec<Site>),
    Operands(Vec<Site>),
}

// One occurrence of a source variable or operand in an aligned LF spine.
struct Site {
    variable: Id,
    parent: Id,
    position: usize,
    layers: usize,
}

// Only binders exposed after substituting a supplied argument can vary
// between occurrences of the same head. Keep sorted pairs of application
// slot and argument position, never references to a temporary LF arena.
pub type Returned = Vec<(Id, usize)>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProofRoute {
    // No written clause can solve this call directly.
    Lf,
    // Both LF resolution and the original spelling can contribute.
    Mixed,
    // A checked call with as-yet unknown arguments inherits LF premises.
    Open,
}

pub struct Query {
    pub returned: Returned,
    checked_head: bool,
    pub family_route: Option<ProofRoute>,
    pub bindings: Vec<(String, Id)>,
    pub setup: Vec<Id>,
    pub nodes: Vec<Term>,
    pub root: Id,
    pub all: bool,
    public: Vec<usize>,
    // The source graph keeps its original coordinates for replay. A
    // saturated LF pattern may additionally contain inferred indices.
    pattern: Option<Vec<Term>>,
    forced: Vec<(Id, Box<ForcedType>)>,
    lists: Vec<Id>,
    fields: Vec<FieldConstraint>,
    domains: Vec<DomainCheck>,
    delayed: Option<Box<delayed::Delayed>>,
    pub(crate) scope: Scope,
    computed: computed::Operands,
}
#[derive(Clone, Copy, PartialEq)]
pub enum Aggregate {
    AllDifferent,
    AtMost,
    Permutation,
}

impl Aggregate {
    pub fn signature(self) -> (&'static str, usize) {
        match self {
            Self::AllDifferent => ("allDifferent", 1),
            Self::AtMost => ("atMost", 2),
            Self::Permutation => ("permutation", 2),
        }
    }
}

/// A checked scalar binding of a directly queried family. The byte range
/// names the declaration in the source, including for a split equation.
#[derive(Clone)]
pub struct PublicLocal {
    pub name: String,
    pub span: std::ops::Range<usize>,
}

#[derive(Default)]
pub struct Program {
    pub(crate) offers: Vec<(usize, Id, usize)>,
    projections: HashMap<String, Projection>,
    pub scope: Scope,
    signatures: applications::Signatures,
    pub candidates: Vec<Candidate>,
    pub permutations: HashMap<String, usize>,
    pub aggregates: Vec<Aggregate>,
    // Half-open range projected by this entry's checked bundle.
    // Imported and user-supplied clauses never enter this range.
    pub constraint_clauses: std::ops::Range<usize>,
    pub clauses: Vec<Clause>,
    pub queries: Vec<Query>,
    pub(crate) public_locals: HashMap<String, Vec<PublicLocal>>,
    // Active objects whose signatures may require higher-order resolution.
    // A transparent conclusion can hide both binders and the result family.
    pub resolution: HashMap<Option<Id>, Vec<Id>>,
    result_families: HashMap<Id, Id>,
    views: HashMap<String, HashMap<usize, View>>,
    subjects: bool,
    predicates: HashMap<String, views::Predicate>,
    blocked: HashSet<String>,
    open_results: HashSet<Id>,
    support_root: Option<String>,
    decisions: HashMap<String, views::decision::Decision>,
    positive: HashSet<(usize, Id)>,
    head_equations: HashSet<(usize, Id)>,
}

// The common arithmetic fragment of family bodies and constructor
// premises. Never project an opaque value to an equality just because
// two occurrences would unify. `decide` requires numeric operands.
pub enum Operand<'a> {
    Variable(usize),
    Literal(Word, bool),
    Scalar(Id),
    Widen(Id),
    Binary(Id, &'a str, Id, Id),
}
impl<'a> Operand<'a> {
    // Keep the declaration and its actual arguments until the stable
    // signature can project a neutral body. Closed terms use LF evaluation.
    fn open_application(k: &Kernel, mut t: Id) -> Option<(Id, Vec<Id>)> {
        if k.fixed_under(t, 0) {
            return None;
        }
        let mut args = Vec::new();
        while let Node::App(f, x) = k.node(t) {
            args.push(x);
            t = f;
        }
        k.definition(t)?;
        args.reverse();
        Some((t, args))
    }

    pub fn application(k: &Kernel, t: Id, mut lower: impl FnMut(Id) -> Option<Id>) -> Option<Term> {
        let (head, mut args) = Self::open_application(k, t)?;
        for arg in &mut args {
            *arg = lower(*arg)?;
        }
        Some(Term::Scalar(head, args))
    }

    pub fn read(k: &'a Kernel, t: Id) -> Option<Self> {
        Some(match k.node(t) {
            Node::Var(i) => Self::Variable(i),
            Node::Num(n) => Self::Literal(n, false),
            Node::Integer(n) => Self::Literal(n, true),
            Node::Const => Self::Scalar(t),
            Node::App(f, x) if f == k.of_nat => Self::Widen(x),
            Node::App(f, y) => {
                let Node::App(op, x) = k.node(f) else {
                    return None;
                };
                let name = match k.spelling(op)? {
                    "add" => "+",
                    "mul" => "*",
                    s if crate::anf::signed_arithmetic(s, 2).is_some() => s,
                    _ => return None,
                };
                Self::Binary(op, name, x, y)
            }
            _ => return None,
        })
    }
}

pub enum Arithmetic<'a> {
    Both(Id, Id),
    Compare(&'a str, Id, Id),
    Negated(Id),
}
impl<'a> Arithmetic<'a> {
    // Outside this fragment an ordinary named premise still calls its
    // predicate. A logical guard must retain every unprojected obligation.
    pub fn decision(k: &'a Kernel, t: Id) -> bool {
        matches!(k.node(t), Node::Not(_)) || Self::read(k, t).is_some()
    }

    pub fn read(k: &'a Kernel, mut atom: Id) -> Option<Self> {
        let mut negative = false;
        while let Node::Not(inner) = k.node(atom) {
            negative = !negative;
            atom = inner;
        }
        if let Node::With(a, b) = k.node(atom) {
            return Some(if negative {
                Self::Negated(atom)
            } else {
                Self::Both(a, b)
            });
        }
        let Node::App(f, y) = k.node(atom) else {
            return None;
        };
        let Node::App(op, x) = k.node(f) else {
            return None;
        };
        // Complement only a known primitive. A failed search cannot
        // establish a negation, even when the positive goal is closed.
        if !k.comparison_head(op) {
            return None;
        }
        match (negative, k.spelling(op)?) {
            (false, name @ ("lt" | "ne" | "int_lt" | "int_ne")) => Some(Self::Compare(name, x, y)),
            (true, "lt" | "int_lt") => Some(Self::Compare("<=", y, x)),
            (true, "ne" | "int_ne") => Some(Self::Compare("=", x, y)),
            _ => None,
        }
    }
}

// Preserve both children of a negated conjunction as one decision
// over the ordinary numeric slots. Splitting them into search goals
// would change the formula and could count a single witness twice.
pub enum DecisionPart {
    Operand(Id),
    Test(Term),
}

pub fn negated_conjunction(
    k: &Kernel,
    t: Id,
    mut emit: impl FnMut(DecisionPart) -> Option<Id>,
) -> Option<Id> {
    fn visit(k: &Kernel, t: Id, emit: &mut impl FnMut(DecisionPart) -> Option<Id>) -> Option<Id> {
        let node = match k.node(t) {
            Node::With(x, y) => {
                let l = visit(k, x, emit)?;
                let r = visit(k, y, emit)?;
                Term::Call(builtin::BOTH.into(), vec![l, r])
            }
            Node::Not(x) => {
                let child = visit(k, x, emit)?;
                Term::Call(builtin::NEGATE.into(), vec![child])
            }
            _ => match Arithmetic::read(k, t) {
                Some(Arithmetic::Compare(op, x, y)) => {
                    let l = emit(DecisionPart::Operand(x))?;
                    let r = emit(DecisionPart::Operand(y))?;
                    Term::Call(op.into(), vec![l, r])
                }
                _ => Term::Pending,
            },
        };
        emit(DecisionPart::Test(node))
    }
    let child = visit(k, t, &mut emit)?;
    emit(DecisionPart::Test(Term::Call(
        builtin::NEGATE.into(),
        vec![child],
    )))
}

// Both ordinary LF signatures and constraint rules use this projection.
// A named pi introduces a parameter, an arrow introduces a premise.
#[derive(Default)]
struct Frame<'a> {
    checked: bool,
    checked_calls: Vec<(Id, Id)>,
    named_field: bool,
    vars: HashMap<String, Id>,
    binders: Vec<Option<Id>>,
    nodes: Vec<Term>,
    written: Option<&'a HashSet<Id>>,
    braced: HashMap<Id, Vec<usize>>,
    applied: computed::Applications,
}

impl Frame<'_> {
    // Resolve overloaded LF heads while operands still precede their
    // users. ANF will replace every intermediate by an untyped temporary.
    // Only arithmetic carries a signed sort through to its parent.
    fn resolve_arithmetic(&mut self, k: &mut Kernel) -> Result<Vec<bool>, String> {
        let mut signed = vec![false; self.nodes.len()];
        for i in 0..self.nodes.len() {
            let (prior, rest) = self.nodes.split_at_mut(i);
            let Term::Call(name, args) = &mut rest[0] else {
                signed[i] = matches!(rest[0], Term::Integer(_));
                continue;
            };
            if name == "of_nat" && args.len() == 1 {
                signed[i] = true;
                continue;
            }
            let overload = match (name.as_str(), args.len()) {
                ("lt", 2) => Some(("lt", "int_lt")),
                ("ne", 2) => Some(("ne", "int_ne")),
                ("add", 2) => Some(("+", "int_add")),
                ("mul", 2) => Some(("*", "int_mul")),
                _ => None,
            };
            if overload.is_none() && crate::anf::arithmetic(name, args.len()).is_none() {
                signed[i] = self.applied.get(&i).is_some_and(|(_, _, signed)| *signed);
                continue;
            }
            let mut integer = false;
            for &arg in args.iter() {
                if let Term::Call(c, xs) = &prior[arg] {
                    if xs.is_empty() && k.declared(c) {
                        let ty = k.constant_type(k.lookup(c)?);
                        signed[arg] = k.whnf(ty)? == crate::lf::INT;
                    }
                }
                integer |= signed[arg];
            }
            if let Some((natural, promoted)) = overload {
                *name = if integer { promoted } else { natural }.to_owned();
            }
            signed[i] = crate::anf::signed_result(name, args.len(), integer);
        }
        Ok(signed)
    }
    fn truncate(&mut self, mark: usize) {
        self.nodes.truncate(mark);
        while self.checked_calls.last().is_some_and(|&(i, _)| i >= mark) {
            self.checked_calls.pop();
        }
    }
    fn put(&mut self, term: Term) -> Id {
        let id = self.nodes.len();
        self.nodes.push(term);
        id
    }
    fn variable(&mut self, s: &str) -> Id {
        if let Some(&id) = self.vars.get(s) {
            return id;
        }
        let id = self.put(Term::Free);
        if s != "_" {
            self.vars.insert(s.to_string(), id);
        }
        id
    }
    fn list_index(&mut self, k: &Kernel, ty: Id) -> ListIndex {
        // Erasure cannot create extra arithmetic constraints. A type
        // beyond the structural fragment still permits bracket matching.
        let mark = self.nodes.len();
        if let Some(i) = self.lower(k, ty) {
            if self.nodes[mark..].iter().all(|node| match node {
                Term::Pending | Term::Apply(..) => false,
                Term::Call(name, args) => crate::anf::arithmetic(name, args.len()).is_none(),
                _ => true,
            }) {
                return ListIndex::Checked(i);
            }
        }
        self.truncate(mark);
        ListIndex::Unsupported
    }
    // The parser builds a flat literal as a chain of (::) applications.
    // Lower heads in source order and build cells from the tail up, so
    // variable sharing and ANF numbering match ordinary nested lowering.
    fn literal(&mut self, k: &Kernel, first: Id, mut tail: Id) -> Option<Id> {
        let mut heads = vec![self.lower(k, first)?];
        while let Node::App(cell, rest) = k.node(tail) {
            let Node::App(cons, head) = k.node(cell) else {
                break;
            };
            if k.spelling(cons) != Some("::") {
                break;
            }
            heads.push(self.lower(k, head)?);
            tail = rest;
        }
        let mut result = self.lower(k, tail)?;
        for head in heads.into_iter().rev() {
            result = self.put(Term::Cons(ListIndex::Inferred, head, result));
        }
        Some(result)
    }

    fn lower(&mut self, k: &Kernel, mut t: Id) -> Option<Id> {
        // Only checked LF operations carry resolved constant IDs. Search
        // symbols retain their ordinary first-order interpretation.
        if let Some(Operand::Binary(op, ..)) = Operand::read(k, t) {
            if matches!(k.node(op), Node::Const) {
                return self.operand(k, t);
            }
        }
        let original = t;
        let mut args = Vec::new();
        let mut marked = Vec::new();
        while let Node::App(f, x) = k.node(t) {
            if self.written.is_some_and(|set| set.contains(&t)) {
                marked.push(args.len());
            }
            args.push(x);
            t = f;
        }
        args.reverse();
        // Widening preserves the mathematical integer. The original
        // binder constraints and the checked LF claim retain the sort.
        if t == k.of_nat && args.len() == 1 {
            return self.lower(k, args[0]);
        }
        // Check the actual list constructors, independent of spelling.
        if let Some((nil, cons)) = k.list_ops() {
            if t == nil && args.len() == 1 {
                let ty = self.list_index(k, args[0]);
                return Some(self.put(Term::Nil(ty)));
            }
            if t == cons && args.len() == 3 {
                let ty = self.list_index(k, args[0]);
                let h = self.lower(k, args[1])?;
                let tail = self.lower(k, args[2])?;
                return Some(self.put(Term::Cons(ty, h, tail)));
            }
        }
        if let [head, tail] = args[..] {
            if k.spelling(t) == Some("::") {
                return self.literal(k, head, tail);
            }
        }
        for x in &mut args {
            *x = self.lower(k, *x)?;
        }
        let variable = match k.node(t) {
            Node::Num(n) if args.is_empty() => return Some(self.put(Term::Num(n))),
            Node::Integer(n) if args.is_empty() => return Some(self.put(Term::Integer(n))),
            Node::Const
                if self.checked && args.is_empty() && k.constant_type(t) != crate::lf::TYPE =>
            {
                return Some(self.put(Term::Atom(t, k.spelling(t)?.to_owned())));
            }
            Node::Var(i) => self.binders[self.binders.len() - 1 - i]?,
            _ => {
                let s = k.spelling(t)?;
                if matches!(k.node(t), Node::Symbol(_))
                    && (s == "_" || crate::lf_parse::variable(s))
                {
                    self.variable(s)
                } else {
                    if !marked.is_empty() {
                        for position in &mut marked {
                            *position = args.len() - 1 - *position;
                        }
                        self.braced.insert(self.nodes.len(), marked);
                    }
                    if self.checked && matches!(k.node(t), Node::Const) && !args.is_empty() {
                        let mut ty = k.constant_type(t);
                        for _ in &args {
                            let Node::Pi(_, _, body, _) = k.node(ty) else {
                                self.checked_calls.push((self.nodes.len(), original));
                                break;
                            };
                            ty = body;
                        }
                    }
                    let name = match s {
                        "[]" if args.is_empty() => {
                            return Some(self.put(Term::Nil(ListIndex::Inferred)))
                        }
                        _ => builtin::resolve(k, s),
                    };
                    return Some(self.put(Term::Call(name.to_string(), args)));
                }
            }
        };
        if !marked.is_empty() {
            return None;
        }
        Some(if args.is_empty() {
            variable
        } else {
            self.put(Term::Apply(variable, args))
        })
    }
    fn goal(&mut self, k: &Kernel, t: Id) -> Option<Id> {
        let id = self.lower(k, t)?;
        if matches!(self.nodes[id], Term::Call(_, _) | Term::Apply(_, _)) {
            Some(id)
        } else {
            None
        }
    }

    // Only a direct, saturated scalar family admits this fallback.
    // Its checked telescope determines the coordinates that can still
    // exclude a clause when another argument or premise cannot run.
    fn scalar_head(&mut self, k: &mut Kernel, t: Id) -> Result<Option<Id>, String> {
        let Some((t, mut args)) = aliases::scalar_spine(k, t)? else {
            return Ok(None);
        };
        for arg in &mut args {
            *arg = self
                .operand(k, *arg)
                .unwrap_or_else(|| self.put(Term::Pending));
        }
        let name = k.spelling(t).ok_or("missing scalar family")?;
        Ok(Some(self.put(Term::Call(name.to_owned(), args))))
    }

    fn operand(&mut self, k: &Kernel, t: Id) -> Option<Id> {
        // Keep a closed or rigid LF application for the checked field
        // read. A later premise can supply an argument of an opaque
        // function. Open definitions still use their arithmetic views.
        let op = Operand::read(k, t);
        if self.named_field
            && matches!(op, None | Some(Operand::Scalar(_)))
            && (k.fixed_under(t, 0) || k.rigid_head(t).is_some())
        {
            return self.lower(k, t);
        }
        let Some(op) = op else {
            // A scalar definition may inspect a data argument. Preserve
            // its constructor spine for the checked branch-local read.
            let value = Operand::application(k, t, |arg| {
                if k.rigid_head(arg).is_some() {
                    self.lower(k, arg)
                } else {
                    self.operand(k, arg)
                }
            });
            return Some(self.put(value.unwrap_or(Term::Pending)));
        };
        match op {
            Operand::Variable(i) => self.binders[self.binders.len().checked_sub(i + 1)?],
            Operand::Scalar(id) => Some(self.put(Term::Scalar(id, Vec::new()))),
            Operand::Literal(n, false) => Some(self.put(Term::Num(n))),
            Operand::Literal(n, true) => Some(self.put(Term::Integer(n))),
            // The LF telescope already supplies the original domain guard.
            Operand::Widen(x) => self.operand(k, x),
            Operand::Binary(_, name, x, y) => {
                let left = self.operand(k, x)?;
                let right = self.operand(k, y)?;
                Some(self.put(Term::Call(name.to_owned(), vec![left, right])))
            }
        }
    }

    fn decision(&mut self, k: &Kernel, t: Id, goals: &mut Vec<Id>) -> Option<()> {
        match Arithmetic::read(k, t) {
            Some(Arithmetic::Negated(inner)) => {
                goals.push(negated_conjunction(k, inner, |part| match part {
                    DecisionPart::Operand(id) => self.operand(k, id),
                    DecisionPart::Test(node) => Some(self.put(node)),
                })?);
                Some(())
            }
            Some(Arithmetic::Both(a, b)) => {
                self.decision(k, a, goals)?;
                self.decision(k, b, goals)
            }
            Some(Arithmetic::Compare(name, x, y)) => {
                let left = self.operand(k, x)?;
                let right = self.operand(k, y)?;
                goals.push(self.put(Term::Call(name.to_owned(), vec![left, right])));
                Some(())
            }
            None => {
                goals.push(self.put(Term::Pending));
                Some(())
            }
        }
    }
}
impl Program {
    pub fn public_locals(&self, query: &Query) -> &[PublicLocal] {
        match &query.nodes[query.root] {
            Term::Call(name, _) if query.checked_head => {
                self.public_locals.get(name).map_or(&[], Vec::as_slice)
            }
            _ => &[],
        }
    }

    pub(crate) fn check_public_locals(&self) -> Result<(), String> {
        if self.public_locals.is_empty() {
            return Ok(());
        }
        let mut missing: std::collections::BTreeSet<_> = self.public_locals.keys().collect();
        for q in &self.queries {
            if let Term::Call(name, _) = &q.nodes[q.root] {
                if q.checked_head {
                    missing.remove(name);
                }
            }
        }
        if let Some(name) = missing.first() {
            return Err(format!("public local requires a direct query of {name}"));
        }
        Ok(())
    }
}

impl Program {
    // Projection consumes raw clauses and filters resolution in place.
    // Copy only its inputs and start all derived caches empty. The caller
    // publishes the projection only on a complete answer.
    pub(crate) fn projection_input(&self, k: &mut Kernel) -> Result<Self, String> {
        debug_assert!(self.queries.is_empty());
        for clause in &self.clauses {
            k.charge(1 + clause.nodes.len());
        }
        for candidate in &self.candidates {
            k.charge(1 + candidate.shape.len());
        }
        for ids in self.resolution.values() {
            k.charge(ids.len());
        }
        k.charge(self.offers.len() + self.result_families.len() + self.public_locals.len());
        k.check_budget()?;
        Ok(Self {
            offers: self.offers.clone(),
            candidates: self.candidates.clone(),
            constraint_clauses: self.constraint_clauses.clone(),
            clauses: self.clauses.clone(),
            public_locals: self.public_locals.clone(),
            resolution: self.resolution.clone(),
            result_families: self.result_families.clone(),
            ..Self::default()
        })
    }

    pub(crate) fn discard_declarations(&mut self, k: &Kernel, objects: &[Id]) {
        self.result_families
            .retain(|&id, _| k.declaration_index(id).is_some());
        self.public_locals.retain(|name, _| k.declared(name));
        if !objects.is_empty() {
            // Opening an installed bundle can offer declarations older
            // than the checkpoint, so signature membership won't do.
            let rejected: HashSet<_> = objects.iter().copied().collect();
            self.resolution.retain(|_, ids| {
                while ids.last().is_some_and(|id| rejected.contains(id)) {
                    ids.pop();
                }
                !ids.is_empty()
            });
        }
    }

    // Remember only established, rigid family identities. Forward a
    // bare alias in one lookup. Reducible applications need a trial.
    fn result_family(&self, k: &Kernel, ty: Id) -> Option<Id> {
        k.rigid_head(ty)
            .or_else(|| self.result_families.get(&ty).copied())
    }

    pub(crate) fn register_alias(&mut self, k: &Kernel, id: Id, rhs: Id) {
        if let Some(family) = self.result_family(k, rhs) {
            self.result_families.insert(id, family);
        }
    }

    // A direct result with one loose variable already exposes this
    // argument to the projection. Premises and dropped slots can
    // require the shared LF matcher before a type can be chosen.
    fn type_witness(k: &Kernel, grade: crate::usage::Qty, domain: Id, body: Id) -> bool {
        grade == crate::usage::Qty::Zero
            && domain == crate::lf::TYPE
            && (matches!(k.node(body), Node::Pi(..))
                || k.fixed_under(body, 0)
                || !k.fixed_under(body, 1))
    }

    // Register only checked signature IDs. Do not reduce a dormant alias
    // or retain a node allocated by the projection trial.
    pub(crate) fn register_object(
        &mut self,
        k: &mut Kernel,
        id: Id,
        line: usize,
        projected: bool,
    ) -> Result<(), String> {
        let mut ty = k.constant_type(id);
        let mut inspect = false;
        while let Node::Pi(q, dom, body, binder) = k.node(ty) {
            // A direct scalar binder can share its body with older variables.
            // Only an unused slot needs an extra search for a brace. Check
            // that case once while projecting the declaration.
            inspect = inspect
                || matches!(binder, Binder::Implicit)
                    && k.maybe_braced(dom, body)
                    && (!matches!(dom, crate::lf::NAT | crate::lf::INT)
                        || k.braced_premise(dom, body)?)
                || matches!(binder, Binder::Named(_))
                    && (k.maybe_premise(dom, body) || Self::type_witness(k, q, dom, body))
                || matches!(k.node(dom), Node::Pi(..))
                || matches!(k.node(dom), Node::Const | Node::App(..))
                    && k.rigid_head(dom).is_none();
            ty = body;
        }
        if k.rigid_head(ty).is_none()
            && matches!(
                k.node(ty),
                Node::With(..) | Node::Const | Node::App(..) | Node::Not(_) | Node::Var(_)
            )
        {
            self.offers.push((self.clauses.len(), id, line));
        }
        // A checked rigid conclusion can contain a field that has no
        // first-order representation. Keep its source owner on the
        // same scoped index used by higher-order resolution.
        if inspect
            || !projected && k.rigid_head(ty).is_some()
            || k.rigid_head(ty).is_none()
                && matches!(k.node(ty), Node::Const | Node::Var(_) | Node::App(..))
        {
            let family = self.result_family(k, ty);
            self.resolution.entry(family).or_default().push(id);
        }
        Ok(())
    }
    pub fn aggregate(&self, name: &str, arity: usize) -> Option<Aggregate> {
        self.aggregates
            .iter()
            .copied()
            .find(|op| op.signature() == (name, arity))
    }

    pub fn fused(&self, name: &str, n: usize) -> bool {
        self.permutations.get(name) == Some(&n)
    }

    pub fn clause(
        &mut self,
        k: &mut Kernel,
        t: Id,
        line: usize,
        label: &str,
        typed: bool,
    ) -> Result<bool, String> {
        self.project_clause(k, t, line, label, typed, &HashMap::new())
    }

    fn project_clause(
        &mut self,
        k: &mut Kernel,
        mut t: Id,
        line: usize,
        label: &str,
        typed: bool,
        decisions: &HashMap<usize, (String, Vec<Id>)>,
    ) -> Result<bool, String> {
        let mut spine = Vec::new();
        let mut f = Frame {
            checked: typed,
            ..Frame::default()
        };
        let mut body = Vec::new();
        let mut guards = Vec::new();
        let mut partial = false;
        while let Node::Pi(q, dom, cod, visibility) = k.node(t) {
            if visibility != Binder::Arrow {
                let v = f.parameter(k, q, dom, visibility)?;
                f.binders.push(Some(v));
                spine.push(if visibility == Binder::Implicit {
                    Argument::Implicit(v)
                } else {
                    Argument::Explicit(v)
                });
                // A transparent alias preserves the domain, including the
                // nonnegativity of an input that is later widened to int.
                let dom = if typed
                    && matches!(k.node(dom), Node::Const | Node::App(_, _))
                    && k.rigid_head(dom).is_none()
                {
                    k.whnf(dom)?
                } else {
                    dom
                };
                match k.spelling(dom) {
                    Some("nat") => guards.push((builtin::NATURAL, v)),
                    Some("int") => guards.push(("$integer", v)),
                    _ => (),
                }
            } else if let Some((name, fields)) = decisions.get(&spine.len()) {
                // Pass all operands in logical order, before complementing
                // or splitting comparisons in the decision arm.
                f.named_field = true;
                let args = fields
                    .iter()
                    .map(|&x| f.operand(k, x).unwrap_or_else(|| f.put(Term::Pending)))
                    .collect();
                f.named_field = false;
                let slot = f.put(Term::Call(name.clone(), args));
                body.push(slot);
                spine.push(Argument::Premise(slot));
                f.binders.push(None);
            } else if typed && Arithmetic::decision(k, dom) {
                // Direct comparisons retain a proof slot through ANF.
                let start = body.len();
                if f.decision(k, dom, &mut body).is_none() {
                    body.push(f.put(Term::Pending));
                }
                spine.push(match (&body[start..], k.node(dom)) {
                    ([slot], Node::App(..)) => Argument::Premise(*slot),
                    _ => Argument::Decide,
                });
                f.binders.push(None);
            } else {
                let mark = f.nodes.len();
                // A type alias can hide a hypothetical premise. Its
                // unexpanded spelling is not a relation to dispatch.
                let hidden_product = if typed
                    && matches!(k.node(dom), Node::Const | Node::App(..))
                    && k.rigid_head(dom).is_none()
                {
                    let exposed = k.whnf(dom)?;
                    matches!(k.node(exposed), Node::Pi(..))
                } else {
                    false
                };
                let premise = if hidden_product { None } else { f.goal(k, dom) };
                let g = match premise {
                    Some(g) => g,
                    None if typed => {
                        f.truncate(mark);
                        partial = true;
                        f.put(Term::Pending)
                    }
                    None => return Ok(false),
                };
                body.push(g);
                spine.push(Argument::Premise(g));
                f.binders.push(None);
            }
            t = cod;
        }
        let mark = f.nodes.len();
        let logical = typed
            && match k.node(t) {
                Node::With(..) | Node::Not(_) => views::decision::raw(k, t)?,
                Node::App(..) => match k.rigid_head(t) {
                    Some(head) => k.comparison_head(head),
                    None => views::decision::raw(k, t)?,
                },
                _ => false,
            };
        f.named_field = logical;
        let direct = if partial { None } else { f.goal(k, t) };
        let head = if direct.is_none() && logical {
            // A connective or higher-order argument can hide every
            // first-order coordinate. Project the checked conclusion
            // from the original binder slots in the stable arena.
            f.truncate(mark);
            let mut fields = Vec::new();
            for i in (0..f.binders.len()).rev() {
                fields.push(f.binders[i].unwrap_or_else(|| f.put(Term::Pending)));
            }
            Some(f.put(Term::Call(views::decision::RAW.into(), fields)))
        } else {
            direct
        };
        let head_id = match head {
            Some(h) => h,
            None if typed => {
                f.truncate(mark);
                let Some(h) = f.scalar_head(k, t)? else {
                    return Ok(false);
                };
                h
            }
            None => return Ok(false),
        };
        f.resolve_arithmetic(k)?;
        let Term::Call(name, mut head) = f.nodes[head_id].clone() else {
            return Ok(false);
        };
        f.truncate(head_id);
        for (guard, v) in guards {
            body.push(f.put(Term::Call(guard.to_string(), vec![v])));
        }
        let ids = crate::anf::normalize(&mut f.nodes, &mut head, &mut body);
        for arg in &mut spine {
            *arg = arg.map(|id| ids[id]);
        }
        lower_casts(&mut f.nodes, &mut body);
        let returned = f.checked_positions(k, &ids)?;
        self.clauses.push(Clause {
            returned,
            label: label.to_string(),
            constructor: typed.then(|| label.to_string()),
            spine,
            name,
            head,
            indices: Vec::new(),
            body,
            nodes: f.nodes,
            line,
        });
        Ok(true)
    }
    pub fn query(
        &mut self,
        k: &mut Kernel,
        t: Id,
        all: bool,
        written: &HashSet<Id>,
        scope: &Scope,
    ) -> Result<(), String> {
        self.marked_query(k, t, all, written, scope, Vec::new())
    }

    pub(crate) fn marked_query(
        &mut self,
        k: &mut Kernel,
        t: Id,
        all: bool,
        written: &HashSet<Id>,
        scope: &Scope,
        public: Vec<usize>,
    ) -> Result<(), String> {
        let mut f = Frame {
            written: Some(written),
            ..Frame::default()
        };
        let call = f.goal(k, t).ok_or("expected a query goal".to_string())?;
        if matches!(&f.nodes[call], Term::Call(name, _) if k.declared(name)) {
            f.applied = computed::applications(k, &f.nodes[..call], &[], scope)?;
        }
        let expansions = f.expansions(k, &mut self.signatures, call, scope, None)?;
        let delayed = expansions.delayed(&f, call, scope);
        let signed = f.resolve_arithmetic(k)?;
        let mut setup = vec![call];
        let ids = crate::anf::normalize(&mut f.nodes, &mut [], &mut setup);
        let root = setup.pop().ok_or("expected a query goal".to_string())?;
        // A top-level equality produces substitutions. Keep source
        // order and translate the variable addresses through ANF.
        let mut bindings = Vec::new();
        if matches!(&f.nodes[root], Term::Call(op,_) if op == "=") {
            bindings.extend(f.vars.into_iter().map(|(name, id)| (name, ids[id])));
            bindings.sort_by_key(|(_, id)| *id);
        }
        let mut q = Query::new(f.nodes, setup, root, all);
        q.bindings = bindings;
        if q.typed(k) {
            q.checked_head = true;
            q.scope = scope.clone();
            q.computed.install(&f.applied, &ids);
            q.expand(k, expansions, &ids, &signed)?;
            if let Some(delayed) = delayed {
                q.delayed = Some(delayed.bind(ids, signed));
            }
        }
        if !public.is_empty() {
            let Term::Call(name, args) = &q.nodes[q.root] else {
                return Err("public requires a named query".into());
            };
            if k.declared(name) {
                let fields = self.signatures.parameters(k, name)?;
                if !matches!(&q.pattern()[q.root], Term::Call(_, full) if full.len() == fields.len())
                {
                    return Err("wrong query arity after public. Use (public) for a name".into());
                }
                if args.len() == fields.len() && public.iter().any(|&i| fields[i]) {
                    return Err("public cannot mark an implicit argument".into());
                }
                // A bare name could also have supplied an omitted index.
                if args.len() < fields.len()
                    && args.len() + public.len() >= fields.len()
                    && !f.braced.contains_key(&call)
                    && crate::scope::resolve(scope, "public").is_some_and(|p| k.declared(p))
                {
                    return Err(
                        "ambiguous public. Write the implicit arguments or parenthesize the name"
                            .into(),
                    );
                }
            }
            q.public = public;
        }
        self.queries.push(q);
        Ok(())
    }
}

// In the search heap, of_nat x has exactly the value of x, restricted to
// nonnegative inputs. Keep the explicit cast in the original query so that
// the LF checker still sees its argument, result sort and variable sharing.
fn lower_casts(nodes: &mut Vec<Term>, goals: &mut Vec<Id>) {
    for i in 0..nodes.len() {
        if let Term::Call(name, args) = &nodes[i] {
            if name == "of_nat" && args.len() == 1 {
                let x = args[0];
                nodes[i] = Term::Link(x);
                goals.push(nodes.len());
                nodes.push(Term::Call(builtin::NATURAL.to_string(), vec![x]));
            }
        }
    }
}

// A check-only value, such as decide or a lambda, can inhabit several
// different types. A source variable must have a single LF type.
struct Binding {
    value: Id,
    domain: Id,
}

// Check that the certificate instantiates the original query. Ground
// arguments, constructor names, and repeated variables are all significant.
impl Query {
    pub fn new(nodes: Vec<Term>, setup: Vec<Id>, root: Id, all: bool) -> Self {
        Self {
            nodes,
            pattern: None,
            forced: Vec::new(),
            checked_head: false,
            family_route: None,
            returned: Returned::default(),
            public: Vec::new(),
            lists: Vec::new(),
            fields: Vec::new(),
            domains: Vec::new(),
            delayed: None,
            scope: Scope::default(),
            setup,
            root,
            all,
            bindings: Vec::new(),
            computed: computed::Operands::default(),
        }
    }

    /// Zero-based argument positions in the written query, before insertion
    /// of implicit fields. Repeated operands keep their distinct positions.
    pub fn public_positions(&self) -> &[usize] {
        &self.public
    }

    pub fn instantiate(&self) -> (Vec<Term>, Vec<Id>) {
        let mut heap: Vec<_> = self.pattern().iter().map(|t| t.shift(0)).collect();
        let mut setup = self.setup.clone();
        // Keep the original hole in the pattern for caller-directed
        // elaboration and the exact query graph. Only search fills it.
        for (slot, info) in &self.forced {
            heap[*slot] = Term::Forced(info.clone());
        }
        // Search and caller evidence share every argument slot. Keep
        // the given LF spine intact for independent replay.
        for &i in &self.lists {
            let Term::Call(_, args) = &heap[i] else {
                unreachable!()
            };
            let index = ListIndex::Written {
                ty: args[0],
                call: heap.len(),
            };
            let cell = match args[..] {
                [_] => Term::Nil(index),
                [_, x, xs] => Term::Cons(index, x, xs),
                _ => unreachable!(),
            };
            let call = std::mem::replace(&mut heap[i], cell);
            heap.push(call);
        }
        self.computed.instantiate(&mut heap, &mut setup);
        lower_casts(&mut heap, &mut setup);
        (heap, setup)
    }
    pub fn visible_term(&self, k: &mut Kernel, term: Id) -> Result<bool, String> {
        crate::lf_parse::Candidates {
            objects: &[],
            scope: &self.scope,
        }
        .visible(k, term)
    }

    pub fn in_scope(&self, name: &str) -> bool {
        crate::lf_parse::visible(&self.scope, name)
    }

    pub fn pattern(&self) -> &[Term] {
        self.pattern.as_deref().unwrap_or(&self.nodes)
    }

    pub fn inferred_fields(&self) -> &[FieldConstraint] {
        &self.fields
    }

    pub fn typed(&self, k: &Kernel) -> bool {
        matches!(&self.nodes[self.root],Term::Call(name,_) if k.declared(name))
    }
    // ANF temporaries share a computation, while each occurrence
    // has its own LF domain. Source variables still share one term.
    fn result_slots(&self) -> impl Iterator<Item = Id> + '_ {
        self.setup
            .iter()
            .filter_map(|&step| match self.nodes[step] {
                Term::Define(out, _) => Some(out),
                _ => None,
            })
    }

    pub fn matches_claim(&self, k: &mut Kernel, goal: Id, inputs: &[Word]) -> Result<(), String> {
        self.match_source(k, goal, inputs, false)
    }

    pub(crate) fn match_source(
        &self,
        k: &mut Kernel,
        goal: Id,
        inputs: &[Word],
        numeric: bool,
    ) -> Result<(), String> {
        if let Some(delayed) = &self.delayed {
            let checked = delayed.checked(k, self, goal)?;
            return checked.match_source(k, goal, inputs, numeric);
        }
        let mut bound = HashMap::<Id, Binding>::new();
        let mut signed_inputs = HashSet::new();
        let mut results: HashMap<_, _> = self.result_slots().map(|i| (i, Vec::new())).collect();
        let mut stack = vec![(self.root, goal, crate::lf::TYPE)];
        while let Some((pattern, value, domain)) = stack.pop() {
            if !self.computed.formulas.is_empty() {
                k.tick()?;
            }
            if let Some(expected) = self.scalar_operand(pattern) {
                // A presented application still has to match the original
                // spine. A numeric answer uses the checked scalar result.
                let applied = matches!(&self.nodes[pattern], Term::Call(_, xs) if !xs.is_empty());
                let literal = computed::literal(k, value);
                if !applied || literal {
                    if !expected.matches(k, value)? {
                        return Err("certificate does not match the source query".into());
                    }
                    continue;
                }
            }
            let ok = match &self.pattern()[pattern] {
                Term::Free => {
                    if let Some(uses) = results.get_mut(&pattern) {
                        if let Some(f) = self.computed.formulas.get(&pattern) {
                            if !computed::literal(k, value) {
                                self.match_operation(
                                    k,
                                    *f,
                                    value,
                                    inputs,
                                    &mut signed_inputs,
                                    &mut stack,
                                )?;
                            }
                        }
                        uses.push(value);
                        true
                    } else if let Some(prev) = bound.get(&pattern) {
                        k.equal(prev.domain, domain)? && k.equal(prev.value, value)?
                    } else {
                        bound.insert(pattern, Binding { value, domain });
                        true
                    }
                }
                Term::Nil(_) => matches!((k.list_ops(),k.node(value)),
                    (Some((nil,_)),Node::App(head,_)) if head==nil),
                Term::Cons(_, first, tail) => {
                    if let (Some((_, cons)), Node::App(cell, rest)) = (k.list_ops(), k.node(value))
                    {
                        if let Node::App(at, head) = k.node(cell) {
                            if let Node::App(id, element) = k.node(at) {
                                stack.push((*first, head, element));
                                stack.push((*tail, rest, domain));
                                id == cons
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Term::Dictionary(d) => d.at(k, domain, &self.scope)? == Some(value),
                Term::Call(name, args) => {
                    // Elaboration inserts of_nat when a declared natural
                    // meets an integer domain, even if a source argument
                    // was open. The checked goal establishes both sorts.
                    // An explicit cast remains part of the source spine.
                    let mut h = match k.node(value) {
                        Node::App(op, x)
                            if op == k.of_nat && k.lookup(name).is_ok_and(|decl| decl != op) =>
                        {
                            x
                        }
                        _ => value,
                    };
                    let start = stack.len();
                    for &arg in args.iter().rev() {
                        let Node::App(f, x) = k.node(h) else {
                            return Err("wrong query arity".to_string());
                        };
                        stack.push((arg, x, crate::lf::TYPE));
                        h = f;
                    }
                    if !matches!(k.node(h), Node::Const) || k.spelling(h) != Some(name.as_str()) {
                        return Err("certificate does not match the source query".into());
                    }
                    // Recover each argument's expected type from the checked
                    // application, including actual implicit indices.
                    let mut ty = k.constant_type(h);
                    for (_, x, expected) in stack[start..].iter_mut().rev() {
                        // An exposed product already gives the domain. Only a
                        // hidden telescope requires a conversion step.
                        if !matches!(k.node(ty), Node::Pi(..)) {
                            ty = k.whnf(ty)?;
                        }
                        let Node::Pi(_, dom, body, _) = k.node(ty) else {
                            return Err("wrong query arity".into());
                        };
                        *expected = dom;
                        ty = if k.fixed_under(body, 0) {
                            body
                        } else {
                            k.subst(body, *x)?
                        };
                    }
                    true
                }
                _ => false,
            };
            if !ok {
                return Err("certificate does not match the source query".to_string());
            }
        }
        self.check_calculations(k, &bound, &results, inputs, numeric, &signed_inputs)
    }
}
