//! Explicit LF checking. The private KIND classifier cannot occur in source.
//! Conversion unfolds only checked, nonrecursive definitions. The arena stores
//! terms before reduction so typing and resource checking see the original uses.
#[cfg(all(test, feature = "bench"))]
#[path = "../../tests/bench/answer_trace.rs"]
pub(crate) mod answer_trace;
#[cfg(all(test, feature = "bench"))]
#[path = "../../tests/bench/bench_nbe.rs"]
mod bench_nbe;
#[path = "checking.rs"]
mod checking;
#[path = "classes.rs"]
mod classes;
#[path = "coherence.rs"]
mod coherence;
#[path = "core_text.rs"]
mod core_text;
#[path = "data.rs"]
mod data;
#[path = "evidence.rs"]
pub(crate) mod evidence;
#[path = "freeze.rs"]
mod freeze;
#[path = "modes.rs"]
pub mod modes;
#[path = "nbe.rs"]
mod nbe;
#[path = "relocate.rs"]
mod relocate;
pub(crate) use relocate::Relocation;
#[path = "worlds.rs"]
mod worlds;
use crate::number::{Pool, Word};
use crate::usage::Qty;
use std::collections::{HashMap, HashSet};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc,
};

/// One-way cancellation shared by a check and any isolated proposals it starts.
#[derive(Clone)]
pub struct Interrupt(Arc<AtomicBool>);

impl Default for Interrupt {
    fn default() -> Self {
        Self(Arc::new(AtomicBool::new(false)))
    }
}
impl Interrupt {
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Release);
    }
    pub fn cancelled(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }
}

pub type Id = usize;
pub const KIND: Id = 0;
pub const TYPE: Id = 1;
pub const NAT: Id = 2;
pub const INT: Id = 3;

/// Names are presentation metadata. Anonymous evidence keeps its own
/// lexical slot through substitution, readback and arena relocation.
#[derive(Clone, PartialEq, Eq)]
pub enum BinderName {
    Named(String),
    Evidence,
}

impl BinderName {
    pub fn hint(&self) -> &str {
        match self {
            Self::Named(name) => name,
            Self::Evidence => "_",
        }
    }
}

// A reader supplies the next connective or the value of a ground
// comparison. Both children must be decidable, in either polarity.
pub enum Decision {
    Truth(bool),
    Both(Id, Id),
    Not(Id),
}

impl Decision {
    pub fn compare(lt: bool, p: &Pool, x: Word, y: Word) -> Self {
        Self::Truth(if lt { p.less(x, y) } else { !x.same(y) })
    }

    pub fn evaluate<E>(t: Id, read: &mut impl FnMut(Id) -> Result<Self, E>) -> Result<bool, E> {
        match read(t)? {
            Self::Truth(b) => Ok(b),
            Self::Not(a) => Ok(!Self::evaluate(a, read)?),
            Self::Both(a, b) => {
                let x = Self::evaluate(a, read)?;
                let y = Self::evaluate(b, read)?;
                Ok(x && y)
            }
        }
    }
}

// Bound paths in submitted syntax. Inert terminal evidence checks
// each suspended operand independently (see evidence::Depth).
// This is neither a host-stack bound for dependent conversion nor
// a substitute for the independent visit budget.
pub const MAX_CHECK_DEPTH: usize = 256;

// Visibility guides elaboration and proof printing. Conversion and
// resource accounting concern only the underlying dependent product.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Binder {
    Arrow,
    Named(usize),
    Implicit,
}

// The domain of a beta-opened argument is checked under its original
// binder. A named transparent definition never has that privilege.
pub(crate) enum LocalCheck {
    Definition(Option<Id>),
    Argument(Qty, Binder, Id),
}

pub(crate) enum NaturalOp {
    Add,
    Mul,
}

// Structural equality uses addresses in a single kernel and number pool.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Node {
    Symbol(usize), // untrusted search syntax, excluded from kernel judgments
    Kind,
    Type,
    Const,
    Var(usize),
    Num(Word),
    Integer(Word),
    Pi(Qty, Id, Id, Binder),
    Lam(usize, Id),
    App(Id, Id),
    With(Id, Id),
    Pair(Id, Id),
    Proj(bool, Id),
    Inj(bool, Id),
    Cases(Id, Id, Id),
    Not(Id),
    Cut(Id, Id),
    Counter(Id, Id),
    Unpack(Id, Id),
    Decide,
}
use Node::*;

impl Node {
    // Substitution visits fields in syntax order. Only a lambda body
    // and the codomain of a product cross a binder.
    #[inline]
    pub(crate) fn child(&mut self, index: usize) -> Option<(&mut Id, usize)> {
        match (self, index) {
            (Lam(_, b), 0) | (Pi(_, _, b, _), 1) => Some((b, 1)),
            (Pi(_, a, _, _) | Not(a) | Inj(_, a) | Proj(_, a) | Cases(a, _, _), 0)
            | (Cases(_, a, _), 1)
            | (Cases(_, _, a), 2)
            | (App(a, _) | Pair(a, _) | With(a, _) | Unpack(a, _) | Cut(a, _) | Counter(a, _), 0)
            | (App(_, a) | Pair(_, a) | With(_, a) | Unpack(_, a) | Cut(_, a) | Counter(_, a), 1) => {
                Some((a, 0))
            }
            _ => None,
        }
    }
}

// Elimination frames encountered from the outside of a stuck application.
enum Frame<T> {
    Argument(T),
    Projection(bool),
}

// Ascriptions belong to one quotation, never to the source language,
// definitions or evidence graphs. Each fresh output occurrence is checked.
pub struct Readback {
    term: Id,
    ascriptions: HashMap<Id, Id>,
    // Checked application sites whose implicit argument is class evidence.
    dictionaries: HashSet<Id>,
}

/// Visibility at a checked declaration, before later declarations can
/// shadow binder names or change the set of open library aliases.
#[derive(Clone, Copy)]
pub struct PrintScope {
    end: usize,
    uses: Uses,
}

type Module<'a> = Option<(&'a str, PrintScope)>;

fn local_name<'a>(name: &'a str, module: Module<'_>) -> &'a str {
    if let Some((owner, _)) = module {
        if let Some((prefix, short)) = name.split_once("::") {
            if prefix == owner && !short.contains("::") {
                return short;
            }
        }
    }
    name
}

struct Pretty<'a> {
    surface: bool,
    names: &'a mut Vec<String>,
    domains: Vec<Id>,
}

#[derive(Default)]
struct PrintedDomains {
    previous: Option<(Qty, Id, bool)>,
    groups: Vec<PrintedGroup>,
}

struct PrintedGroup {
    // Anonymous constraints share brackets, never binder names.
    names: Option<String>,
    domain: String,
    hidden: bool,
}

impl PrintedDomains {
    fn append(
        &mut self,
        k: &Kernel,
        (q, ty, hidden): (Qty, Id, bool),
        name: &str,
        depth: usize,
        domain: impl FnOnce() -> String,
    ) -> &str {
        if self.previous.is_some_and(|(r, old, implicit)| {
            r == q && hidden == implicit && k.same_domain(old, ty, 0, depth)
        }) {
            let group = self.groups.last_mut().unwrap().names.as_mut().unwrap();
            group.push(' ');
            group.push_str(name);
        } else {
            self.groups.push(PrintedGroup {
                names: Some(format!("{}{name}", Kernel::grade(q))),
                domain: domain(),
                hidden,
            });
        }
        self.previous = Some((q, ty, hidden));
        &self.groups.last().unwrap().domain
    }

    // Consecutive constraints share one bracketed group. Each
    // entry is a class application with its own carrier.
    fn constraint(&mut self, domain: &str) {
        self.previous = None;
        let text = domain
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .unwrap_or(domain);
        if let Some(group) = self.groups.last_mut().filter(|g| g.names.is_none()) {
            group.domain.push_str(", ");
            group.domain.push_str(text);
        } else {
            self.groups.push(PrintedGroup {
                names: None,
                domain: text.to_owned(),
                hidden: false,
            });
        }
    }

    fn finish(self) -> String {
        let mut out = String::new();
        let mut braced = false;
        for PrintedGroup {
            names,
            domain,
            hidden,
        } in self.groups
        {
            if braced && !hidden {
                out.push('}');
            }
            if !out.is_empty() {
                out.push_str(", ");
            }
            if hidden && !braced {
                out.push('{');
            }
            if let Some(names) = names {
                out.push_str(&names);
                out.push_str(" : ");
                out.push_str(&domain);
            } else {
                out.push('[');
                out.push_str(&domain);
                out.push(']');
            }
            braced = hidden;
        }
        if braced {
            out.push('}');
        }
        out
    }
}

// Each key records the term, its exact expected type and the live phase.
// Instantiating a codomain can rebuild an application such as list nat.
// Keep its two children, never the temporary address of that application.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum CheckedArgument {
    Constant(Id, Id, bool),
    Applied(Id, Id, Id, bool),
}

#[derive(Default)]
struct CheckedArguments {
    end: Id,
    tree_cost: bool,
    // Reuse storage only within a proof. Neither substitution nor
    // conversion carries any term or result into the next operation.
    parents: Vec<(Node, usize, usize)>,
    conversion: nbe::Scratch,
    // A live lambda pays its stable check cost on reuse. An
    // erased lambda pays one step for each further incoming edge.
    lambdas: HashMap<(Id, Id, bool), usize>,
    erased_count: usize,
    verified: HashSet<CheckedArgument>,
}

impl CheckedArguments {
    fn key(&self, k: &Kernel, t: Id, ty: Id, q: Qty, env: &Residual) -> Option<CheckedArgument> {
        // All stored addresses and their transitive children predate this
        // judgment. A linear argument may inherit resources, so require
        // the same empty input as a fresh check in this phase.
        if self.tree_cost
            || !k.context.is_empty()
            || !env.empty()
            || t >= self.end
            || !matches!(k.node(t), App(..))
            || !k.fixed_under(t, 0)
            || !k.fixed_under(ty, 0)
        {
            return None;
        }
        let live = env.live && q != Qty::Zero;
        match k.node(ty) {
            Const if q != Qty::One && ty < self.end => Some(CheckedArgument::Constant(t, ty, live)),
            App(f, x) if f < self.end && x < self.end => {
                Some(CheckedArgument::Applied(t, f, x, live))
            }
            _ => None,
        }
    }
}

// A checked argument either consumes the incoming residual (linear)
// or borrows a fresh phase and returns the original residual.
enum Argument {
    Cached(Residual),
    Check(Residual, Return),
}

struct Return {
    saved: Option<Residual>,
    memo: Memo,
}

enum Memo {
    None,
    Lambda {
        key: (Id, Id, bool),
        before: usize,
        erased_count: usize,
        arena: (usize, usize),
    },
    Application(CheckedArgument, usize),
}

// The declared type and its weak head serve different purposes during
// readback. Keep both until the body has checked under these binders.
struct Target {
    term: Id,
    ty: Id,
    expected: Id,
    base: usize,
    binders: Vec<(Id, Id, usize)>,
}

// Conversion and closed arithmetic can give a definitive negative
// answer. A stuck computation or failed check cannot. Written source
// judgments preserve this distinction through their nested operands.
pub(crate) enum CheckError {
    Source(String),
    Mismatch(String),
    Other(String),
}

impl From<&str> for CheckError {
    fn from(message: &str) -> Self {
        Self::Other(message.into())
    }
}

impl From<String> for CheckError {
    fn from(message: String) -> Self {
        Self::Other(message)
    }
}

impl From<CheckError> for String {
    fn from(error: CheckError) -> Self {
        match error {
            CheckError::Source(message)
            | CheckError::Mismatch(message)
            | CheckError::Other(message) => message,
        }
    }
}

// Discovery probes can either compare checked spines or ask if the
// selected application leaves an independent scalar choice open.
pub enum Observation<'a> {
    Distinct(&'a mut SpineSet),
    Scalar(&'a mut bool),
}

struct ScalarOperand {
    root: Id,
    open: bool,
}

enum Annotations<'a> {
    Scalar(&'a mut ScalarOperand),
    None,
    Shared(&'a mut CheckedArguments),
    Record(&'a mut HashMap<Id, Option<Id>>),
    Recheck(&'a mut Readback),
}

impl Annotations<'_> {
    fn record(&mut self, t: Id, a: Id) {
        if let Self::Record(types) = self {
            // A shared node can occur in unrelated telescopes. Never
            // guess if the same syntax gets two different derivations.
            let entry = types.entry(t).or_insert(Some(a));
            if *entry != Some(a) {
                *entry = None;
            }
        }
    }
    fn lookup(&self, t: Id) -> Option<Id> {
        match self {
            Self::Recheck(nf) => nf.ascriptions.get(&t).copied(),
            _ => None,
        }
    }
}

// The lexical telescope is stable, including under substitution. The
// residual tracks only the still available linear hypotheses. Lookup
// physically removes a key. Erased checking only uses the telescope.
#[derive(Clone, PartialEq, Eq)]
pub struct Residual {
    live: bool,
    linear: HashSet<usize>,
}
impl Residual {
    fn new(live: bool) -> Self {
        Self {
            live,
            linear: HashSet::new(),
        }
    }
    pub fn empty(&self) -> bool {
        self.linear.is_empty()
    }
    pub fn only_before(&self, depth: usize) -> bool {
        self.linear.iter().all(|&i| i < depth)
    }
    pub fn restrict(&self, grades: &mut [Qty]) {
        for (i, q) in grades.iter_mut().enumerate() {
            if *q == Qty::One && !self.available(i) {
                *q = Qty::Zero;
            }
        }
    }
    pub fn available(&self, level: usize) -> bool {
        self.linear.contains(&level)
    }
}

#[derive(Clone)]
struct Local {
    ty: Id,
    // Eligibility survives type checking in an erased phase.
    given: bool,
    grade: Qty,
    name: Option<usize>,
}
// A bundle has one checked identity per kernel. Its source names can
// be opened independently by each file sharing that signature.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum Library {
    Lists,
    Foundation,
    Constraints,
    Relations,
}

impl Library {
    pub(crate) fn resolve(name: &str) -> Option<Self> {
        Some(match name {
            "lists" => Self::Lists,
            "foundation" => Self::Foundation,
            "constraints" => Self::Constraints,
            "relations" => Self::Relations,
            _ => return None,
        })
    }

    pub(crate) fn projects(self) -> bool {
        matches!(self, Self::Constraints | Self::Relations)
    }

    // @ cannot begin an LF identifier or an import. Even a user module
    // named lists or foundation has a distinct declaration namespace.
    pub(crate) fn prefix(self) -> &'static str {
        match self {
            Self::Lists => "@lists::",
            Self::Foundation => "@foundation::",
            Self::Constraints => "@constraints::",
            Self::Relations => "@relations::",
        }
    }
}

#[derive(Clone, Copy, Default, Eq, PartialEq)]
pub(crate) struct Uses {
    lists: bool,
    foundation: bool,
    constraints: bool,
    relations: bool,
}

impl Uses {
    fn active(self, lib: Library) -> bool {
        match lib {
            Library::Lists => self.lists,
            Library::Foundation => self.foundation,
            Library::Constraints => self.constraints,
            Library::Relations => self.relations,
        }
    }
}

#[derive(Clone)]
struct Bundle {
    library: Library,
    aliases: Arc<HashMap<String, Id>>,
}

// A proposal adds syntax to one immutable declaration prefix. The
// enclosing parser can roll that syntax back after every attempt.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ProposalMark {
    nodes: usize,
    names: usize,
    values: usize,
}

// Clones are independent kernels. Even equal arena sizes and names
// cannot authorize resumption across their proposal boundaries.
#[derive(Default)]
struct ProposalOwner(Option<Arc<()>>);
impl Clone for ProposalOwner {
    fn clone(&self) -> Self {
        Self::default()
    }
}

pub struct Proposal {
    owner: Arc<()>,
    mark: ProposalMark,
    terms: Vec<Node>,
    loose: Vec<usize>,
    names: Vec<BinderName>,
}

impl Proposal {
    pub fn matches(&self, k: &Kernel) -> bool {
        k.proposal_owner
            .0
            .as_ref()
            .is_some_and(|id| Arc::ptr_eq(id, &self.owner))
            && self.terms.len() >= self.mark.nodes
            && k.proposal_mark() == self.mark
    }
    fn swap(&mut self, k: &mut Kernel) {
        std::mem::swap(&mut k.nodes, &mut self.terms);
        std::mem::swap(&mut k.loose, &mut self.loose);
        std::mem::swap(&mut k.names, &mut self.names);
    }

    // Only an owned proposal crosses this boundary. Restore both
    // arenas, including failed and exhausted attempts.
    pub fn with(
        &mut self,
        k: &mut Kernel,
        run: impl FnOnce(&mut Kernel) -> Result<Option<String>, String>,
    ) -> Result<Option<String>, String> {
        assert!(self.matches(k));
        self.swap(k);
        let answer = k.branch_proposal(run);
        self.swap(k);
        // A child may reserve more space than the retained prefix.
        // Release such an entry rather than pinning an unbounded tail.
        if self.terms.capacity() * size_of::<Node>()
            + self.names.capacity() * size_of::<BinderName>()
            + self.loose.capacity() * size_of::<usize>()
            > 1 << 21
        {
            self.terms = Vec::new();
            self.names = Vec::new();
            self.loose = Vec::new();
        }
        answer
    }
}

// Only at a declaration boundary in the same kernel. Snapshots refer
// to immutable prefixes of the arenas and do not clone the signature.
#[derive(Clone, Copy)]
pub(crate) struct Mark {
    declarations: usize,
    projections: usize,
    classes: usize,
    instances: usize,
    frozen: usize,
    worlds: usize,
    blocks: usize,
    modes: usize,
    orders: usize,
    nodes: usize,
    names: usize,
    values: usize,
    fuel: usize,
    implicit: bool,
    signed: bool,
    quotient: Option<(Id, Id)>,
    list_ops: Option<(Id, Id)>,
    bundles: usize,
    uses: Uses,
}
// A global's syntax address is also its declaration order. Keep one
// spelling shared between the two directions of name resolution.
#[derive(Clone)]
struct Declaration {
    id: Id,
    name: Arc<str>,
    ty: Id,
    body: Option<Id>,
}

enum HeadStop {
    Normal,
    Projection,
    Name,
}

// Rigid heads still differ operationally. Constructors can enable
// elimination, and a widening can compute on a natural literal.
enum Rigid {
    Parameter,
    Constructor,
    Widening,
}

// Keep product domains in their original lexical prefixes. Unfolding a
// result alias can expose new binders before the actual clause head.
pub(crate) struct Clause {
    pub(crate) slots: Vec<(Qty, Id, Binder)>,
    pub(crate) result: Id,
}

// Local to one head and one lexical telescope. Only %apply can turn
// distinct candidate atoms into the same projected expression.
#[derive(Default)]
pub struct SpineSet {
    table: Option<evidence::Graph>,
    roots: HashSet<usize>,
}

impl SpineSet {
    pub fn checked(scope: &crate::scope::Scope) -> Self {
        Self {
            table: Some(evidence::Graph::new(scope)),
            roots: HashSet::new(),
        }
    }
}

#[derive(Clone)]
pub struct Kernel {
    #[cfg(all(test, feature = "bench"))]
    observed_case: Option<data::method::Observation>,
    #[cfg(all(test, feature = "bench"))]
    observed_motion: Option<Vec<data::method::Motion>>,
    #[cfg(all(test, feature = "bench"))]
    answer_trace: Option<Box<answer_trace::Trace>>,
    // Surface application notation, indexed by the declaring family.
    // The explicit checker only receives ordinary Proj and App nodes.
    projections: Vec<(Id, Vec<bool>)>,
    classes: Vec<classes::Class>,
    instances: Vec<classes::Instance>,
    by_carrier: HashMap<(Id, Id), usize>,
    frozen: Vec<(Id, HashSet<Id>)>,
    worlds: Vec<worlds::World>,
    blocks: Vec<worlds::Block>,
    modes: Vec<modes::Mode>,
    orders: Vec<modes::Order>,
    pub(crate) void: Id,
    pub(crate) one: Id,
    constructors: HashMap<Id, data::Constructor>,
    eliminators: HashMap<Id, usize>,
    nodes: Vec<Node>,
    loose: Vec<usize>,
    pub(crate) has_implicits: bool,
    pub(crate) signed: bool,
    // Optional bound on evaluated natural operations in a reader.
    // Normal LF arithmetic is arbitrary precision.
    pub(crate) natural_width: Option<usize>,
    pub(crate) of_nat: Id,
    int_add: Id,
    int_mul: Id,
    int_sub: Id,
    int_lt: Id,
    int_ne: Id,
    names: Vec<BinderName>,
    globals: HashMap<Arc<str>, Id>,
    decls: Vec<Declaration>,
    context: Vec<Local>,
    pub(crate) pool: Pool,
    fuel: usize,
    reserve: usize,
    interrupt: Option<Interrupt>,
    proposal_owner: ProposalOwner,
    add: Id,
    mul: Id,
    lt: Id,
    ne: Id,
    quotient: Option<(Id, Id)>,
    list_ops: Option<(Id, Id)>,
    bundles: Vec<Bundle>,
    pub(crate) uses: Uses,
}
impl Kernel {
    // Use declaration order, independently of scope hash-table order.
    // Public aliases and primitive names must resolve to this declaration
    // in the exact scope in which the proposal will be replayed.
    pub fn visible_types(&mut self, scope: &crate::scope::Scope) -> Result<Vec<Id>, String> {
        Ok(self.visible_type_heads(scope, false)?.0)
    }

    // Include families only when the caller can afford an application.
    // A class has its own constraint syntax, even at the same kind.
    pub fn visible_type_heads(
        &mut self,
        scope: &crate::scope::Scope,
        indexed: bool,
    ) -> Result<(Vec<Id>, Vec<Id>), String> {
        let mut types = Vec::new();
        let mut families = Vec::new();
        for i in 0..self.decls.len() {
            self.tick()?;
            let d = &self.decls[i];
            let (id, ty) = (d.id, d.ty);
            let heads = if ty == TYPE {
                &mut types
            } else if indexed && self.index_family(ty)? && self.class_methods(id).is_none() {
                &mut families
            } else {
                continue;
            };
            if self.spelling(id).is_some_and(|name| {
                !name.starts_with('@')
                    && crate::scope::visible(scope, name)
                    && self.global(name) == Some(id)
            }) {
                heads.push(id);
            }
        }
        Ok((types, families))
    }

    pub fn index_family(&mut self, mut kind: Id) -> Result<bool, String> {
        while let Pi(Qty::Zero, _, body, Binder::Implicit) = self.node(kind) {
            self.tick()?;
            kind = body;
        }
        if kind == TYPE {
            return Ok(false);
        }
        while let Pi(_, _, body, Binder::Arrow | Binder::Named(_)) = self.node(kind) {
            self.tick()?;
            kind = body;
        }
        Ok(kind == TYPE)
    }

    // The primitive signature contains the number sorts, their operations,
    // and two checked Church encodings. The surface layer installs all
    // remaining declarations before publishing the kernel to a caller.
    pub(crate) fn primitives() -> Self {
        let mut k = Self {
            #[cfg(all(test, feature = "bench"))]
            observed_case: None,
            #[cfg(all(test, feature = "bench"))]
            observed_motion: None,
            #[cfg(all(test, feature = "bench"))]
            answer_trace: None,
            projections: Vec::new(),
            classes: Vec::new(),
            instances: Vec::new(),
            by_carrier: HashMap::new(),
            frozen: Vec::new(),
            worlds: Vec::new(),
            blocks: Vec::new(),
            modes: Vec::new(),
            orders: Vec::new(),
            void: 0,
            one: 0,
            constructors: HashMap::new(),
            eliminators: HashMap::new(),
            nodes: vec![Kind, Type],
            loose: vec![0, 0],
            has_implicits: false,
            signed: false,
            natural_width: None,
            of_nat: 0,
            int_add: 0,
            int_mul: 0,
            int_sub: 0,
            int_lt: 0,
            int_ne: 0,
            names: Vec::new(),
            globals: HashMap::new(),
            decls: Vec::new(),
            context: Vec::new(),
            pool: Pool::new(),
            fuel: 100_000,
            reserve: 0,
            interrupt: None,
            proposal_owner: ProposalOwner::default(),
            add: 0,
            mul: 0,
            lt: 0,
            ne: 0,
            quotient: None,
            list_ops: None,
            bundles: Vec::new(),
            uses: Uses::default(),
        };
        k.declare("nat", TYPE, None).unwrap();
        k.declare("int", TYPE, None).unwrap();
        // Church encodings of the two positive units. In each body
        // the erased result parameter is the outermost binder.
        let r = k.remember_name("r".to_string());
        let here = k.push(Var(0));
        let outer = k.push(Var(1));
        let empty = k.push(Pi(Qty::Zero, TYPE, here, Binder::Named(r)));
        k.void = k.declare("void", TYPE, Some(empty)).unwrap();
        let pass = k.push(Pi(Qty::One, here, outer, Binder::Arrow));
        let one = k.push(Pi(Qty::Zero, TYPE, pass, Binder::Named(r)));
        k.one = k.declare("()", TYPE, Some(one)).unwrap();
        let unary = k.push(Pi(Qty::One, NAT, NAT, Binder::Arrow));
        let binary = k.push(Pi(Qty::One, NAT, unary, Binder::Arrow));
        k.add = k.declare("add", binary, None).unwrap();
        k.mul = k.declare("mul", binary, None).unwrap();
        let pred = k.push(Pi(Qty::Zero, NAT, TYPE, Binder::Arrow));
        let relation = k.push(Pi(Qty::Zero, NAT, pred, Binder::Arrow));
        k.ne = k.declare("ne", relation, None).unwrap();
        k.lt = k.declare("lt", relation, None).unwrap();
        let promote = k.arrow(NAT, INT).unwrap();
        k.of_nat = k.declare("of_nat", promote, None).unwrap();
        let unary = k.arrow(INT, INT).unwrap();
        let binary = k.arrow(INT, unary).unwrap();
        k.int_add = k.declare("int_add", binary, None).unwrap();
        k.int_mul = k.declare("int_mul", binary, None).unwrap();
        k.int_sub = k.declare("sub", binary, None).unwrap();
        let pred = k.push(Pi(Qty::Zero, INT, TYPE, Binder::Arrow));
        let relation = k.push(Pi(Qty::Zero, INT, pred, Binder::Arrow));
        k.int_ne = k.declare("int_ne", relation, None).unwrap();
        k.int_lt = k.declare("int_lt", relation, None).unwrap();
        k.check_closed(empty, TYPE, false).unwrap();
        k.check_closed(one, TYPE, false).unwrap();
        k
    }

    // Construction uses a separate budget. User elaboration starts with
    // a fresh allowance and no implicit binders seen in the input.
    pub(crate) fn begin(mut self, fuel: usize) -> Self {
        self.fuel = fuel;
        self.has_implicits = false;
        self
    }

    pub fn integer_head(&self, id: Id) -> bool {
        id == INT
            || id == self.of_nat
            || self.integer_op(id)
            || id == self.int_lt
            || id == self.int_ne
    }
    pub fn promoted(&self, op: Id) -> Option<Id> {
        if op == self.add {
            Some(self.int_add)
        } else if op == self.mul {
            Some(self.int_mul)
        } else if op == self.lt {
            Some(self.int_lt)
        } else if op == self.ne {
            Some(self.int_ne)
        } else {
            None
        }
    }
    fn integer_op(&self, op: Id) -> bool {
        op == self.int_add || op == self.int_mul || op == self.int_sub
    }
    fn calculate(&mut self, op: Id, mut x: Word, y: Word) -> Word {
        if op == self.int_add {
            self.pool.add(&mut x, y);
        } else if op == self.int_sub {
            self.pool.sub(&mut x, y);
        } else {
            self.pool.mul(&mut x, y);
        }
        x
    }
    pub fn void(&self) -> Id {
        self.void
    }

    // Re-home the proposed numeral in the current term arena before
    // the checker sees it. A pooled word is local to its own pool.
    // Preserve the same syntax as a parsed numeral. A nonnegative
    // literal at int gets its ordinary widening during elaboration.
    pub fn import_literal(&mut self, from: &Pool, n: Word) -> Id {
        let n = self.pool.import(from, n);
        self.push(if self.pool.negative(n) {
            Integer(n)
        } else {
            Num(n)
        })
    }

    pub fn pool(&self) -> &Pool {
        &self.pool
    }

    // Discovery may allocate terms or even declare assumptions. Only text
    // crosses back into the caller's signature. Charge failed attempts too.
    pub(crate) fn propose(
        &mut self,
        produce: impl FnOnce(&mut Self) -> Result<String, String>,
    ) -> Result<String, String> {
        let mut worker = self.clone();
        let result = produce(&mut worker);
        self.fuel = self.fuel.min(worker.fuel);
        result
    }

    // Addressed discovery starts at a declaration boundary. Only owned
    // output (no arena addresses) can survive the proposal, even on success.
    pub(crate) fn in_proposal<T>(
        &mut self,
        owner: Option<Arc<()>>,
        run: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let old = std::mem::replace(&mut self.proposal_owner.0, owner);
        let result = self.branch_proposal(run);
        self.proposal_owner.0 = old;
        result
    }
    pub(crate) fn branch_proposal<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.mark();
        let stop = self.interrupt.clone();
        let result = run(self);
        self.interrupt = stop;
        self.discard_failed(mark);
        result
    }

    // Discovery can normalize a domain to classify a search clause.
    // Only the classification escapes, never terms allocated in the probe.
    pub(crate) fn project<T>(&mut self, spent: &mut usize, f: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.mark();
        let result = f(self);
        *spent += mark.fuel - self.fuel;
        self.discard_failed(mark);
        result
    }

    pub(crate) fn replay_fork(&self, projection: usize) -> Self {
        let mut replay = self.clone();
        // Standalone verification never projects ordinary declarations.
        // All actual checking, including shared imports, stays charged.
        replay.fuel += projection;
        replay
    }

    pub(crate) fn replay_mark(&self, projection: usize) -> Mark {
        Mark {
            fuel: self.fuel + projection,
            ..self.mark()
        }
    }

    pub fn proposal_mark(&self) -> ProposalMark {
        ProposalMark {
            nodes: self.nodes.len(),
            names: self.names.len(),
            values: self.pool.mark(),
        }
    }

    // A new wide-number word would also require a pool snapshot. Fall
    // back to the original traversal in this case.
    pub fn proposal(&self, mark: ProposalMark, room: &mut usize) -> Option<Proposal> {
        if self.pool.mark() != mark.values || !self.context.is_empty() {
            return None;
        }
        *room = room
            .checked_sub(self.nodes.len().checked_mul(size_of::<Node>())?)?
            .checked_sub(self.loose.len().checked_mul(size_of::<usize>())?)?
            .checked_sub(self.names.len().checked_mul(size_of::<BinderName>())?)?;
        for n in &self.names {
            *room = room.checked_sub(n.hint().len())?;
        }
        Some(Proposal {
            owner: self.proposal_owner.0.clone()?,
            mark,
            terms: self.nodes.clone(),
            loose: self.loose.clone(),
            names: self.names.clone(),
        })
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark {
            declarations: self.decls.len(),
            projections: self.projections.len(),
            classes: self.classes.len(),
            instances: self.instances.len(),
            frozen: self.frozen.len(),
            worlds: self.worlds.len(),
            blocks: self.blocks.len(),
            modes: self.modes.len(),
            orders: self.orders.len(),
            nodes: self.nodes.len(),
            names: self.names.len(),
            values: self.pool.mark(),
            fuel: self.fuel,
            implicit: self.has_implicits,
            signed: self.signed,
            quotient: self.quotient,
            list_ops: self.list_ops,
            bundles: self.bundles.len(),
            uses: self.uses,
        }
    }
    // Equivalent to cloning and rewinding at a checked declaration
    // boundary. Copy only the prefix that this request may consult.
    pub(crate) fn fork_at(&self, m: Mark, stop: Option<&Interrupt>) -> Self {
        let decls = self.decls[..m.declarations].to_vec();
        let mut globals = HashMap::with_capacity(decls.len());
        let mut constructors = HashMap::new();
        let mut eliminators = HashMap::new();
        for d in &decls {
            globals.insert(d.name.clone(), d.id);
            if let Some(info) = self.constructors.get(&d.id) {
                constructors.insert(d.id, info.clone());
            }
            if let Some(&arity) = self.eliminators.get(&d.id) {
                eliminators.insert(d.id, arity);
            }
        }
        Self {
            #[cfg(all(test, feature = "bench"))]
            observed_case: None,
            #[cfg(all(test, feature = "bench"))]
            observed_motion: None,
            #[cfg(all(test, feature = "bench"))]
            answer_trace: None,
            projections: self.projections[..m.projections].to_vec(),
            classes: self.classes[..m.classes].to_vec(),
            instances: self.instances[..m.instances].to_vec(),
            by_carrier: self.instances[..m.instances]
                .iter()
                .enumerate()
                .map(|(i, d)| (d.key(), i))
                .collect(),
            frozen: self.frozen[..m.frozen].to_vec(),
            worlds: self.worlds[..m.worlds].to_vec(),
            blocks: self.blocks[..m.blocks].to_vec(),
            modes: self.modes[..m.modes].to_vec(),
            orders: self.orders[..m.orders].to_vec(),
            void: self.void,
            one: self.one,
            constructors,
            eliminators,
            nodes: self.nodes[..m.nodes].to_vec(),
            loose: self.loose[..m.nodes].to_vec(),
            has_implicits: m.implicit,
            signed: m.signed,
            natural_width: self.natural_width,
            of_nat: self.of_nat,
            int_add: self.int_add,
            int_mul: self.int_mul,
            int_sub: self.int_sub,
            int_lt: self.int_lt,
            int_ne: self.int_ne,
            names: self.names[..m.names].to_vec(),
            globals,
            decls,
            context: Vec::new(),
            pool: self.pool.prefix(m.values),
            fuel: m.fuel,
            reserve: 0,
            interrupt: stop.cloned(),
            proposal_owner: ProposalOwner::default(),
            add: self.add,
            mul: self.mul,
            lt: self.lt,
            ne: self.ne,
            quotient: m.quotient,
            list_ops: m.list_ops,
            bundles: self.bundles[..m.bundles].to_vec(),
            uses: m.uses,
        }
    }

    pub(crate) fn rewind(&mut self, m: Mark) {
        self.context.clear();
        self.projections.truncate(m.projections);
        self.classes.truncate(m.classes);
        for instance in self.instances.drain(m.instances..) {
            self.by_carrier.remove(&instance.key());
        }
        self.frozen.truncate(m.frozen);
        self.worlds.truncate(m.worlds);
        self.blocks.truncate(m.blocks);
        self.modes.truncate(m.modes);
        self.orders.truncate(m.orders);
        self.truncate(m.nodes);
        self.names.truncate(m.names);
        // A mark denotes a signature prefix. Remove only the declarations
        // installed since that mark, including their operational metadata.
        for decl in self.decls.drain(m.declarations..) {
            self.globals.remove(&decl.name);
            self.eliminators.remove(&decl.id);
            self.constructors.remove(&decl.id);
        }
        self.pool.rewind(m.values);
        self.has_implicits = m.implicit;
        self.signed = m.signed;
        self.quotient = m.quotient;
        self.list_ops = m.list_ops;
        self.bundles.truncate(m.bundles);
        self.uses = m.uses;
        self.fuel = m.fuel;
    }
    // An error cannot replenish the per-document checking budget.
    pub(crate) fn discard_failed(&mut self, mut m: Mark) {
        m.fuel = self.fuel;
        self.rewind(m);
    }
    pub(crate) fn using(&self, lib: Library) -> bool {
        self.uses.active(lib)
    }
    pub(crate) fn library(&self, lib: Library) -> Option<&HashMap<String, Id>> {
        self.bundles
            .iter()
            .find(|b| b.library == lib)
            .map(|b| b.aliases.as_ref())
    }
    // Only a currently resolved library alias can be qualified on
    // behalf of an imported clause. A user's homonym remains local.
    pub(crate) fn projected_name(&self, name: &str) -> Option<&str> {
        let id = self.global(name)?;
        self.bundles
            .iter()
            .find(|b| b.library.projects() && b.aliases.get(name) == Some(&id))?;
        Some(&self.decl(id).name)
    }
    pub(crate) fn register_library(&mut self, lib: Library, aliases: HashMap<String, Id>) {
        self.bundles.push(Bundle {
            library: lib,
            aliases: Arc::new(aliases),
        });
    }
    pub(crate) fn activate(&mut self, lib: Library) {
        match lib {
            Library::Lists => self.uses.lists = true,
            Library::Foundation => self.uses.foundation = true,
            Library::Constraints => self.uses.constraints = true,
            Library::Relations => self.uses.relations = true,
        }
    }
    pub(crate) fn close_libraries(&mut self) {
        self.uses = Uses::default();
    }
    // Only the checked declaration identities are needed at use sites.
    pub(crate) fn install_lists(&mut self, nil: Id, cons: Id) {
        self.list_ops = Some((nil, cons));
    }
    pub fn list_ops(&self) -> Option<(Id, Id)> {
        self.list_ops.filter(|_| self.uses.lists)
    }
    // Bracket syntax belongs to the installed constructors. Recover
    // their family from nil's result rather than matching a spelling.
    pub(crate) fn list_family(&self) -> Option<Id> {
        let (nil, _) = self.list_ops?;
        let Pi(_, _, result, _) = self.node(self.constant_type(nil)) else {
            return None;
        };
        match self.node(result) {
            App(list, _) => Some(list),
            _ => None,
        }
    }
    pub(crate) fn list_element(&self, ty: Id) -> Option<Id> {
        match self.node(ty) {
            App(head, element) if Some(head) == self.list_family() => Some(element),
            _ => None,
        }
    }
    pub(crate) fn install_quotient(&mut self, lift: Id, class: Id) {
        self.quotient = Some((lift, class));
    }
    // Match a saturated eliminator, identifying primitives by declaration
    // identity, never by the spelling of names in the input text.
    fn quotient_step(&mut self, g: Id, arg: Id) -> Result<Option<Id>, String> {
        let Some((lift, class)) = self.quotient else {
            return Ok(None);
        };
        let App(map, _) = self.nodes[g] else {
            return Ok(None);
        };
        let App(b, f) = self.nodes[map] else {
            return Ok(None);
        };
        let App(r, _) = self.nodes[b] else {
            return Ok(None);
        };
        let App(a, _) = self.nodes[r] else {
            return Ok(None);
        };
        let App(head, _) = self.nodes[a] else {
            return Ok(None);
        };
        if head != lift {
            return Ok(None);
        }
        let q = self.whnf(arg)?;
        let App(rel, x) = self.nodes[q] else {
            return Ok(None);
        };
        let App(ty, _) = self.nodes[rel] else {
            return Ok(None);
        };
        if let App(h, _) = self.nodes[ty] {
            if h == class {
                return Ok(Some(self.push(App(f, x))));
            }
        }
        Ok(None)
    }
    // This belongs to the operation, not a declaration's rollback mark.
    pub fn set_interrupt(&mut self, interrupt: &Interrupt) {
        self.interrupt = Some(interrupt.clone());
    }
    pub fn remaining_steps(&self) -> usize {
        self.fuel
    }
    // A discovery slice can park part of the caller's balance. Keep the
    // total visible to the meter, including on failure or on rollback.
    pub fn reserve_steps(&mut self, reserve: usize) {
        self.reserve = reserve.min(self.fuel);
    }
    /// Spendable balance for an operation delegated to another meter.
    pub fn available_steps(&self) -> usize {
        self.fuel.saturating_sub(self.reserve)
    }
    // Solver work performed outside the kernel draws on the same budget.
    pub fn charge(&mut self, spent: usize) {
        self.fuel -= spent.min(self.available_steps());
    }
    pub(crate) fn contains_node(&self, id: Id) -> bool {
        id < self.nodes.len()
    }
    pub fn check_budget(&self) -> Result<(), String> {
        if self.interrupt.as_ref().is_some_and(Interrupt::cancelled) {
            return Err("LF check cancelled".to_string());
        }
        if self.fuel <= self.reserve {
            return Err("LF step budget exhausted".to_string());
        }
        Ok(())
    }
    #[cfg_attr(all(test, feature = "bench"), track_caller)]
    pub fn tick(&mut self) -> Result<(), String> {
        self.check_budget()?;
        self.fuel -= 1;
        #[cfg(all(test, feature = "bench"))]
        if let Some(trace) = &mut self.answer_trace {
            trace.tick(std::panic::Location::caller());
        }
        Ok(())
    }
    fn truncate(&mut self, len: usize) {
        self.nodes.truncate(len);
        self.loose.truncate(len);
    }
    // One plus the largest escaping de Bruijn index. A symbol can still
    // be solved by the elaborator, so its whole path must remain visible.
    #[inline]
    pub fn fixed_under(&self, t: Id, depth: usize) -> bool {
        self.loose[t] <= depth
    }
    pub fn push(&mut self, n: Node) -> Id {
        let id = self.nodes.len();
        let loose = match n {
            Symbol(_) => usize::MAX,
            Var(i) => i.saturating_add(1),
            Lam(_, b) => self.loose[b].saturating_sub(1),
            Pi(_, a, b, _) => self.loose[a].max(self.loose[b].saturating_sub(1)),
            Not(x) | Proj(_, x) | Inj(_, x) => self.loose[x],
            App(f, x) | Pair(f, x) | With(f, x) | Cut(f, x) | Unpack(f, x) | Counter(f, x) => {
                self.loose[f].max(self.loose[x])
            }
            Cases(x, l, r) => self.loose[x].max(self.loose[l]).max(self.loose[r]),
            Kind | Type | Const | Num(_) | Integer(_) | Decide => 0,
        };
        self.loose.push(loose);
        self.nodes.push(n);
        id
    }
    pub fn symbol(&mut self, name: String) -> Id {
        let i = self.remember_name(name);
        self.push(Symbol(i))
    }
    #[inline]
    pub fn node(&self, id: Id) -> Node {
        self.nodes[id]
    }
    pub(crate) fn declaration_index(&self, id: Id) -> Option<usize> {
        self.decls.binary_search_by_key(&id, |d| d.id).ok()
    }
    fn find_decl(&self, id: Id) -> Option<&Declaration> {
        Some(&self.decls[self.declaration_index(id)?])
    }
    fn decl(&self, id: Id) -> &Declaration {
        self.find_decl(id).expect("missing LF declaration")
    }
    pub fn print_scope(&self) -> PrintScope {
        PrintScope {
            end: self.nodes.len(),
            uses: self.uses,
        }
    }

    pub fn spelling(&self, id: Id) -> Option<&str> {
        self.spelling_at(id, self.print_scope())
    }

    fn spelling_at(&self, id: Id, scope: PrintScope) -> Option<&str> {
        match self.nodes[id] {
            Symbol(i) => Some(self.binder_name(i)),
            Const => {
                let name = &self.find_decl(id)?.name;
                if name.starts_with('@') {
                    if let Some((_, short)) = name.split_once("::") {
                        if self.global_at(short, scope) == Some(id) {
                            return Some(short);
                        }
                    }
                }
                Some(name)
            }
            _ => None,
        }
    }
    pub(crate) fn remember_binder(&mut self, name: BinderName) -> usize {
        let i = self.names.len();
        self.names.push(name);
        i
    }
    pub fn remember_name(&mut self, name: String) -> usize {
        self.remember_binder(BinderName::Named(name))
    }
    pub fn binder(&self, index: usize) -> &BinderName {
        &self.names[index]
    }
    pub fn binder_name(&self, index: usize) -> &str {
        self.binder(index).hint()
    }
    pub fn bind(&mut self, name: BinderName, body: Id) -> Id {
        let i = self.remember_binder(name);
        self.push(Lam(i, body))
    }
    pub fn lambda(&mut self, name: String, body: Id) -> Id {
        self.bind(BinderName::Named(name), body)
    }
    // Compare a previously checked declaration identity without resolving
    // a private name or shortening a library alias in the current scope.
    pub(crate) fn declaration_is(&self, id: Id, name: &str) -> bool {
        self.find_decl(id).is_some_and(|d| d.name.as_ref() == name)
    }

    pub fn constant_type(&self, id: Id) -> Id {
        self.decl(id).ty
    }
    pub(crate) fn definition(&self, id: Id) -> Option<Id> {
        self.find_decl(id)?.body
    }
    pub fn comparison_head(&self, id: Id) -> bool {
        id == self.lt || id == self.ne || id == self.int_lt || id == self.int_ne
    }
    pub(crate) fn polynomial_head(&self, id: Id) -> bool {
        id == self.add || id == self.mul || self.integer_op(id)
    }
    fn global(&self, name: &str) -> Option<Id> {
        self.global_at(name, self.print_scope())
    }

    fn global_at(&self, name: &str, scope: PrintScope) -> Option<Id> {
        self.globals
            .get(name)
            .copied()
            .filter(|&id| id < scope.end)
            .or_else(|| {
                self.bundles
                    .iter()
                    .filter(|b| scope.uses.active(b.library))
                    .find_map(|b| b.aliases.get(name).copied())
            })
    }
    pub fn declared(&self, name: &str) -> bool {
        self.global(name).is_some() || self.blocks.iter().any(|b| b.name == name)
    }
    pub fn lookup(&self, name: &str) -> Result<Id, String> {
        self.global(name)
            .ok_or_else(|| format!("unknown LF name {}", name))
    }
    fn clause_result(
        &mut self,
        mut ty: Id,
        mut slot: impl FnMut(Qty, Id, Binder),
    ) -> Result<Id, String> {
        loop {
            ty = self.whnf(ty)?;
            let Pi(q, dom, cod, vis) = self.node(ty) else {
                return Ok(ty);
            };
            slot(q, dom, vis);
            ty = cod;
        }
    }

    pub(crate) fn clause(&mut self, ty: Id) -> Result<Clause, String> {
        let mut slots = Vec::new();
        let result = self.clause_result(ty, |q, dom, vis| slots.push((q, dom, vis)))?;
        Ok(Clause { slots, result })
    }

    // Static checks do not retain any syntax produced by conversion.
    // Discard it on either outcome without refunding its cost.
    fn inspect_clause(
        &mut self,
        ty: Id,
        check: impl FnOnce(&mut Self, &Clause) -> Result<(), String>,
    ) -> Result<(), String> {
        let mark = self.mark();
        let result = self.clause(ty).and_then(|mut clause| {
            for (_, dom, vis) in &mut clause.slots {
                if *vis == Binder::Arrow {
                    *dom = self.whnf(*dom)?;
                }
            }
            check(self, &clause)
        });
        self.discard_failed(mark);
        result
    }

    fn inspect_signature(
        &mut self,
        mut check: impl FnMut(&mut Self, &str, &Clause) -> Result<(), String>,
    ) -> Result<(), String> {
        for i in 0..self.decls.len() {
            let decl = &self.decls[i];
            let name = decl.name.clone();
            self.inspect_clause(decl.ty, |k, clause| check(k, &name, clause))?;
        }
        Ok(())
    }

    pub(crate) fn declare(&mut self, name: &str, ty: Id, value: Option<Id>) -> Result<Id, String> {
        self.declare_source(name, ty, value).map_err(String::from)
    }

    pub(crate) fn declare_source(
        &mut self,
        name: &str,
        ty: Id,
        value: Option<Id>,
    ) -> Result<Id, CheckError> {
        if self.declared(name) {
            return Err(CheckError::Source(format!("duplicate LF name {}", name)));
        }
        if value.is_none() {
            self.check_frozen(name, ty)?;
            self.check_class_postulate(ty)?;
        }
        if !self.modes.is_empty() || !self.worlds.is_empty() {
            self.inspect_clause(ty, |k, clause| {
                k.check_modes(name, clause)?;
                k.check_worlds(name, clause)
            })?;
        }
        let id = self.push(Const);
        let name: Arc<str> = Arc::from(name);
        self.globals.insert(name.clone(), id);
        self.decls.push(Declaration {
            id,
            name,
            ty,
            body: value,
        });
        Ok(id)
    }

    // With a replacement, remove one binder and substitute at depth. With
    // none, weaken all free indices by 'by'. Closed constants stay shared.
    fn rewrite(&mut self, t: Id, depth: usize, repl: Option<Id>, by: usize) -> Result<Id, String> {
        self.rewrite_in(t, depth, repl, by, &mut Vec::new())
    }

    fn rewrite_in(
        &mut self,
        mut t: Id,
        mut depth: usize,
        repl: Option<Id>,
        by: usize,
        parents: &mut Vec<(Node, usize, usize)>,
    ) -> Result<Id, String> {
        if repl.is_none() && by == 0 {
            return Ok(t);
        }
        // Store partially rewritten parents on the heap. A substitution
        // may itself require weakening an operand, but that second walk
        // has no replacement and cannot trigger another substitution.
        parents.clear();
        'visit: loop {
            if !self.fixed_under(t, depth) {
                self.tick()?;
                let mut node = self.node(t);
                if let Var(i) = node {
                    t = match repl {
                        Some(r) if i == depth => self.weaken(r, depth)?,
                        Some(_) => self.push(Var(i - 1)),
                        None => self.push(Var(i + by)),
                    };
                } else if let App(f, x) = node {
                    let fixed = self.fixed_under(f, depth);
                    t = if fixed { x } else { f };
                    parents.push((node, depth, usize::from(fixed)));
                    continue;
                } else if let Some((first, binders)) = node.child(0) {
                    t = *first;
                    parents.push((node, depth, 0));
                    depth += binders;
                    continue;
                }
            }
            while let Some((parent, at, i)) = parents.last_mut() {
                // Application operands are at the current binder depth.
                // A fixed operand is already in place and pays no visit.
                if let App(f, x) = *parent {
                    if *i == 0 && !self.fixed_under(x, *at) {
                        *parent = App(t, x);
                        *i = 1;
                        t = x;
                        depth = *at;
                        continue 'visit;
                    }
                    *parent = if *i == 0 { App(t, x) } else { App(f, t) };
                } else {
                    *parent.child(*i).unwrap().0 = t;
                    *i += 1;
                    if let Some((next, binders)) = parent.child(*i) {
                        t = *next;
                        depth = *at + binders;
                        continue 'visit;
                    }
                }
                t = self.push(*parent);
                parents.pop();
            }
            return Ok(t);
        }
    }
    pub fn weaken(&mut self, t: Id, by: usize) -> Result<Id, String> {
        self.rewrite(t, 0, None, by)
    }
    pub fn subst(&mut self, t: Id, a: Id) -> Result<Id, String> {
        self.subst_under(t, 0, a)
    }
    // Remove a binder beneath a prefix of newer binders.
    pub(crate) fn subst_under(&mut self, t: Id, depth: usize, a: Id) -> Result<Id, String> {
        self.rewrite(t, depth, Some(a), 0)
    }
    // Remove the innermost hypothesis if it does not occur, including
    // in erased positions. Older free indices still have to move down.
    pub fn strengthen(&mut self, t: Id) -> Result<Option<Id>, String> {
        if self.uses_index(t, 0, false)? {
            return Ok(None);
        }
        // The replacement is unreachable by the occurrence check above.
        self.subst(t, TYPE).map(Some)
    }

    // A body with exactly one loose variable level necessarily
    // mentions the innermost binder. Otherwise inspect it on demand.
    pub(crate) fn maybe_braced(&self, dom: Id, body: Id) -> bool {
        dom != TYPE
            && self.list_element(dom).is_none()
            && (self.fixed_under(body, 0) || !self.fixed_under(body, 1))
    }
    pub(crate) fn maybe_premise(&self, dom: Id, body: Id) -> bool {
        !matches!(dom, NAT | INT) && self.maybe_braced(dom, body)
    }

    // A named object can be supplied as a proof only if neither
    // a later domain nor the result refers to this binder. In a
    // matcher, earlier holes were created outside this binder.
    pub fn named_premise(&mut self, dom: Id, body: Id) -> Result<bool, String> {
        self.premise(dom, body, false)
    }

    // Keep explicit scalar inputs with arithmetic search. A free
    // implicit scalar instead takes ordinary visible LF inhabitants.
    pub fn braced_premise(&mut self, dom: Id, body: Id) -> Result<bool, String> {
        self.premise(dom, body, true)
    }

    fn premise(&mut self, dom: Id, body: Id, braced: bool) -> Result<bool, String> {
        if !self.maybe_braced(dom, body)
            || !braced && matches!(dom, NAT | INT)
            || self.uses_index(body, 0, true)?
        {
            return Ok(false);
        }
        let ty = self.whnf(dom)?;
        if !braced && matches!(ty, NAT | INT) || self.list_element(ty).is_some() {
            return Ok(false);
        }
        self.object_domain(ty)
    }

    pub(crate) fn free_object(&mut self, domain: Id, body: Id) -> Result<bool, String> {
        if domain == TYPE
            || (!self.fixed_under(body, 0) && self.fixed_under(body, 1))
            || self.uses_index(body, 0, true)?
        {
            return Ok(false);
        }
        let ty = self.whnf(domain)?;
        self.object_domain(ty)
    }

    fn object_domain(&mut self, mut ty: Id) -> Result<bool, String> {
        while let Pi(_, _, rest, _) = self.node(ty) {
            self.tick()?;
            ty = self.whnf(rest)?;
        }
        Ok(ty != TYPE)
    }

    fn uses_index(&mut self, t: Id, i: usize, outer_holes: bool) -> Result<bool, String> {
        let mut pending = vec![(t, i)];
        while let Some((id, depth)) = pending.pop() {
            if self.fixed_under(id, depth) {
                continue;
            }
            self.tick()?;
            let mut node = self.node(id);
            match node {
                Var(j) if depth == j => return Ok(true),
                Symbol(_) if !outer_holes => return Err("unresolved symbol under a binder".into()),
                _ => {
                    let start = pending.len();
                    let mut i = 0;
                    while let Some((next, binders)) = node.child(i) {
                        pending.push((*next, depth + binders));
                        i += 1;
                    }
                    pending[start..].reverse();
                }
            }
        }
        Ok(false)
    }

    // Commute a linear cut into the selected branch. Both the surrounding
    // value and the handler move under a fresh binder.
    fn cut_arm(&mut self, side: Id, other: Id, apply: bool, reverse: bool) -> Result<Id, String> {
        let x = self.push(Var(0));
        let v = self.weaken(side, 1)?;
        let (a, b) = if apply {
            let y = self.push(App(v, x));
            (y, self.weaken(other, 1)?)
        } else {
            (v, x)
        };
        let body = if reverse {
            self.push(Cut(b, a))
        } else {
            self.push(Cut(a, b))
        };
        Ok(self.lambda("branch".to_string(), body))
    }

    // Substitution may expose a case split at the head of a neutral
    // application. Put the elimination frames on the other endpoint
    // *only* when we can immediately distribute the cut into the arms.
    fn cut_cases(&mut self, mut term: Id, mut other: Id, rev: bool) -> Result<Option<Id>, String> {
        let mut path = Vec::new();
        loop {
            self.tick()?;
            match self.nodes[term] {
                App(f, x) => {
                    path.push(Frame::Argument(x));
                    term = f;
                }
                Proj(l, p) => {
                    path.push(Frame::Projection(l));
                    term = self.whnf(p)?;
                }
                Cases(s, l, r) => {
                    for frame in path {
                        other = self.push(match frame {
                            Frame::Argument(x) => Counter(x, other),
                            Frame::Projection(l) => Inj(l, other),
                        });
                    }
                    let left = self.cut_arm(l, other, true, rev)?;
                    let right = self.cut_arm(r, other, true, rev)?;
                    return Ok(Some(self.push(Cases(s, left, right))));
                }
                _ => return Ok(None),
            }
        }
    }

    fn cut_step(&mut self, a: Id, b: Id, rev: bool) -> Result<Option<Id>, String> {
        let cut = |x, y| if rev { Cut(y, x) } else { Cut(x, y) };
        let out = match self.nodes[a] {
            Proj(l, s) => {
                let n = self.push(Inj(l, b));
                self.push(cut(s, n))
            }
            Pair(x, y) => {
                if let Inj(l, v) = self.nodes[b] {
                    self.push(cut(if l { x } else { y }, v))
                } else {
                    let left = self.cut_arm(x, b, false, rev)?;
                    let right = self.cut_arm(y, b, false, rev)?;
                    self.push(Cases(b, left, right))
                }
            }
            App(..) | Cases(..) => return self.cut_cases(a, b, rev),
            Counter(x, n) => {
                let y = self.push(App(b, x));
                self.push(cut(n, y))
            }
            Inj(..) if !matches!(self.nodes[b], Pair(..)) => return self.projected_cut(a, b, rev),
            _ => return Ok(None),
        };
        Ok(Some(out))
    }
    // On a neutral offer, move a whole injection path across the cut.
    // Commit only if we consume a counter or expose a case split in
    // the same step. Otherwise Proj could undo the move.
    fn projected_cut(
        &mut self,
        mut challenge: Id,
        mut offer: Id,
        rev: bool,
    ) -> Result<Option<Id>, String> {
        while let Inj(left, n) = self.nodes[challenge] {
            offer = self.push(Proj(left, offer));
            challenge = self.whnf(n)?;
        }
        let Counter(x, n) = self.nodes[challenge] else {
            return self.cut_cases(challenge, offer, rev);
        };
        let value = self.push(App(offer, x));
        Ok(Some(self.push(if rev {
            Cut(value, n)
        } else {
            Cut(n, value)
        })))
    }

    /// Visit the weak-head form of each argument, rightmost first, and
    /// return the head. A visitor can read the trial pool without spending
    /// additional LF fuel. Only owned values can outlive the trial.
    pub fn visit_arguments(
        &mut self,
        mut t: Id,
        mut visit: impl FnMut(&Pool, Node) -> Result<(), String>,
    ) -> Result<Id, String> {
        while let App(f, x) = self.node(t) {
            let v = self.whnf(x)?;
            visit(self.pool(), self.node(v))?;
            t = f;
        }
        Ok(t)
    }
    pub fn whnf(&mut self, t: Id) -> Result<Id, String> {
        self.reduce_head(t, HeadStop::Normal)
    }
    // A computed type may return a named carrier. Preserve that spelling
    // only when no arguments remain to be applied to the name.
    pub(crate) fn type_head(&mut self, t: Id) -> Result<Id, String> {
        self.reduce_head(t, HeadStop::Name)
    }
    fn reduce_head(&mut self, mut t: Id, stop: HeadStop) -> Result<Id, String> {
        // An application suspends its argument while the function is
        // reduced. Keep the original node to preserve sharing for a
        // neutral head. A contraction starts the next charged descent.
        struct Call {
            term: Id,
            #[cfg(all(test, feature = "bench"))]
            pending: bool,
        }
        let mut calls = Vec::new();
        #[cfg(all(test, feature = "bench"))]
        let mut following = false;
        'reduce: loop {
            self.tick()?;
            #[cfg(all(test, feature = "bench"))]
            let pending = self.observed_case.is_none();
            let mut g = match self.nodes[t] {
                Const if matches!(stop, HeadStop::Name) && calls.is_empty() => t,
                Const
                    if matches!(stop, HeadStop::Projection)
                        && self.projections.iter().any(|(id, _)| *id == t) =>
                {
                    t
                }
                Const => match self.decl(t).body {
                    Some(v) => {
                        t = v;
                        #[cfg(all(test, feature = "bench"))]
                        if following {
                            self.record_motion(
                                "delta",
                                t,
                                calls.iter().rev().map(|c: &Call| c.term),
                            );
                        }
                        continue;
                    }
                    None => t,
                },
                App(f, _) => {
                    calls.push(Call {
                        term: t,
                        #[cfg(all(test, feature = "bench"))]
                        pending,
                    });
                    t = f;
                    continue;
                }
                Cut(x, y) => {
                    let a = self.whnf(x)?;
                    let b = self.whnf(y)?;
                    if let Some(z) = self.cut_step(a, b, false)? {
                        t = z;
                        continue;
                    } else if let Some(z) = self.cut_step(b, a, true)? {
                        t = z;
                        continue;
                    } else if a == x && b == y {
                        t
                    } else {
                        self.push(Cut(a, b))
                    }
                }
                Unpack(s, h) => {
                    let v = self.whnf(s)?;
                    if let Counter(x, n) = self.nodes[v] {
                        let f = self.push(App(h, x));
                        t = self.push(App(f, n));
                        continue;
                    } else if v == s {
                        t
                    } else {
                        self.push(Unpack(v, h))
                    }
                }
                Cases(s, l, r) => {
                    let v = self.whnf(s)?;
                    #[cfg(all(test, feature = "bench"))]
                    self.retain_frame(pending, data::method::Frame::Cases(l, r));
                    if let Inj(left, x) = self.nodes[v] {
                        t = self.push(App(if left { l } else { r }, x));
                        continue;
                    } else if v == s {
                        t
                    } else {
                        self.push(Cases(v, l, r))
                    }
                }
                Proj(l, a) => {
                    let p = self.whnf(a)?;
                    #[cfg(all(test, feature = "bench"))]
                    {
                        self.retain_frame(pending, data::method::Frame::Project(l));
                        following |= pending && self.observed_projection();
                    }
                    if let Pair(x, y) = self.nodes[p] {
                        t = if l { x } else { y };
                        #[cfg(all(test, feature = "bench"))]
                        if following {
                            self.record_motion(
                                "proj",
                                t,
                                calls.iter().rev().map(|c: &Call| c.term),
                            );
                        }
                        continue;
                    } else {
                        t
                    }
                }
                Not(a) => {
                    let b = self.whnf(a)?;
                    if let Not(c) = self.nodes[b] {
                        t = c;
                        continue;
                    } else {
                        t
                    }
                }
                _ => t,
            };
            while let Some(call) = calls.pop() {
                t = call.term;
                let App(f, a) = self.nodes[t] else {
                    unreachable!()
                };
                #[cfg(all(test, feature = "bench"))]
                self.retain_frame(call.pending, data::method::Frame::Apply(a));
                if let Lam(_, b) = self.nodes[g] {
                    t = self.subst(b, a)?;
                    #[cfg(all(test, feature = "bench"))]
                    if following {
                        self.record_motion("beta", t, calls.iter().rev().map(|c: &Call| c.term));
                    }
                    continue 'reduce;
                }
                if let Some(reduced) = self.data_step(g, a)? {
                    #[cfg(all(test, feature = "bench"))]
                    {
                        following = pending && self.observed_here(reduced);
                    }
                    t = reduced;
                    continue 'reduce;
                }
                if let Some(reduced) = self.quotient_step(g, a)? {
                    t = reduced;
                    continue 'reduce;
                }
                if g == self.of_nat {
                    let v = self.whnf(a)?;
                    if let Num(n) = self.node(v) {
                        g = self.push(Integer(n));
                        continue;
                    }
                }
                if let App(op, x) = self.nodes[g] {
                    if self.integer_op(op) {
                        let i = self.whnf(x)?;
                        let j = self.whnf(a)?;
                        if let (Integer(m), Integer(n)) = (self.node(i), self.node(j)) {
                            let value = self.calculate(op, m, n);
                            g = self.push(Integer(value));
                            continue;
                        }
                    }
                    if let Some(op) = self.natural_op(op) {
                        let i = self.whnf(x)?;
                        // In bounded replay a neutral left operand
                        // suspends the head without demanding the right.
                        if self.natural_width.is_none() || matches!(self.node(i), Num(_)) {
                            let j = self.whnf(a)?;
                            if let (Num(m), Num(n)) = (self.node(i), self.node(j)) {
                                if let Some(result) = self.calculate_natural(op, m, n)? {
                                    g = self.push(Num(result));
                                    continue;
                                }
                            }
                        }
                    }
                }
                // Only this branch returns an application. Whether we
                // retain t or rebuild it, its function is the reduced g.
                g = if g == f { t } else { self.push(App(g, a)) };
            }
            return Ok(g);
        }
    }
    pub(crate) fn natural_application(&self, t: Id) -> Option<(NaturalOp, Id, Id)> {
        let App(f, y) = self.node(t) else { return None };
        let App(op, x) = self.node(f) else {
            return None;
        };
        Some((self.natural_op(op)?, x, y))
    }

    pub(crate) fn natural_op(&self, id: Id) -> Option<NaturalOp> {
        if id == self.add {
            Some(NaturalOp::Add)
        } else if id == self.mul {
            Some(NaturalOp::Mul)
        } else {
            None
        }
    }

    // No contraction outside a reader's width. The unmodified
    // application can still compare structurally, without granting
    // conversion to an oversized computed numeral.
    pub(crate) fn calculate_natural(
        &mut self,
        op: NaturalOp,
        mut x: Word,
        y: Word,
    ) -> Result<Option<Word>, String> {
        if let Some(bits) = self.natural_width {
            self.tick()?;
            if !self.pool.fits_bits(x, bits) || !self.pool.fits_bits(y, bits) {
                return Ok(None);
            }
        }
        match op {
            NaturalOp::Add => self.pool.add(&mut x, y),
            NaturalOp::Mul => self.pool.mul(&mut x, y),
        }
        if self
            .natural_width
            .is_some_and(|bits| !self.pool.fits_bits(x, bits))
        {
            return Ok(None);
        }
        Ok(Some(x))
    }
    pub(crate) fn register_application(&mut self, id: Id, path: Vec<bool>) -> Result<(), String> {
        if self.projections.iter().any(|(head, _)| *head == id) {
            return Err("duplicate %apply declaration".into());
        }
        let mut kind = self.constant_type(id);
        let mut arity = 0;
        while let Pi(_, _, cod, _) = self.node(kind) {
            arity += 1;
            kind = cod;
        }
        if kind != TYPE || path.is_empty() {
            return Err("%apply expects a type family and a nonempty projection path".into());
        }
        // Check the whole path once with rigid arguments. No choice
        // depends on the argument value or on the desired result.
        let mut ty = id;
        for i in (0..arity).rev() {
            let x = self.push(Var(i));
            ty = self.push(App(ty, x));
        }
        for &left in &path {
            let shape = self.whnf(ty)?;
            let With(a, b) = self.node(shape) else {
                return Err("%apply projection expects an additive pair".into());
            };
            ty = if left { a } else { b };
        }
        let result = self.whnf(ty)?;
        if !matches!(self.node(result), Pi(..)) {
            return Err("%apply must project a function".into());
        }
        self.projections.push((id, path));
        self.has_implicits = true;
        Ok(())
    }
    // During elaboration, unfold aliases only as far as the first
    // registered family. Ordinary conversion always unfolds through it.
    pub fn application_path(&mut self, ty: Id) -> Result<Option<(Id, &[bool])>, String> {
        if self.projections.is_empty() {
            return Ok(None);
        }
        let mut h = self.reduce_head(ty, HeadStop::Projection)?;
        while let App(f, _) = self.node(h) {
            h = f;
        }
        Ok(self
            .projections
            .iter()
            .find(|(id, _)| *id == h)
            .map(|(id, p)| (*id, p.as_slice())))
    }
    // Generated eliminators consume the registered motive and indices,
    // then a subject and handlers. Their shorter prefixes cannot compute.
    // The quotient eliminator consumes its entire declared telescope.
    pub(crate) fn partial_eliminator(&self, head: Id, arity: usize) -> bool {
        if let Some(&prefix) = self.eliminators.get(&head) {
            return arity < prefix + 2;
        }
        if self.quotient.is_some_and(|(lift, _)| lift == head) {
            let mut ty = self.constant_type(head);
            for _ in 0..arity {
                let Pi(_, _, body, _) = self.node(ty) else {
                    return false;
                };
                ty = body;
            }
            return matches!(self.node(ty), Pi(..));
        }
        false
    }
    fn rigid_constant(&self, id: Id) -> Option<Rigid> {
        if !matches!(self.node(id), Const)
            || self.decl(id).body.is_some()
            || self.eliminators.contains_key(&id)
            || self.quotient.is_some_and(|(lift, _)| lift == id)
            || id == self.add
            || id == self.mul
            || self.integer_op(id)
        {
            return None;
        }
        Some(if id == self.of_nat {
            Rigid::Widening
        } else if self.constructors.contains_key(&id)
            || self.quotient.is_some_and(|(_, class)| class == id)
        {
            Rigid::Constructor
        } else {
            Rigid::Parameter
        })
    }

    pub(crate) fn inert_constant(&self, id: Id) -> bool {
        matches!(
            self.rigid_constant(id),
            Some(Rigid::Parameter | Rigid::Constructor)
        )
    }

    pub fn rigid_head(&self, mut t: Id) -> Option<Id> {
        while let App(f, _) = self.node(t) {
            t = f;
        }
        self.rigid_constant(t).map(|_| t)
    }
    pub fn equal(&mut self, a: Id, b: Id) -> Result<bool, String> {
        self.equal_at(a, b, self.context.len())
    }
    pub fn equal_at(&mut self, a: Id, b: Id, depth: usize) -> Result<bool, String> {
        self.equal_using(a, b, depth, None)
    }

    // Compare a closed spine with a unary chain in its final argument.
    // Keep scalar replay on its usual conversion path. In particular,
    // negative literals and explicit widenings must take the same route
    // here so the signed replay traces still embed.
    fn same_spine(&mut self, mut f: Id, mut g: Id, x: Id, y: Id) -> Result<bool, String> {
        let child = |k: &Kernel, a, b| match (k.node(a), k.node(b)) {
            (App(h, u), App(i, v)) if h == i && k.inert_constant(h) => Some((u, v)),
            _ => None,
        };
        let atom = |k: &Kernel, a, b| {
            a == b || matches!((k.node(a), k.node(b)), (Num(m), Num(n)) if m.same(n))
        };
        let Some(mut args) = child(self, x, y) else {
            return Ok(false);
        };
        // Never recursively compare both arms of a shared DAG.
        while let (App(h, u), App(i, v)) = (self.node(f), self.node(g)) {
            if !atom(self, u, v) {
                return Ok(false);
            }
            self.tick()?;
            (f, g) = (h, i);
        }
        if f != g || !self.inert_constant(f) {
            return Ok(false);
        }
        self.tick()?;
        loop {
            self.tick()?;
            if atom(self, args.0, args.1) {
                return Ok(true);
            }
            let Some(pair) = child(self, args.0, args.1) else {
                return Ok(false);
            };
            args = pair;
        }
    }

    fn equal_using(
        &mut self,
        a: Id,
        b: Id,
        depth: usize,
        scratch: Option<&mut nbe::Scratch>,
    ) -> Result<bool, String> {
        if a == b {
            return Ok(true);
        }
        match (self.node(a), self.node(b)) {
            (App(f, x), App(g, y))
                if f == g && x == y && self.fixed_under(x, 0) && self.inert_constant(f) =>
            {
                self.tick()?;
                return Ok(true);
            }
            (App(f, x), App(g, y))
                if self.fixed_under(a, 0)
                    && self.fixed_under(b, 0)
                    && self.same_spine(f, g, x, y)? =>
            {
                return Ok(true);
            }
            (Var(i), Var(j)) => return Ok(i == j),
            (Num(i), Num(j)) | (Integer(i), Integer(j)) => return Ok(i.same(j)),
            (Const, Const) if self.decl(a).body.is_none() && self.decl(b).body.is_none() => {
                return Ok(false)
            }
            _ => (),
        }
        match scratch {
            Some(space) => space.convert(self, a, b, depth),
            None => nbe::convert(self, a, b, depth),
        }
    }
    pub fn normal(&mut self, t: Id, ty: Id, live: bool) -> Result<Readback, String> {
        let mut types = HashMap::new();
        self.judgment(t, ty, live, &mut Annotations::Record(&mut types))?;
        let mut out = nbe::readback(self, t, types)?;
        self.judgment(out.term, ty, live, &mut Annotations::Recheck(&mut out))?;
        if !self.syntax_equal(t, out.term)? {
            return Err("normal form disagrees with substitution".to_string());
        }
        if !out.ascriptions.is_empty() && !self.equal(t, out.term)? {
            return Err("annotated readback disagrees with evaluation".into());
        }
        Ok(out)
    }
    // Independent substitution baseline and cut commuting conversions.
    fn syntax_equal(&mut self, a: Id, b: Id) -> Result<bool, String> {
        let mut args = Vec::new();
        let mut next = Some((a, b));
        while let Some((a, b)) = next {
            if a != b {
                let mut l = self.whnf(a)?;
                let mut r = self.whnf(b)?;
                // Both sides have independently reached weak-head form.
                // Each retained function prefix is already reduced, even
                // at a stuck eliminator. Charge one comparison per distinct
                // prefix pair. The arguments still need fresh reductions.
                while l != r {
                    let (App(f, x), App(g, y)) = (self.node(l), self.node(r)) else {
                        if !self.syntax_heads(l, r)? {
                            return Ok(false);
                        }
                        break;
                    };
                    args.push((x, y));
                    if f == g {
                        break;
                    }
                    self.tick()?;
                    l = f;
                    r = g;
                }
            }
            next = args.pop();
        }
        Ok(true)
    }

    fn syntax_heads(&mut self, l: Id, r: Id) -> Result<bool, String> {
        Ok(match (self.nodes[l], self.nodes[r]) {
            (Decide, Decide) => true,
            (Num(x), Num(y)) | (Integer(x), Integer(y)) => x.same(y),
            (Var(x), Var(y)) => x == y,
            (Not(x), Not(y)) | (Lam(_, x), Lam(_, y)) => self.syntax_equal(x, y)?,
            // Extensional comparison when only one side exposes a lambda.
            // A neutral head stays neutral after application to this fresh
            // variable, so expansion follows the finite lambda spine.
            (Lam(_, body), _) => self.eta_equal(body, r)?,
            (_, Lam(_, body)) => self.eta_equal(body, l)?,
            (Cases(s, l, r), Cases(u, f, g)) => {
                self.syntax_equal(s, u)? && self.syntax_equal(l, f)? && self.syntax_equal(r, g)?
            }
            (Inj(p, x), Inj(q, y)) | (Proj(p, x), Proj(q, y)) => {
                p == q && self.syntax_equal(x, y)?
            }
            (Pi(p, x, y, _), Pi(q, u, v, _)) => {
                p == q && self.syntax_equal(x, u)? && self.syntax_equal(y, v)?
            }
            (With(x, y), With(u, v))
            | (Pair(x, y), Pair(u, v))
            | (Unpack(x, y), Unpack(u, v))
            | (Counter(x, y), Counter(u, v))
            | (Cut(x, y), Cut(u, v)) => self.syntax_equal(x, u)? && self.syntax_equal(y, v)?,
            _ => false,
        })
    }
    fn eta_equal(&mut self, body: Id, neutral: Id) -> Result<bool, String> {
        let f = self.weaken(neutral, 1)?;
        let x = self.push(Var(0));
        let applied = self.push(App(f, x));
        self.syntax_equal(body, applied)
    }
    // Only closed numeric comparisons are decidable here. A stuck
    // computation, missing derivation or failed search proves neither side.
    pub fn decide(&mut self, ty: Id) -> Result<bool, String> {
        Decision::evaluate(ty, &mut |t| self.decision(t))
    }
    fn decision(&mut self, t: Id) -> Result<Decision, String> {
        match self.nodes[t] {
            Not(a) => return Ok(Decision::Not(self.whnf(a)?)),
            With(a, b) => return Ok(Decision::Both(self.whnf(a)?, self.whnf(b)?)),
            _ => (),
        }
        if let App(f, y) = self.nodes[t] {
            if let App(op, x) = self.nodes[f] {
                let signed = op == self.int_lt || op == self.int_ne;
                if self.comparison_head(op) {
                    let a = self.whnf(x)?;
                    let b = self.whnf(y)?;
                    let values = match (self.node(a), self.node(b)) {
                        (Integer(m), Integer(n)) if signed => Some((m, n)),
                        (Num(m), Num(n)) if !signed => Some((m, n)),
                        _ => None,
                    };
                    if let Some((m, n)) = values {
                        let lt = op == self.lt || op == self.int_lt;
                        return Ok(Decision::compare(lt, &self.pool, m, n));
                    }
                }
            }
        }
        Err("decide requires a closed lt or ne comparison or a conjunction of them".to_string())
    }

    // The sum A + B is defined as Not (Not A & Not B). Injecting
    // left disproof evidence chooses the left projection of the opponent.
    pub fn sum_parts(&mut self, ty: Id) -> Result<(Id, Id), String> {
        let t = self.whnf(ty)?;
        if let Not(p) = self.nodes[t] {
            let w = self.whnf(p)?;
            if let With(a, b) = self.nodes[w] {
                let l = self.push(Not(a));
                let r = self.push(Not(b));
                return Ok((l, r));
            }
        }
        Err("expected an additive sum or refutation of a pair".to_string())
    }
    pub fn arrow(&mut self, dom: Id, result: Id) -> Result<Id, String> {
        let cod = self.weaken(result, 1)?;
        Ok(self.push(Pi(Qty::One, dom, cod, Binder::Arrow)))
    }
    fn negative_product(&mut self, ty: Id) -> Result<(Qty, Id, Id), String> {
        if let Not(a) = self.nodes[ty] {
            let product = self.whnf(a)?;
            if let Pi(q, dom, cod, _) = self.nodes[product] {
                return Ok((q, dom, cod));
            }
        }
        Err("counter requires a negated dependent product".to_string())
    }

    // A %find obligation ranges over naturals, even when a witness
    // comes from another producer.
    pub fn find_body(&mut self, ty: Id) -> Result<Id, String> {
        let goal = self.whnf(ty)?;
        let (_, domain, body) = self.negative_product(goal)?;
        if !self.equal(domain, NAT)? {
            return Err("find expects a natural domain".to_string());
        }
        Ok(body)
    }

    // s : Not ((q x : A) -> B x)
    // h : (q x : A) -> Not (B x) -o C
    // C lives in the surrounding scope and cannot mention x or its evidence.
    pub fn unpack_handler(&mut self, ty: Id, result: Id) -> Result<Id, String> {
        let neg = self.whnf(ty)?;
        let (q, dom, body) = self.negative_product(neg)?;
        let refutation = self.push(Not(body));
        let under = self.weaken(result, 1)?;
        let tail = self.arrow(refutation, under)?;
        let name = self.remember_name("witness".to_string());
        Ok(self.push(Pi(q, dom, tail, Binder::Named(name))))
    }

    // Callers must return only owned results, never temporary term IDs or
    // pooled words. Interrupts are shared and survive the rewind.
    pub(crate) fn isolated<T>(&mut self, left: &mut usize, run: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.mark();
        // An independent meter (e.g. replay) has its own entire balance.
        let reserve = std::mem::take(&mut self.reserve);
        self.fuel = *left;
        let answer = run(self);
        *left = self.fuel;
        self.reserve = reserve;
        self.rewind(mark);
        answer
    }

    /// Run a continuation at a checked declaration boundary. All outcomes
    /// debit the caller's budget. Only a paid success commits its signature
    /// and transfers the remaining allowance to subsequent checking.
    pub(crate) fn trying<T>(
        &mut self,
        left: &mut usize,
        run: impl FnOnce(&mut Self) -> Result<Option<T>, String>,
    ) -> Result<Option<T>, String> {
        let mark = self.mark();
        let reserve = self.reserve;
        self.fuel = *left;
        let answer = run(self);
        *left = self.fuel;
        let stopped = *left <= self.reserve;
        self.reserve = reserve;
        if stopped || !matches!(answer, Ok(Some(_))) {
            self.rewind(mark);
        }
        if stopped {
            Ok(None)
        } else {
            answer
        }
    }

    // A prefix probe allocates temporary terms and names. Preserve the
    // checked signature and restore it even on timeout or a failed path.
    pub fn trial(
        &mut self,
        left: &mut usize,
        run: impl FnOnce(&mut Self) -> Result<String, String>,
    ) -> Result<String, String> {
        let reserve = self.reserve;
        let answer = self.isolated(left, |k| {
            k.reserve_steps(reserve);
            run(k)
        });
        if *left == 0 {
            return Ok("budget_exhausted\n".to_string());
        }
        answer
    }

    // Trial elaboration never registers constants. Restore the local context
    // on failure and charge every attempt against the same document budget.
    pub fn probe(
        &mut self,
        raw: Id,
        expected: Option<Id>,
        domains: &[Id],
        grades: &[Qty],
    ) -> Result<Option<(Id, Residual)>, String> {
        self.probe_at(raw, expected, domains, grades, true)
    }
    // An erased premise also erases its *new* binders. Relaxing the
    // outer grades alone would still require a fresh linear input.
    pub fn probe_at(
        &mut self,
        raw: Id,
        expected: Option<Id>,
        domains: &[Id],
        grades: &[Qty],
        live: bool,
    ) -> Result<Option<(Id, Residual)>, String> {
        self.probe_in(
            raw,
            expected,
            crate::elab::Hypotheses {
                domains,
                ..Default::default()
            },
            grades,
            live,
            None,
        )
    }
    pub fn probe_in(
        &mut self,
        raw: Id,
        expected: Option<Id>,
        locals: crate::elab::Hypotheses<'_>,
        grades: &[Qty],
        live: bool,
        scope: Option<&crate::scope::Scope>,
    ) -> Result<Option<(Id, Residual)>, String> {
        self.probe_once(raw, expected, locals, (grades, live), scope, None)
    }

    pub fn probe_once(
        &mut self,
        raw: Id,
        expected: Option<Id>,
        locals: crate::elab::Hypotheses<'_>,
        (grades, live): (&[Qty], bool),
        scope: Option<&crate::scope::Scope>,
        observation: Option<Observation<'_>>,
    ) -> Result<Option<(Id, Residual)>, String> {
        let (seen, scalar) = match observation {
            None => (None, None),
            Some(Observation::Distinct(seen)) => (Some(seen), None),
            Some(Observation::Scalar(open)) => (None, Some(open)),
        };
        let start = self.nodes.len();
        let names = self.names.len();
        let result = self.try_open(raw, expected, locals, (grades, live), scope, scalar);
        self.context.clear();
        let fresh = match (&result, seen, scope) {
            (Ok((_, _, term)), Some(set), Some(names))
                if set.table.is_some() || !self.projections.is_empty() =>
            {
                let table = set.table.get_or_insert_with(|| evidence::Graph::new(names));
                table.spine(self, *term).map(|i| set.roots.insert(i))
            }
            _ => Ok(true),
        };
        if result.is_err() || expected.is_some() {
            self.truncate(start);
            self.names.truncate(names);
        }
        self.check_budget()?;
        Ok(if fresh? {
            result.ok().map(|(ty, rest, _)| (ty, rest))
        } else {
            None
        })
    }
    fn try_open(
        &mut self,
        raw: Id,
        expected: Option<Id>,
        locals: crate::elab::Hypotheses<'_>,
        (grades, live): (&[Qty], bool),
        scope: Option<&crate::scope::Scope>,
        scalar: Option<&mut bool>,
    ) -> Result<(Id, Residual, Id), String> {
        let term = crate::elab::candidate(self, raw, expected, locals, scope)?;
        let mut env = Residual::new(live);
        for (i, (&ty, &grade)) in locals.domains.iter().zip(grades).enumerate() {
            self.context.push(Local {
                ty,
                given: false,
                grade,
                name: None,
            });
            if live && grade == Qty::One {
                env.linear.insert(i);
            }
        }
        self.mark_givens(0, locals.givens)?;
        if let Some(a) = expected {
            let rest = if let Some(open) = scalar {
                // A widening inserted around the result is not the head
                // that supplied the selected short application.
                let root = match (self.node(term), self.node(raw)) {
                    (App(f, x), App(g, _)) if f == self.of_nat && f != g => x,
                    _ => term,
                };
                let mut field = ScalarOperand { root, open: false };
                let rest = self.check(term, a, env, &mut Annotations::Scalar(&mut field))?;
                *open = field.open;
                rest
            } else {
                self.check(term, a, env, &mut Annotations::None)?
            };
            Ok((a, rest, term))
        } else {
            let (ty, rest) = self.infer(term, env, &mut Annotations::None)?;
            Ok((ty, rest, term))
        }
    }

    fn label(&self, level: usize) -> &str {
        match self.context[level].name {
            Some(i) => self.binder_name(i),
            None => "local",
        }
    }
    fn agree(&self, left: Residual, right: Residual) -> Result<Residual, String> {
        if left.linear != right.linear {
            let i = (0..self.context.len())
                .find(|&i| left.available(i) != right.available(i))
                .unwrap();
            return Err(format!(
                "binder {} requires 1, inferred many: additive branches leave different resources",
                self.label(i)
            ));
        }
        Ok(left)
    }

    // Only a linear argument inherits its caller's linear resources.
    // An unrestricted argument can still introduce its own local linear
    // binders. An erased argument cannot consume any computational input.
    fn begin_argument(
        &mut self,
        t: Id,
        ty: Id,
        q: Qty,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<Argument, String> {
        if let Annotations::Shared(cache) = ann {
            // A closed lambda at a closed product cannot read outer
            // variables. Moving its check under binders only shifts local
            // levels together. Class coherence, however, searches ambient
            // givens and charges for that search. Entering the lambda keeps
            // shared application judgments disabled throughout its body.
            if matches!(self.nodes[t], Lam(..))
                && matches!(self.nodes[ty], Pi(..))
                && (self.context.is_empty() || !self.has_classes())
                && env.empty()
                && q != Qty::One
                && t < cache.end
                && ty < cache.end
                && self.fixed_under(t, 0)
                && self.fixed_under(ty, 0)
            {
                let live = env.live && q == Qty::Many;
                let key = (t, ty, live);
                if let Some(&cost) = cache.lambdas.get(&key) {
                    // In the erased phase no surrounding resource can be
                    // read. Charge the incoming edge of this already checked
                    // closure, including when supplied as an implicit index.
                    if !live {
                        self.tick()?;
                        return Ok(Argument::Cached(env));
                    }
                    // For live lambdas retain the original charge. With
                    // insufficient fuel repeat the check to its exact error.
                    self.check_budget()?;
                    if self.available_steps() >= cost {
                        self.fuel -= cost;
                        return Ok(Argument::Cached(env));
                    }
                }
                return Ok(Argument::Check(
                    Residual::new(live),
                    Return {
                        saved: Some(env),
                        memo: Memo::Lambda {
                            key,
                            before: self.fuel,
                            erased_count: cache.erased_count,
                            arena: (self.nodes.len(), self.pool.mark()),
                        },
                    },
                ));
            }
            if let Some(key) = cache.key(self, t, ty, q, &env) {
                if cache.verified.contains(&key) {
                    // Every incoming edge is charged, including a reuse.
                    // Reading the graph already checked its longest path.
                    self.tick()?;
                    return Ok(Argument::Cached(env));
                }
                let live = env.live && q != Qty::Zero;
                return Ok(Argument::Check(
                    Residual::new(live),
                    Return {
                        saved: (q != Qty::One).then_some(env),
                        memo: Memo::Application(key, self.pool.mark()),
                    },
                ));
            }
        }
        let live = env.live && q == Qty::Many;
        let (input, saved) = if q == Qty::One {
            (env, None)
        } else {
            (Residual::new(live), Some(env))
        };
        Ok(Argument::Check(
            input,
            Return {
                saved,
                memo: Memo::None,
            },
        ))
    }

    // Publish a cache entry only after the entire judgment, including
    // conversion, class coherence and every binder discharge, succeeds.
    fn finish_argument(&self, ret: Return, rest: Residual, ann: &mut Annotations) -> Residual {
        if let Annotations::Shared(cache) = ann {
            match ret.memo {
                Memo::Lambda {
                    key,
                    before,
                    erased_count,
                    arena,
                } if rest.empty() && arena == (self.nodes.len(), self.pool.mark()) => {
                    // Publishing a nested erased closure changes the cost
                    // of a later traversal. Only cache a live charge once
                    // that cost is stable, even on the insufficient-fuel path.
                    if !key.2 {
                        cache.erased_count += 1;
                        cache.lambdas.insert(key, 1);
                    } else if erased_count == cache.erased_count {
                        cache.lambdas.insert(key, before - self.fuel);
                    }
                }
                Memo::Application(key, pool) if rest.empty() && pool == self.pool.mark() => {
                    cache.verified.insert(key);
                }
                _ => (),
            }
        }
        ret.saved.unwrap_or(rest)
    }

    fn argument(
        &mut self,
        t: Id,
        ty: Id,
        q: Qty,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<Residual, CheckError> {
        // The two caches apply only to lambdas and applications.
        // A direct leaf needs neither a memo nor a suspended residual.
        if !matches!(ann, Annotations::Shared(_)) || !matches!(self.node(t), App(..) | Lam(..)) {
            if q == Qty::One {
                return self.check_target::<true>(t, ty, env, ann);
            }
            self.check_target::<true>(t, ty, Residual::new(env.live && q == Qty::Many), ann)?;
            return Ok(env);
        }
        match self.begin_argument(t, ty, q, env, ann)? {
            Argument::Cached(rest) => Ok(rest),
            Argument::Check(input, ret) => {
                let rest = self.check_target::<true>(t, ty, input, ann)?;
                Ok(self.finish_argument(ret, rest, ann))
            }
        }
    }

    /// Check one elaborated derivation, sharing closed erased lambdas.
    /// Reuse is local to this judgment and cannot introduce ascriptions.
    pub fn check_derivation(&mut self, t: Id, goal: Id) -> Result<(), String> {
        self.check_proof(t, goal, true)
    }

    pub(crate) fn check_graph_proof(&mut self, t: Id, goal: Id) -> Result<(), String> {
        self.check_proof(t, goal, false)
    }

    fn check_proof(&mut self, t: Id, goal: Id, tree_cost: bool) -> Result<(), String> {
        #[cfg(all(test, feature = "bench"))]
        if self.answer_trace.is_some()
            || self.observed_case.is_some()
            || self.observed_motion.is_some()
        {
            return self.check_closed(t, goal, true);
        }
        let mut cache = CheckedArguments {
            end: self.nodes.len(),
            tree_cost,
            ..Default::default()
        };
        self.judgment(t, goal, true, &mut Annotations::Shared(&mut cache))
    }

    pub fn check_closed(&mut self, t: Id, a: Id, live: bool) -> Result<(), String> {
        self.judgment(t, a, live, &mut Annotations::None)
    }
    fn judgment(&mut self, t: Id, a: Id, live: bool, ann: &mut Annotations) -> Result<(), String> {
        self.checked_judgment(t, a, live, ann).map_err(String::from)
    }
    pub(crate) fn check_written(&mut self, t: Id, a: Id, live: bool) -> Result<(), CheckError> {
        self.checked_judgment(t, a, live, &mut Annotations::None)
    }
    fn checked_judgment(
        &mut self,
        t: Id,
        a: Id,
        live: bool,
        ann: &mut Annotations,
    ) -> Result<(), CheckError> {
        let rest = self.check_target::<false>(t, a, Residual::new(live), ann)?;
        if !rest.empty() {
            return Err("remaining linear assumptions".into());
        }
        Ok(())
    }
    // Substituting a checked lambda for a family parameter can put a
    // beta redex in an inferred type, e.g. P ((x => x) y). A lambda
    // cannot synthesize its domain. Read back this *derived* type if
    // needed. Source terms and annotations always go through the normal
    // bidirectional rules before any such reduction.
    fn inferred_sort(&mut self, ty: Id, ann: &mut Annotations) -> Result<Id, String> {
        match self.classify_with(ty, ann) {
            Ok(sort) => Ok(sort),
            Err(original) => {
                let normal = nbe::normal(self, ty, self.context.len())?;
                self.classify(normal).map_err(|_| String::from(original))
            }
        }
    }
    fn object_type(&mut self, ty: Id, ann: &mut Annotations) -> Result<(), String> {
        if self.inferred_sort(ty, ann)? == TYPE {
            Ok(())
        } else {
            Err("type mismatch: expected an object type".to_string())
        }
    }
    // Validate a transparent alias even if it has no uses. Its captures
    // consume resources at each actual occurrence, in the final judgment.
    // Linear binders introduced inside the alias still have to check here.
    pub(crate) fn check_local(
        &mut self,
        domains: &[Id],
        value: Id,
        ty: Option<Id>,
    ) -> Result<Id, String> {
        self.check_local_with_givens(domains, value, LocalCheck::Definition(ty), &[])
    }

    fn mark_givens(&mut self, base: usize, levels: &[usize]) -> Result<(), String> {
        for &level in levels {
            let Some(local) = self.context[base..].get_mut(level) else {
                self.context.truncate(base);
                return Err("invalid local class binder".into());
            };
            local.given = true;
        }
        Ok(())
    }

    pub(crate) fn check_local_with_givens(
        &mut self,
        domains: &[Id],
        value: Id,
        kind: LocalCheck,
        given_levels: &[usize],
    ) -> Result<Id, String> {
        let base = self.context.len();
        self.context.extend(domains.iter().map(|&ty| Local {
            ty,
            given: false,
            grade: Qty::Many,
            name: None,
        }));
        self.mark_givens(base, given_levels)?;
        let result = match kind {
            // A substituted family domain can contain a beta redex even
            // though its original signature was well formed.
            LocalCheck::Argument(q, vis, dom) => self.family_operand(value, q, vis, dom),
            LocalCheck::Definition(Some(ty)) => self
                .classify(ty)
                .and_then(|sort| self.check_closed(value, ty, sort == TYPE))
                .map(|_| ty),
            LocalCheck::Definition(None) => self.infer_definition(value).map(|(ty, _)| ty),
        };
        self.context.truncate(base);
        result
    }

    // Beta opening removes an application from the final term.
    // Its operand still needs the ordinary argument check, including
    // coherence for a class domain even if the body ignored it.
    fn family_operand(&mut self, value: Id, q: Qty, vis: Binder, dom: Id) -> Result<Id, String> {
        let ann = &mut Annotations::None;
        if let Some((_, carrier)) = self.class_application(dom) {
            self.check_constraint(q, vis, carrier, ann)?;
        } else {
            self.inferred_sort(dom, ann)?;
        }
        let rest = self.check_target::<true>(value, dom, Residual::new(false), ann)?;
        if !rest.empty() {
            return Err("remaining linear assumptions".into());
        }
        Ok(dom)
    }

    pub fn infer_definition(&mut self, t: Id) -> Result<(Id, Id), String> {
        self.infer_written(t).map_err(String::from)
    }
    pub(crate) fn infer_written(&mut self, t: Id) -> Result<(Id, Id), CheckError> {
        // Infer in the erased phase to discover the sort, then enforce all
        // local usage obligations when defining a computational object.
        let (ty, _) = self.infer(t, Residual::new(false), &mut Annotations::None)?;
        if ty == KIND {
            return Err("a kind cannot be a definition body".into());
        }
        let sort = self.inferred_sort(ty, &mut Annotations::None)?;
        if sort == TYPE {
            self.check_written(t, ty, true)?;
        }
        Ok((ty, sort))
    }
    pub fn classify(&mut self, t: Id) -> Result<Id, String> {
        self.classify_written(t).map_err(String::from)
    }
    pub(crate) fn classify_written(&mut self, t: Id) -> Result<Id, CheckError> {
        self.classify_with(t, &mut Annotations::None)
    }
    fn classify_with(&mut self, t: Id, ann: &mut Annotations) -> Result<Id, CheckError> {
        let (a, _) = self.infer(t, Residual::new(false), ann)?;
        let sort = self.whnf(a)?;
        if sort == TYPE || sort == KIND {
            Ok(sort)
        } else {
            Err("expected LF type or kind".into())
        }
    }
    fn check_constraint(
        &mut self,
        q: Qty,
        binder: Binder,
        carrier: Id,
        ann: &mut Annotations,
    ) -> Result<(), CheckError> {
        if q != Qty::Many || binder != Binder::Implicit {
            return Err("write a class constraint in brackets, for example [action A]".into());
        }
        self.checked_judgment(carrier, TYPE, false, ann)
    }

    // A product has the sort of its codomain. Open the whole telescope
    // before inferring that sort, then replay the pending classifications
    // in the same order as nested calls to infer and classify_with.
    fn telescope_sort(&mut self, mut t: Id, ann: &mut Annotations) -> Result<Id, CheckError> {
        let mut pending = Vec::new();
        let mut sort = loop {
            let Pi(q, dom, cod, binder) = self.node(t) else {
                unreachable!()
            };
            if dom == TYPE {
                if q != Qty::Zero {
                    return Err("type parameters must have quantity 0".into());
                }
            } else if let Some((_, carrier)) = self.class_application(dom) {
                self.check_constraint(q, binder, carrier, ann)?;
            } else if q == Qty::Zero {
                self.classify_with(dom, ann)?;
            } else {
                self.checked_judgment(dom, TYPE, false, ann)?;
            }
            self.context.push(Local {
                ty: dom,
                given: q == Qty::Many && binder == Binder::Implicit,
                grade: Qty::Zero,
                name: None,
            });
            if !matches!(self.node(cod), Pi(..)) || ann.lookup(cod).is_some() {
                break self.classify_with(cod, ann)?;
            }
            pending.push(cod);
            self.tick()?;
            t = cod;
        };
        for product in pending.into_iter().rev() {
            self.context.pop();
            ann.record(product, sort);
            sort = self.whnf(sort)?;
        }
        Ok(sort)
    }
    fn check(
        &mut self,
        t: Id,
        a: Id,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<Residual, String> {
        self.check_target::<false>(t, a, env, ann)
            .map_err(String::from)
    }

    // Both direct and suspended judgments pay at the same entry points.
    // Descent through an application prefix has its own charge.
    fn expected_head(&mut self, a: Id) -> Result<Id, String> {
        self.tick()?;
        self.whnf(a)
    }

    fn charge_synthesis(&mut self) -> Result<(), String> {
        self.tick()
    }

    fn check_target<const ARGUMENT: bool>(
        &mut self,
        t: Id,
        a: Id,
        mut env: Residual,
        ann: &mut Annotations,
    ) -> Result<Residual, CheckError> {
        if !matches!(self.node(t), Lam(..)) {
            let base = self.context.len();
            let expected = self.expected_head(a)?;
            let body = self.check_body(t, a, expected, env, ann);
            self.context.truncate(base);
            let rest = body?;
            if ARGUMENT && self.has_classes() {
                self.coherent(t, expected)?;
            }
            return Ok(rest);
        }
        let target = self.begin_target(t, a, &mut env)?;
        let body = self.check_body(target.term, target.ty, target.expected, env, ann);
        self.finish_target::<ARGUMENT>(target, body, ann)
    }

    fn begin_target(&mut self, mut t: Id, mut a: Id, env: &mut Residual) -> Result<Target, String> {
        let base = self.context.len();
        let mut binders = Vec::new();
        loop {
            let expected = match self.expected_head(a) {
                Ok(ty) => ty,
                Err(e) => {
                    self.context.truncate(base);
                    return Err(e);
                }
            };
            let (Lam(name, b), Pi(q, dom, cod, binder)) = (self.node(t), self.node(expected))
            else {
                return Ok(Target {
                    term: t,
                    ty: a,
                    expected,
                    base,
                    binders,
                });
            };
            if env.live && q == Qty::One {
                env.linear.insert(self.context.len());
            }
            self.context.push(Local {
                ty: dom,
                given: q == Qty::Many && binder == Binder::Implicit,
                grade: q,
                name: Some(name),
            });
            binders.push((t, a, name));
            t = b;
            a = cod;
        }
    }

    fn finish_target<const ARGUMENT: bool>(
        &mut self,
        target: Target,
        mut body: Result<Residual, CheckError>,
        ann: &mut Annotations,
    ) -> Result<Residual, CheckError> {
        let Target {
            term,
            expected,
            base,
            binders,
            ..
        } = target;
        // A lambda introduction means the argument was a function.
        if ARGUMENT && self.has_classes() && binders.is_empty() && body.is_ok() {
            body = self
                .coherent(term, expected)
                .map_err(CheckError::from)
                .and(body);
        }
        self.context.truncate(base);
        let rest = body?;
        // Discharge the innermost binder first, retaining the original
        // expected type of each lambda for checked readback.
        for (index, (term, ty, name)) in binders.into_iter().enumerate().rev() {
            if rest.available(base + index) {
                return Err(format!(
                    "binder {} requires 1, inferred 0: unused at scope exit",
                    self.binder_name(name)
                )
                .into());
            }
            ann.record(term, ty);
        }
        Ok(rest)
    }
    fn check_body(
        &mut self,
        t: Id,
        a: Id,
        expected: Id,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<Residual, CheckError> {
        let rest = match self.nodes[t] {
            node if node.check_only(self.node(expected)) => {
                self.check_composite(t, expected, env, ann)
            }
            Decide => {
                if self.decide(expected)? {
                    Ok(env)
                } else {
                    Err(CheckError::Mismatch(
                        "arithmetic evidence has the wrong polarity".into(),
                    ))
                }
            }
            _ => {
                // Checking an ascribed term may not use that same
                // ascription as the reason it has the requested type.
                let (actual, rest) = self.synthesize(t, env, ann)?;
                self.compare_target(actual, expected, ann)?;
                Ok(rest)
            }
        }?;
        // A checked argument can become the subject of an elimination
        // after substitution, including in generated case handlers.
        ann.record(t, a);
        Ok(rest)
    }
    fn compare_target(
        &mut self,
        actual: Id,
        expected: Id,
        ann: &mut Annotations,
    ) -> Result<(), CheckError> {
        let scratch = match ann {
            Annotations::Shared(c) => Some(&mut c.conversion),
            _ => None,
        };
        if !self.equal_using(actual, expected, self.context.len(), scratch)? {
            return Err(CheckError::Mismatch(format!(
                "type mismatch: expected {}, inferred {}",
                self.render(expected, 10),
                self.render(actual, 10)
            )));
        }
        Ok(())
    }
    fn infer(
        &mut self,
        t: Id,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<(Id, Residual), CheckError> {
        if let Some(ty) = ann.lookup(t) {
            self.checked_judgment(ty, TYPE, false, ann)?;
            return Ok((ty, self.check(t, ty, env, ann)?));
        }
        let (ty, rest) = self.synthesize(t, env, ann)?;
        ann.record(t, ty);
        Ok((ty, rest))
    }
    fn synthesize(
        &mut self,
        t: Id,
        mut env: Residual,
        ann: &mut Annotations,
    ) -> Result<(Id, Residual), CheckError> {
        self.charge_synthesis()?;
        match self.nodes[t] {
            Inj(_, _) | Cases(_, _, _) => Err("sum term requires an expected type".into()),
            Unpack(_, _) | Counter(_, _) | Decide => {
                Err("evidence requires an expected type".into())
            }
            Symbol(_) => Err("search term outside a rule or query".into()),
            Kind => Err("invalid kind".into()),
            Type => Ok((KIND, env)),
            Const if self.class_methods(t).is_some() => {
                Err("a class is only available as a constraint".into())
            }
            Const => Ok((self.decl(t).ty, env)),
            Num(n) if self.pool.negative(n) => Err("negative natural literal".into()),
            Num(_) => Ok((NAT, env)),
            Integer(_) => Ok((INT, env)),
            Var(i) => {
                let level = self.context.len() - i - 1;
                let local = &self.context[level];
                if env.live {
                    match local.grade {
                        Qty::One if !env.linear.remove(&level) => {
                            let message = format!(
                                "binder {} requires 1, inferred many: unavailable at this occurrence",
                                self.label(level)
                            );
                            return Err(message.into());
                        }
                        Qty::Zero => {
                            return Err(format!(
                                "binder {} requires 0, inferred 1: erased variable in live term",
                                self.label(level)
                            )
                            .into())
                        }
                        _ => (),
                    }
                }
                let a = self.rewrite(local.ty, 0, None, i + 1)?;
                Ok((a, env))
            }
            Pi(..) => {
                let base = self.context.len();
                let sort = self.telescope_sort(t, ann);
                self.context.truncate(base);
                Ok((sort?, env))
            }
            App(..) | Pair(..) | Proj(..) | Cut(..) => self.infer_composite(t, env, ann),
            Lam(_, _) => Err("lambda requires an expected pi type".into()),
            With(a, b) => {
                self.checked_judgment(a, TYPE, false, ann)?;
                self.checked_judgment(b, TYPE, false, ann)?;
                Ok((TYPE, env))
            }
            Not(a) => {
                self.checked_judgment(a, TYPE, false, ann)?;
                Ok((TYPE, env))
            }
        }
    }
    // The second domain is under one more binder. Compare the syntax
    // after that shift, without weakening in the arena or mistaking
    // identical de Bruijn indices in different contexts for equality.
    fn same_domain(&self, a: Id, b: Id, cutoff: usize, d: usize) -> bool {
        if a == b && self.fixed_under(a, cutoff) {
            return true;
        }
        if d == 0 {
            return false;
        }
        let (mut left, mut right) = (self.node(a), self.node(b));
        match (left, right) {
            (Var(i), Var(j)) => return j == i + usize::from(i >= cutoff),
            (Const, Const) => return false, // Distinct declarations.
            _ => (),
        }
        let mut i = 0;
        loop {
            match (left.child(i), right.child(i)) {
                (Some((l, n)), Some((r, m)))
                    if n == m && self.same_domain(*l, *r, cutoff + n, d - 1) =>
                {
                    *l = *r;
                }
                (None, None) => return left == right,
                _ => return false,
            }
            i += 1;
        }
    }

    fn fresh_name(&self, mut name: String, names: &[String], module: Module<'_>) -> String {
        let scope = module.map_or_else(|| self.print_scope(), |(_, scope)| scope);
        while names.contains(&name)
            || self.global_at(&name, scope).is_some()
            || module.is_some_and(|(owner, _)| {
                self.global_at(&format!("{owner}::{name}"), scope).is_some()
            })
        {
            name.push('\'');
        }
        name
    }

    fn grade(q: Qty) -> &'static str {
        match q {
            Qty::Zero => "0 ",
            Qty::One => "1 ",
            Qty::Many => "",
        }
    }

    pub fn constraint_binder(&self, q: Qty, domain: Id, vis: Binder) -> bool {
        q == Qty::Many && vis == Binder::Implicit && self.class_application(domain).is_some()
    }

    // Stop at an ordinary arrow. Render a shared
    // domain in the scope preceding the first name in its group.
    fn telescope(
        &self,
        mut t: Id,
        mut d: usize,
        mut names: Option<&mut Pretty>,
        module: Module<'_>,
        types: Option<&Readback>,
        hidden: &mut Vec<bool>,
    ) -> String {
        let (start, level) = names
            .as_ref()
            .map_or((0, 0), |v| (v.names.len(), v.domains.len()));
        let mut groups = PrintedDomains::default();
        let base = hidden.len();
        while d != 0 {
            let Pi(q, a, b, vis) = self.node(t) else {
                break;
            };
            if vis == Binder::Arrow {
                break;
            }
            let implicit = vis == Binder::Implicit;
            d -= 1;
            if self.constraint_binder(q, a, vis) {
                let domain = match &mut names {
                    Some(ns) => self.pretty_at(a, ns, d, module),
                    None => self.render_at(a, d, types, module, hidden),
                };
                groups.constraint(&domain);
                if let Some(ns) = &mut names {
                    ns.names.push(String::new());
                    ns.domains.push(a);
                }
                hidden.push(true);
                t = b;
                continue;
            }
            let name = match &names {
                Some(ns) => {
                    let label = match vis {
                        Binder::Named(i) => self.binder_name(i).to_owned(),
                        _ => format!("x{}", ns.names.len()),
                    };
                    self.fresh_name(label, ns.names, module)
                }
                None => "_".to_owned(),
            };
            groups.append(self, (q, a, implicit), &name, d, || match &mut names {
                Some(ns) => self.pretty_at(a, ns, d, module),
                None => self.render_at(a, d, types, module, hidden),
            });
            hidden.push(false);
            if let Some(ns) = &mut names {
                ns.names.push(name);
                ns.domains.push(a);
            }
            t = b;
        }
        let body = match names {
            Some(ns) => {
                let body = self.pretty_at(t, ns, d, module);
                ns.domains.truncate(level);
                ns.names.truncate(start);
                body
            }
            None => self.render_at(t, d, types, module, hidden),
        };
        hidden.truncate(base);
        format!("{}. {body}", groups.finish())
    }

    // Reinsert braces when the function's own signature marks this
    // argument implicit, including functions bound by a telescope.
    fn implicit_domain(&self, mut f: Id, domains: &[Id], d: usize) -> Option<Id> {
        let mut n = 0;
        while let App(g, _) = self.node(f) {
            if n >= d {
                return None;
            }
            n += 1;
            f = g;
        }
        let mut ty = match self.node(f) {
            Var(i) if i < domains.len() => domains[domains.len() - 1 - i],
            Const => self.find_decl(f)?.ty,
            _ => return None,
        };
        for _ in 0..n {
            let Pi(_, _, body, _) = self.node(ty) else {
                return None;
            };
            ty = body;
        }
        match self.node(ty) {
            Pi(_, domain, _, Binder::Implicit) => Some(domain),
            _ => None,
        }
    }

    // Render a type relative to the names of its outer implicit binders.
    pub fn pretty(&self, t: Id, names: &mut Vec<String>, d: usize) -> String {
        self.pretty_in(None, t, names, d)
    }

    // An unelaborated type operand omits the inferred slots already.
    // The next written argument must stay explicit even when the
    // declaration starts with a hidden binder.
    pub fn pretty_surface_type(&self, t: Id, names: &mut Vec<String>, d: usize) -> String {
        self.pretty_at(
            t,
            &mut Pretty {
                names,
                domains: Vec::new(),
                surface: true,
            },
            d,
            None,
        )
    }

    pub fn pretty_in(
        &self,
        module: Module<'_>,
        t: Id,
        names: &mut Vec<String>,
        d: usize,
    ) -> String {
        let mut env = Pretty {
            surface: false,
            names,
            domains: Vec::new(),
        };
        if d != 0
            && matches!(
                self.node(t),
                Pi(_, _, _, Binder::Named(_) | Binder::Implicit)
            )
        {
            self.telescope(t, d, Some(&mut env), module, None, &mut Vec::new())
        } else {
            self.pretty_at(t, &mut env, d, module)
        }
    }

    // Preserve inferred names in edits, including references from
    // later domains. The caller supplies the original signature body.
    pub fn inferred_prefix<'a>(
        &self,
        fields: impl Iterator<Item = (&'a str, Id)>,
        d: usize,
    ) -> (String, Vec<String>) {
        self.inferred_prefix_in(None, fields, d)
    }

    pub fn inferred_prefix_in<'a>(
        &self,
        module: Module<'_>,
        fields: impl Iterator<Item = (&'a str, Id)>,
        d: usize,
    ) -> (String, Vec<String>) {
        let mut env = Pretty {
            surface: false,
            names: &mut Vec::new(),
            domains: Vec::new(),
        };
        let mut groups = PrintedDomains::default();
        let mut descriptions = Vec::new();
        for (name, ty) in fields {
            let domain = groups.append(self, (Qty::Zero, ty, true), name, d, || {
                self.pretty_at(ty, &mut env, d, module)
            });
            descriptions.push(domain.to_owned());
            env.names.push(name.to_owned());
            env.domains.push(ty);
        }
        let mut prefix = groups.finish();
        if !prefix.is_empty() {
            prefix.push_str(". ");
        }
        (prefix, descriptions)
    }

    fn pretty_at(&self, t: Id, env: &mut Pretty, d: usize, module: Module<'_>) -> String {
        if d == 0 {
            return "...".to_string();
        }
        match self.node(t) {
            Var(i) if i < env.names.len() => env.names[env.names.len() - 1 - i].clone(),
            Pi(_, _, _, Binder::Named(_) | Binder::Implicit) => {
                format!(
                    "({})",
                    self.telescope(t, d, Some(env), module, None, &mut Vec::new())
                )
            }
            Pi(q, a, b, Binder::Arrow) => {
                let domain = self.pretty_at(a, env, d - 1, module);
                env.names.push(String::new());
                env.domains.push(a);
                let cod = self.pretty_at(b, env, d - 1, module);
                env.names.pop();
                env.domains.pop();
                if q == Qty::Zero && a != TYPE {
                    format!("(0 _ : {domain}. {cod})")
                } else {
                    let arrow = if q == Qty::One { "⊸" } else { "->" };
                    format!("({domain} {arrow} {cod})")
                }
            }
            App(f, x) => {
                if let Some(name) = self.neutral_method(t) {
                    return local_name(&name, module).to_owned();
                }
                let head = self.pretty_at(f, env, d - 1, module);
                let implicit = if env.surface {
                    None
                } else {
                    self.implicit_domain(f, &env.domains, d)
                };
                if implicit.is_some_and(|a| self.class_application(a).is_some())
                    || self.has_classes() && self.is_instance(x)
                {
                    return head;
                }
                let arg = self.pretty_at(x, env, d - 1, module);
                if implicit.is_some() {
                    format!("({head} {{{arg}}})")
                } else {
                    format!("({head} {arg})")
                }
            }
            Not(x) => format!("not ({})", self.pretty_at(x, env, d - 1, module)),
            With(l, r) => format!(
                "({} & {})",
                self.pretty_at(l, env, d - 1, module),
                self.pretty_at(r, env, d - 1, module)
            ),
            _ => self.render_at(t, d, None, module, &mut Vec::new()),
        }
    }
    pub fn render(&self, t: Id, d: usize) -> String {
        if d != 0
            && matches!(
                self.node(t),
                Pi(_, _, _, Binder::Named(_) | Binder::Implicit)
            )
        {
            self.telescope(t, d, None, None, None, &mut Vec::new())
        } else {
            self.render_at(t, d, None, None, &mut Vec::new())
        }
    }
    pub fn render_normal(&self, nf: &Readback, d: usize) -> String {
        if nf.ascriptions.is_empty() && nf.dictionaries.is_empty() {
            self.render(nf.term, d)
        } else {
            self.render_at(nf.term, d, Some(nf), None, &mut Vec::new())
        }
    }
    fn render_at(
        &self,
        t: Id,
        d: usize,
        types: Option<&Readback>,
        module: Module<'_>,
        hidden: &mut Vec<bool>,
    ) -> String {
        if d == 0 {
            return "...".to_string();
        }
        let mut sub = |i| self.render_at(i, d - 1, types, module, hidden);
        if let Some(name) = self.neutral_method(t) {
            return local_name(&name, module).to_owned();
        }
        let text = match self.nodes[t] {
            Decide => "decide".to_string(),
            Unpack(s, h) => format!("unpack ({}) ({})", sub(s), sub(h)),
            Counter(x, n) => format!("counter {} {}", sub(x), sub(n)),
            Type => "type".to_string(),
            Symbol(i) => self.binder_name(i).to_owned(),
            Kind => "kind".to_string(),
            Const => {
                let scope = module.map_or_else(|| self.print_scope(), |(_, scope)| scope);
                local_name(self.spelling_at(t, scope).unwrap(), module).to_owned()
            }
            Num(n) | Integer(n) => self.pool.show(n),
            Var(i) => {
                let skipped = hidden.iter().rev().take(i).filter(|&&hide| hide).count();
                format!("#{}", i - skipped)
            }
            // Applying a lambda can hide its original implicit telescope.
            // A registered dictionary is still evidence, even in errors
            // rendered before a normal-form annotation is available.
            App(f, x)
                if types.is_some_and(|nf| nf.dictionaries.contains(&t))
                    || self.has_classes()
                        && (self.is_instance(x)
                            || self
                                .implicit_domain(f, &[], d)
                                .is_some_and(|a| self.class_application(a).is_some())) =>
            {
                match self.node(f) {
                    App(head, carrier) if self.implicit_domain(head, &[], d) == Some(TYPE) => {
                        format!("({} {{{}}})", sub(head), sub(carrier))
                    }
                    _ => sub(f),
                }
            }
            App(f, x) => format!("({} {})", sub(f), sub(x)),
            Pi(_, _, _, Binder::Named(_) | Binder::Implicit) => {
                format!("({})", self.telescope(t, d, None, module, types, hidden))
            }
            Pi(q, a, b, Binder::Arrow) => {
                let domain = sub(a);
                hidden.push(false);
                let body = self.render_at(b, d - 1, types, module, hidden);
                hidden.pop();
                if q == Qty::Zero && a != TYPE {
                    format!("(0 _ : {domain}. {body})")
                } else {
                    let arrow = if q == Qty::One { "⊸" } else { "->" };
                    format!("({domain} {arrow} {body})")
                }
            }
            Lam(i, b) => {
                let constraint = matches!(self.binder(i), BinderName::Evidence);
                hidden.push(constraint);
                let body = self.render_at(b, d - 1, types, module, hidden);
                hidden.pop();
                if constraint {
                    body
                } else {
                    format!("(_ => {body})")
                }
            }
            Not(a) => format!("not {}", sub(a)),
            Pair(x, y) => format!("<{}, {}>", sub(x), sub(y)),
            With(x, y) => format!("({} & {})", sub(x), sub(y)),
            Inj(l, a) => format!("{} {}", if l { "inl" } else { "inr" }, sub(a)),
            Cases(s, l, r) => format!("cases {} {} {}", sub(s), sub(l), sub(r)),
            Proj(l, a) => format!("{} {}", if l { "fst" } else { "snd" }, sub(a)),
            Cut(x, y) => format!("cut {} {}", sub(x), sub(y)),
        };
        match types.and_then(|nf| nf.ascriptions.get(&t)) {
            Some(&ty) => format!(
                "({text} : {})",
                self.render_at(ty, d - 1, types, module, hidden)
            ),
            None => text,
        }
    }
}

#[test]
fn anonymous_binders_survive_relocation_but_not_rollback() {
    let mut original = Kernel::new(10_000);
    let shared = original.mark();
    let hidden = original.bind(BinderName::Evidence, NAT);
    let end = original.mark();

    // Reuse the same name slot and the same display hint for an
    // ordinary binder. Neither gives it the status of evidence.
    let mut fork = original.fork_at(end, None);
    assert_eq!(fork.render(hidden, 4), "nat");
    fork.rewind(shared);
    let named = fork.lambda(BinderName::Evidence.hint().to_owned(), NAT);
    assert_eq!(fork.render(named, 4), "(_ => nat)");

    // The copied evidence now follows the ordinary binder.
    let mut moved = Relocation::new(shared);
    let imported = fork
        .relocate(&original, &mut moved, shared, end, [hidden].into_iter())
        .unwrap();
    assert_eq!(fork.render(imported[0], 4), "nat");
    assert_eq!(fork.render(named, 4), "(_ => nat)");
}

#[test]
fn repeated_lambdas_preserve_usage_and_budget() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let linear = k.arrow(NAT, NAT)?;
    let result = k.push(Pi(Qty::Many, linear, NAT, Binder::Arrow));
    let ty = k.push(Pi(Qty::Many, linear, result, Binder::Arrow));
    let use_both = k.declare("both", ty, None)?;
    let var = k.push(Var(0));
    let id = k.lambda("x".into(), var);
    let one = k.push(App(use_both, id));
    let both = k.push(App(one, id));

    let mut spare = 1_000;
    k.isolated(&mut spare, |k| k.check_closed(both, NAT, true))?;
    for fuel in 0..=(1_000 - spare) + 1 {
        let mut cold = fuel;
        let mut warm = fuel;
        let expected = k.isolated(&mut cold, |k| k.check_closed(both, NAT, true));
        let actual = k.isolated(&mut warm, |k| k.check_derivation(both, NAT));
        assert_eq!((actual, warm), (expected, cold));
    }

    // A reused code address cannot authorize a term in the next trial.
    let zero = k.push(Num(crate::number::zero()));
    for body in [var, zero, var] {
        let valid = k.isolated(&mut 1_000, |k| {
            let lambda = k.lambda("x".into(), body);
            let term = k.push(App(one, lambda));
            k.check_derivation(term, NAT)
        });
        assert_eq!(valid.is_ok(), body == var);
    }

    let discard = k.lambda("x".into(), zero);
    let changed = k.arrow(INT, INT)?;
    let mut cache = CheckedArguments {
        end: k.nodes.len(),
        tree_cost: true,
        ..Default::default()
    };
    let mut check = |k: &mut Kernel, ty, q| {
        k.argument(
            discard,
            ty,
            q,
            Residual::new(true),
            &mut Annotations::Shared(&mut cache),
        )
    };
    check(&mut k, linear, Qty::Zero)?;
    let spare = k.fuel;
    k.fuel = 1;
    check(&mut k, linear, Qty::Zero)?;
    assert_eq!(k.fuel, 0);
    assert!(check(&mut k, linear, Qty::Zero).is_err());
    k.fuel = spare;
    assert!(check(&mut k, changed, Qty::Zero).is_err());
    assert!(check(&mut k, linear, Qty::Many).is_err());
    assert!(check(&mut k, linear, Qty::One).is_err());
    let stop = Interrupt::default();
    k.set_interrupt(&stop);
    stop.cancel();
    assert!(
        matches!(check(&mut k, linear, Qty::Zero), Err(CheckError::Other(e)) if e.contains("cancelled"))
    );
    assert!(cache.lambdas.contains_key(&(discard, linear, false)));
    Ok(())
}

#[test]
fn nested_erased_argument_keeps_live_charges_exact() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    let unary = k.push(Pi(Qty::Many, NAT, NAT, Binder::Arrow));
    let ty = k.push(Pi(Qty::Zero, unary, NAT, Binder::Arrow));
    let ignore = k.declare("ignore", ty, None)?;
    let x = k.push(Var(0));
    let id = k.lambda("x".into(), x);
    let body = k.push(App(ignore, id));
    let outer = k.lambda("y".into(), body);
    for tree_cost in [false, true] {
        let mut cache = CheckedArguments {
            end: k.nodes.len(),
            tree_cost,
            ..Default::default()
        };
        let mut check = |budget| {
            let mut left = budget;
            let result = k.isolated(&mut left, |k| {
                k.argument(
                    outer,
                    unary,
                    Qty::Many,
                    Residual::new(true),
                    &mut Annotations::Shared(&mut cache),
                )
            });
            (result.is_ok(), budget - left)
        };
        let (cold_ok, cold) = check(1000);
        let (warm_ok, warm) = check(1000);
        assert!(cold_ok && warm_ok && cold > warm && warm > 1);
        assert_eq!(check(warm), (true, warm));
        assert_eq!(check(warm - 1), (false, warm - 1));
    }
    Ok(())
}

#[test]
fn closed_lambda_reuse_preserves_nested_offsets_and_costs() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let unary = k.push(Pi(Qty::Many, NAT, NAT, Binder::Arrow));
    let binary = k.push(Pi(Qty::One, NAT, unary, Binder::Arrow));
    let ty = k.push(Pi(Qty::Many, binary, NAT, Binder::Arrow));
    let use_function = k.declare("use_function", ty, None)?;
    let x = k.push(Var(1));
    let inner = k.lambda("ignore".into(), x);
    let closed = k.lambda("take".into(), inner);
    let call = k.push(App(use_function, closed));
    // The same closed lambda consumes its own linear input at different
    // offsets, including across the first 64 levels of the context.
    let left = k.lambda("ambient".into(), call);
    let (mut right, mut domain) = (left, unary);
    for _ in 0..65 {
        right = k.lambda("ambient".into(), right);
        domain = k.push(Pi(Qty::Many, NAT, domain, Binder::Arrow));
    }
    let pair = k.push(Pair(left, right));
    let goal = k.push(With(unary, domain));
    let mut spare = 1000;
    k.isolated(&mut spare, |k| k.check_closed(pair, goal, true))?;
    for fuel in 0..=1000 - spare + 1 {
        let mut reference = fuel;
        let expected = k.isolated(&mut reference, |k| k.check_closed(pair, goal, true));
        for tree_cost in [true, false] {
            let mut actual = fuel;
            let result = k.isolated(&mut actual, |k| k.check_proof(pair, goal, tree_cost));
            assert_eq!((&result, actual), (&expected, reference));
        }
    }
    for classes in [false, true] {
        if classes {
            crate::lf_parse::Parser::new("%class action a where\n  start : a")?
                .run(&mut k, false)?;
        }
        let mut cache = CheckedArguments {
            end: k.nodes.len(),
            ..Default::default()
        };
        k.judgment(pair, goal, true, &mut Annotations::Shared(&mut cache))?;
        assert_eq!(
            cache.lambdas.contains_key(&(closed, binary, true)),
            !classes
        );
    }
    Ok(())
}

#[test]
fn open_lambda_cannot_reuse_another_context() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let unary = k.push(Pi(Qty::Many, NAT, NAT, Binder::Arrow));
    let erased = k.push(Pi(Qty::Zero, NAT, NAT, Binder::Arrow));
    let ty = k.push(Pi(Qty::Many, unary, NAT, Binder::Arrow));
    let use_function = k.declare("use_function", ty, None)?;
    let x = k.push(Var(1));
    let open = k.lambda("ignore".into(), x);
    let call = k.push(App(use_function, open));
    let scope = k.lambda("ambient".into(), call);
    let pair = k.push(Pair(scope, scope));
    let goal = k.push(With(unary, erased));
    k.check_closed(scope, unary, true)?;
    for tree_cost in [true, false] {
        assert!(k
            .check_proof(pair, goal, tree_cost)
            .unwrap_err()
            .contains("erased variable"));
    }
    Ok(())
}

#[test]
fn proof_scratch_preserves_errors_and_fuel() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    crate::lf_parse::Parser::new(
        "ix : nat -> type\nid : nat -o nat = x => x\nmk : (0 n : nat) -> ix (id n)",
    )?
    .run(&mut k, false)?;
    let mk = k.lookup("mk")?;
    let ix = k.lookup("ix")?;
    let zero = k.push(Num(Word::small(0)));
    let one = k.push(Num(Word::small(1)));
    let goal = k.push(App(ix, zero));
    let mut work = CheckedArguments {
        end: k.nodes.len(),
        ..Default::default()
    };
    // Alternate a successful conversion and a mismatch at the same
    // temporary addresses. Interrupt both substitution and conversion
    // at every earlier point, then reuse their storage after the error.
    for value in [zero, one, zero] {
        let mut left = k.fuel;
        let outcome = k.isolated(&mut left, |k| {
            let term = k.push(App(mk, value));
            k.check_closed(term, goal, true)
        });
        assert_eq!(outcome.is_ok(), value == zero);
        for fuel in 0..=k.fuel - left + 1 {
            let mut ordinary = fuel;
            let expected = k.isolated(&mut ordinary, |k| {
                let term = k.push(App(mk, value));
                k.check_closed(term, goal, true)
            });
            for tree_cost in [false, true] {
                work.tree_cost = tree_cost;
                let mut shared = fuel;
                let result = k.isolated(&mut shared, |k| {
                    let term = k.push(App(mk, value));
                    k.judgment(term, goal, true, &mut Annotations::Shared(&mut work))
                });
                assert_eq!((&result, shared), (&expected, ordinary));
            }
        }
    }
    // A cancelled call must still observe the interrupt before spending
    // any fuel, even with both scratch buffers already populated.
    let stop = Interrupt::default();
    k.set_interrupt(&stop);
    stop.cancel();
    for tree_cost in [false, true] {
        work.tree_cost = tree_cost;
        let mut left = 100;
        let error = k.isolated(&mut left, |k| {
            let term = k.push(App(mk, zero));
            k.judgment(term, goal, true, &mut Annotations::Shared(&mut work))
        });
        assert!(error.unwrap_err().contains("cancelled"));
        assert_eq!(left, 100);
    }
    Ok(())
}

#[test]
fn rigid_application_comparison_preserves_scopes_and_reduction() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    let ty = k.arrow(NAT, NAT)?;
    let f = k.declare("f", ty, None)?;
    let zero = k.push(Num(Word::small(0)));
    let one = k.push(Num(Word::small(1)));
    let left = k.push(App(f, zero));
    let right = k.push(App(f, zero));
    let other = k.push(App(f, one));
    assert!(k.equal(left, right)?);
    assert!(!k.equal(left, other)?);
    assert!(k.isolated(&mut 0, |k| k.equal(left, right)).is_err());

    // An identical variable occurrence still needs the enclosing scope.
    let open = k.push(Var(0));
    let a = k.push(App(f, open));
    let b = k.push(App(f, open));
    assert!(k.equal_at(a, b, 0).is_err());
    assert!(k.equal_at(a, b, 1)?);

    // A closed argument still needs its own typing and resource check.
    let negative = k.push(Integer(crate::number::zero()));
    let malformed = k.push(App(f, negative));
    assert!(k.check_closed(malformed, NAT, true).is_err());

    // Widening and defined heads keep the evaluator and its full charge.
    let id = k.lambda("x".into(), open);
    let alias = k.declare("alias", ty, Some(id))?;
    for head in [k.of_nat, alias] {
        let a = k.push(App(head, zero));
        let b = k.push(App(head, zero));
        let mut actual = 1000;
        let mut reference = actual;
        assert!(k.isolated(&mut reference, |k| nbe::convert(k, a, b, 0))?);
        assert!(k.isolated(&mut actual, |k| k.equal(a, b))?);
        assert_eq!(actual, reference);
    }
    let interrupt = Interrupt::default();
    k.set_interrupt(&interrupt);
    interrupt.cancel();
    assert!(k.equal(left, right).unwrap_err().contains("cancelled"));
    Ok(())
}

#[test]
fn closed_spine_checks_are_metered_and_defer_to_conversion() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    let ty = k.arrow(NAT, NAT)?;
    let f = k.declare("f", ty, None)?;
    let v = k.push(Var(0));
    let id = k.lambda("x".into(), v);
    let beta = k.declare("beta", ty, Some(id))?;
    let zero = k.push(Num(Word::small(0)));
    let fresh = k.push(Num(Word::small(0)));
    let one = k.push(Num(Word::small(1)));
    let reduced = k.push(App(beta, zero));
    let wrong = k.push(App(beta, one));
    let depth = 100;
    let chain = |k: &mut Kernel, leaf| (0..depth).fold(leaf, |t, _| k.push(App(f, t)));
    let a = chain(&mut k, zero);
    for (leaf, expected) in [(fresh, true), (reduced, true), (wrong, false)] {
        let b = chain(&mut k, leaf);
        let budget = 10_000;
        let mut actual = budget;
        let mut reference = budget;
        assert_eq!(
            k.isolated(&mut reference, |k| nbe::convert(k, a, b, 0))?,
            expected
        );
        assert_eq!(k.isolated(&mut actual, |k| k.equal(a, b))?, expected);
        if leaf == fresh {
            assert!(reference < actual && actual < budget);
            let mut short = budget - actual - 1;
            assert!(k.isolated(&mut short, |k| k.equal(a, b)).is_err());
        } else {
            // Even an innermost mismatch costs at most one extra scan.
            assert!(actual + depth >= reference);
        }
    }
    Ok(())
}

#[test]
fn closed_dependent_arguments_do_not_retain_scratch_ids() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let mut input = crate::lf_parse::Parser::new(
        "ix : nat -> type\nmk : (0 n : nat) -> ix n\nother : nat -> type\nat : nat -> nat -> type",
    )?;
    input.run(&mut k, false)?;
    let ix = k.lookup("ix")?;
    let mk = k.lookup("mk")?;
    let zero = k.push(Num(Word::small(0)));
    let one = k.push(Num(Word::small(1)));
    let term = k.push(App(mk, zero));
    let goal = k.push(App(ix, zero));
    let wrong = k.push(App(ix, one));
    let other = k.lookup("other")?;
    let wrong_family = k.push(App(other, zero));
    let at = k.lookup("at")?;
    let mut reference = k.clone();
    k.isolated(&mut 10_000, |k| {
        let end = k.nodes.len();
        let mut cache = CheckedArguments {
            end,
            ..Default::default()
        };
        let mut ann = Annotations::Shared(&mut cache);
        let mut check =
            |k: &mut Kernel, ty| k.argument(term, ty, Qty::Zero, Residual::new(true), &mut ann);
        check(k, goal)?;
        let first = k.nodes.len();
        assert!(first > end); // instantiating the codomain allocated a fresh application
        check(k, goal)?;
        assert_eq!(k.nodes.len(), first);
        assert!(matches!(check(k, wrong), Err(CheckError::Mismatch(_))));

        // A fresh application with the same two children is the same
        // domain. The first live check must still pay for the proof.
        let rebuilt = k.push(App(ix, zero));
        let mut linear =
            |k: &mut Kernel, ty| k.argument(term, ty, Qty::One, Residual::new(true), &mut ann);
        let before = k.fuel;
        linear(k, rebuilt)?;
        let cold = before - k.fuel;
        let before = k.fuel;
        linear(k, goal)?;
        let warm = before - k.fuel;
        assert!(0 < warm && warm < cold);
        assert!(matches!(linear(k, wrong), Err(CheckError::Mismatch(_))));
        assert!(linear(k, wrong_family).is_err());

        // A transient term or either transient child of an expected
        // application cannot contribute an address, even at the boundary.
        let eligible = |k: &Kernel, end, t, ty| {
            CheckedArguments {
                end,
                ..Default::default()
            }
            .key(k, t, ty, Qty::One, &Residual::new(true))
            .is_some()
        };
        let copy = k.push(App(mk, zero));
        let fresh = k.push(Num(Word::small(0)));
        let index = k.push(App(ix, fresh));
        let prefix = k.push(App(at, zero));
        let family = k.push(App(prefix, zero));
        assert!(eligible(k, end, term, rebuilt));
        assert!(!eligible(k, copy, copy, goal));
        assert!(!eligible(k, fresh, term, index));
        assert!(!eligible(k, prefix, term, family));
        Ok::<_, String>(())
    })?;
    assert_eq!(
        k.declare("later", NAT, None)?,
        reference.declare("later", NAT, None)?
    );
    Ok(())
}

#[test]
fn shared_linear_arguments_follow_their_binders() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let mut input = crate::lf_parse::Parser::new(
        "ix : nat -> type\nwrap : nat -o ix 0\ncombine : ix 0 -o ix 0 -o nat",
    )?;
    input.run(&mut k, false)?;
    let ix = k.lookup("ix")?;
    let wrap = k.lookup("wrap")?;
    let combine = k.lookup("combine")?;
    let zero = k.push(Num(Word::small(0)));
    let goal = k.push(App(ix, zero));
    let x = k.push(Var(0));
    let shared = k.push(App(wrap, x));
    let once = k.lambda("x".into(), shared);
    let pair = k.push(Pair(once, once));
    let accepts = k.arrow(NAT, goal)?;
    let rejects = k.arrow(INT, goal)?;
    let both = k.push(With(accepts, accepts));
    let mixed = k.push(With(accepts, rejects));
    k.check_graph_proof(pair, both)?;
    assert!(k.check_graph_proof(pair, mixed).is_err());

    // The same open argument consumes the only linear input twice.
    let first = k.push(App(combine, shared));
    let again = k.push(App(first, shared));
    let twice = k.lambda("x".into(), again);
    let ty = k.arrow(NAT, NAT)?;
    assert!(k.check_graph_proof(twice, ty).is_err());
    Ok(())
}

#[test]
fn shared_arguments_remain_typed_and_charged() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let zero = k.push(Num(Word::small(0)));
    // Across judgments the same arena slots can refer to different syntax.
    let ty = k.push(Pi(Qty::Many, NAT, NAT, Binder::Arrow));
    let next = k.declare("next", ty, None)?;
    let wrong = k.push(Integer(Word::small(0)));
    for arg in [zero, wrong, zero] {
        let result = k.isolated(&mut 1_000, |k| {
            let inner = k.push(App(next, arg));
            let outer = k.push(App(next, inner));
            k.check_graph_proof(outer, NAT)
        });
        assert_eq!(result.is_ok(), arg == zero);
    }

    // One shared argument is valid erased but discards a linear binder
    // in live code. Its earlier judgment cannot authorize that use.
    let linear = k.arrow(NAT, NAT)?;
    let consumer_ty = k.push(Pi(Qty::Many, linear, NAT, Binder::Arrow));
    let consumer = k.declare("consume", consumer_ty, None)?;
    let unused = k.lambda("x".into(), zero);
    let hidden = k.push(App(consumer, unused));
    let mut cache = CheckedArguments {
        end: k.nodes.len(),
        ..Default::default()
    };
    let mut test = |k: &mut Kernel, expected, grade| {
        k.argument(
            hidden,
            expected,
            grade,
            Residual::new(true),
            &mut Annotations::Shared(&mut cache),
        )
    };
    let first = k.fuel;
    test(&mut k, NAT, Qty::Zero)?;
    // Each reuse consumes fuel. Exhaustion cannot convert a rejection
    // into success or authorize an earlier proof in a different phase.
    let before = k.fuel;
    for _ in 0..8 {
        test(&mut k, NAT, Qty::Zero)?;
    }
    let reused = before - k.fuel;
    assert!(reused >= 8 && reused < 8 * (first - before));
    k.fuel = 0;
    assert!(test(&mut k, NAT, Qty::Zero).is_err());
    k.fuel = before;
    assert!(test(&mut k, INT, Qty::Zero).is_err());
    assert!(test(&mut k, NAT, Qty::Many).is_err());
    assert!(test(&mut k, NAT, Qty::One).is_err());
    let stop = Interrupt::default();
    k.set_interrupt(&stop);
    stop.cancel();
    assert!(
        matches!(test(&mut k, NAT, Qty::Zero), Err(CheckError::Other(e)) if e.contains("cancelled"))
    );
    Ok(())
}

#[cfg(test)]
#[test]
fn application_substitution_crosses_both_children() -> Result<(), String> {
    let mut k = Kernel::new(1000);
    let here = k.push(Var(0));
    let slot = k.push(Var(1));
    let older = k.push(Var(2));
    // Beneath a binder, the first and second applications need only
    // one child changed each. The outer application needs both.
    let left = k.push(App(here, slot));
    let right = k.push(App(older, here));
    let body = k.push(App(left, right));
    let term = k.lambda("x".into(), body);
    let nat_fn = k.arrow(NAT, NAT)?;
    let f = k.declare("f", nat_fn, None)?;
    let replacement = k.push(App(f, here));
    let replaced = k.subst(term, replacement)?;
    let Lam(_, result) = k.node(replaced) else {
        unreachable!()
    };
    let App(a, b) = k.node(result) else {
        unreachable!()
    };
    let App(x, arg) = k.node(a) else {
        unreachable!()
    };
    let App(y, z) = k.node(b) else { unreachable!() };
    let App(head, shifted) = k.node(arg) else {
        unreachable!()
    };
    assert_eq!((x, z, head), (here, here, f));
    assert!(matches!(k.node(shifted), Var(1)));
    assert!(matches!(k.node(y), Var(1)));
    Ok(())
}

#[cfg(test)]
#[test]
fn nested_applications_preserve_scope_on_a_small_stack() -> Result<(), String> {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut k = Kernel::new(100_000);
            crate::lf_parse::Parser::new(
                "a : type\nstep : a -o a\nshare : a -o (a & a)\n\
                 join : (a & a) -o a\ntake : (a + a) -o a\nerase : (0 u : a) -> a",
            )?
            .run(&mut k, false)?;
            let a = k.lookup("a")?;
            let ty = k.arrow(a, a)?;
            let x = k.push(Var(0));
            let step = k.lookup("step")?;
            let mut chain = x;
            for _ in 0..240 {
                chain = k.push(App(step, chain));
            }
            let good = k.lambda("x".into(), chain);
            k.check_graph_proof(good, ty)?;

            // Both arms must consume x. An enclosing erased argument
            // suspends all linear use, so its lambda must fail at exit.
            let take = k.lookup("take")?;
            let join = k.lookup("join")?;
            let share = k.lookup("share")?;
            let mut term = x;
            for _ in 0..40 {
                let pair = k.push(Pair(term, x));
                let result = k.push(App(join, pair));
                let left = k.push(Inj(true, result));
                let next = k.push(App(take, left));
                let both = k.push(App(share, next));
                term = k.push(Proj(true, both));
            }
            let erased = k.push(App(k.lookup("erase")?, term));
            let bad = k.lambda("x".into(), erased);
            assert!(k
                .check_graph_proof(bad, ty)
                .unwrap_err()
                .contains("unused at scope exit"));
            assert!(k.context.is_empty());
            let good = k.lambda("x".into(), term);
            let mut types = HashMap::new();
            k.judgment(good, ty, true, &mut Annotations::Record(&mut types))?;
            assert_eq!(types[&term], Some(a));
            assert_eq!(types[&good], Some(ty));
            k.check_graph_proof(good, ty)
        })
        .unwrap()
        .join()
        .unwrap()
}

#[cfg(test)]
#[test]
fn application_across_a_long_telescope() -> Result<(), String> {
    const DEPTH: usize = 2048;
    let mut k = Kernel::new(100_000);
    let f = k.remember_name("f".into());
    let zero = k.push(Num(Word::small(0)));
    let mut ty = NAT;
    let mut captured = k.push(Var(DEPTH));
    let mut call = k.push(Var(0));
    for _ in 0..DEPTH {
        ty = k.push(Pi(Qty::Many, NAT, ty, Binder::Arrow));
        captured = k.push(Lam(f, captured));
        call = k.push(App(call, zero));
    }
    let goal = k.push(Pi(Qty::One, ty, NAT, Binder::Named(f)));
    assert_eq!(k.classify(goal)?, TYPE);
    let unused = k.push(Lam(f, zero));
    assert!(k.check_closed(unused, goal, true).is_err());
    assert!(k.context.is_empty());
    let use_once = k.push(Lam(f, call));
    k.check_closed(use_once, goal, true)?;
    let constant = k.subst(captured, zero)?;
    k.check_closed(constant, ty, true)?;
    let applied = k.subst(call, constant)?;
    assert_eq!(k.whnf(applied)?, zero);
    Ok(())
}

#[cfg(test)]
#[test]
fn speculative_checks_preserve_phase_and_report_interrupts() {
    let mut k = Kernel::new(10_000);
    let ty = k.arrow(NAT, NAT).unwrap();
    let zero = k.push(Num(crate::number::zero()));
    let drop = k.lambda("x".into(), zero);
    assert!(k
        .probe_at(drop, Some(ty), &[], &[], false)
        .unwrap()
        .is_some());
    assert!(k.probe(drop, Some(ty), &[], &[]).unwrap().is_none());
    let mut left = 1;
    k.trial(&mut left, |k| {
        assert!(k.probe_at(drop, Some(ty), &[], &[], false).is_err());
        Ok(String::new())
    })
    .unwrap();
    assert_eq!(left, 0);
    let interrupt = Interrupt::default();
    k.set_interrupt(&interrupt);
    interrupt.cancel();
    assert!(k.probe(drop, Some(ty), &[], &[]).is_err());
}

#[test]
fn branch_commits_only_a_paid_success() -> Result<(), String> {
    let mut k = Kernel::new(1_000);
    let mut left = 5;
    for reply in [Ok(None), Err("rejected".into()), Ok(Some(()))] {
        let answer = k.trying(&mut left, |k| {
            k.branch_proposal(|worker| {
                worker.declare("guess", NAT, None)?;
                worker.tick()
            })?;
            assert!(!k.declared("guess"));
            k.declare("answer", NAT, None)?;
            reply.clone()
        });
        assert_eq!(answer, reply);
        assert_eq!(k.declared("answer"), reply == Ok(Some(())));
    }
    assert_eq!(left, 2);
    assert_eq!(k.remaining_steps(), left);
    let result = k.trying(&mut left, |k| {
        k.tick()?;
        k.tick()?;
        k.declare("late", NAT, None)?;
        Ok(Some(()))
    });
    assert_eq!(result, Ok(None));
    assert!(!k.declared("late"));
    assert_eq!(left, 0);
    assert_eq!(k.remaining_steps(), 2);
    Ok(())
}

#[test]
fn proposal_ownership_and_cleanup() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    let owner = Arc::new(());
    let mark = k.proposal_mark();
    let (mut entry, value) = k.in_proposal(Some(owner.clone()), |k| {
        let body = k.push(Var(0));
        let id = k.lambda("first".into(), body);
        assert!(k.proposal(mark, &mut 0).is_none());
        (k.proposal(mark, &mut (1 << 20)).unwrap(), id)
    });
    assert!(!entry.matches(&k));
    k.in_proposal(Some(Arc::new(())), |other| {
        assert!(!entry.matches(other));
        let body = other.push(Var(0));
        assert_eq!(other.lambda("second".into(), body), value);
    });
    k.in_proposal(Some(owner), |k| {
        assert!(entry.matches(k));
        assert!(!entry.matches(&k.clone()));
        let before = k.remaining_steps();
        let rejected = entry.with(k, |k| {
            assert!(matches!(k.node(value), Lam(..)));
            k.tick()?;
            k.declare("temporary", NAT, None)?;
            Err("failed continuation".into())
        });
        assert_eq!(rejected, Err("failed continuation".into()));
        assert!(entry.matches(k));
        assert!(!k.declared("temporary"));
        assert!(k.remaining_steps() < before);
        let again = entry.with(k, |k| {
            assert!(matches!(k.node(value), Lam(..)));
            assert!(!k.declared("temporary"));
            Ok(Some("accepted".into()))
        });
        assert_eq!(again, Ok(Some("accepted".into())));
    });
    assert!(!entry.matches(&k));
    Ok(())
}

#[test]
fn nested_signature_rollback() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let root = k.mark();
    for name in ["left", "right"] {
        let source = format!("%data item : type where\n  {name} : item");
        crate::lf_parse::Parser::new(&source)?.run(&mut k, false)?;
        let outer = k.mark();
        let copy = format!("alias = {name}");
        crate::lf_parse::Parser::new(&copy)?.run(&mut k, false)?;
        k.rewind(outer);
        assert!(!k.declared("alias"));
        let ctor = k.lookup(name)?;
        assert_eq!(k.spelling(ctor), Some(name));
        assert_eq!(k.constructor(ctor)?.cases[0], k.lookup("item_case")?);
        k.rewind(root);
        for old in ["item", name, "item_case", "item_caseDep", "item_ind"] {
            assert!(!k.declared(old));
        }
    }
    Ok(())
}

#[test]
fn imported_signatures_keep_their_declaration_scope() -> Result<(), String> {
    use crate::lf_parse::{Modules, Parser};
    let unit = "%import other\nitem : type\nx0 : item\n\
        route : late : item. item -> other::item\n\
        vec : nat -> type\np : 0 n : nat. vec n -> vec n -> type\nboth : p N V W";
    let check = |source: &str| -> Result<Kernel, String> {
        let modules = Modules::resolve("entry", source, |name| match name {
            "box" => Ok(unit.into()),
            "other" => Ok("item : type".into()),
            _ => unreachable!(),
        })?;
        let mut parser = Parser::new(source)?;
        let mut k = Kernel::new(100_000);
        modules.prepare(&mut parser, &mut k)?;
        parser.run(&mut k, false)?;
        Ok(k)
    };
    let standalone = check(unit)?;
    let mut imported = check("%import box")?;
    let origin = Some(("box", imported.print_scope()));
    // The observer renders these signatures after more names have appeared.
    imported.declare("box::late", imported.lookup("box::item")?, None)?;
    for name in ["route", "both"] {
        let ty = standalone.constant_type(standalone.lookup(name)?);
        let other = imported.constant_type(imported.lookup(&format!("box::{name}"))?);
        let display = standalone.pretty(ty, &mut Vec::new(), 64);
        assert_eq!(
            imported.pretty_in(origin, other, &mut Vec::new(), 64),
            display
        );
        if name == "route" {
            assert_eq!(display, "late : item. (item -> other::item)");
        } else {
            assert!(display.starts_with("{0 x0' : nat, "), "{display}");
        }
    }
    let ty = imported.constant_type(imported.lookup("box::both")?);
    let Pi(_, n, body, _) = imported.node(ty) else {
        unreachable!()
    };
    let Pi(_, v, _, _) = imported.node(body) else {
        unreachable!()
    };
    let (prefix, domains) =
        imported.inferred_prefix_in(origin, [("N", n), ("V", v)].into_iter(), 64);
    assert_eq!(prefix, "{0 N : nat, 0 V : (vec N)}. ");
    assert_eq!(domains, ["nat", "(vec N)"]);
    Ok(())
}

#[test]
fn only_local_names_shorten_and_library_visibility_is_historical() -> Result<(), String> {
    use crate::lf_parse::Parser;
    let mut k = Kernel::new(100_000);
    let before = Some(("box", k.print_scope()));
    for name in ["other::x", "box::other::x", "@class::box::x", "boxcar::x"] {
        assert_eq!(local_name(name, before), name);
    }
    Parser::new("%use foundation")?.run(&mut k, false)?;
    let open = Some(("box", k.print_scope()));
    let eq = k.lookup("eq")?;
    k.close_libraries();
    assert_eq!(k.pretty_in(open, eq, &mut Vec::new(), 12), "eq");
    assert_eq!(k.pretty(eq, &mut Vec::new(), 12), "@foundation::eq");
    Ok(())
}
