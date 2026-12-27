//! Bounded, type-directed synthesis over a document's object declarations.
//! All candidates are ordinary LF syntax, checked by the same elaborator and
//! kernel as handwritten definitions. Failure is inconclusive.
use crate::decoder::Decoder;
use crate::elab::{Argument, Hypotheses, Premise, Premises};
use crate::lf::{Binder, BinderName, Id, Kernel, Node::*, Residual, SpineSet, INT, NAT, TYPE};
use crate::lf_parse::Candidates;
use crate::number::Pool;
use crate::usage::Qty;
use std::collections::HashSet;
use std::rc::Rc;
#[cfg(test)]
mod depth_tests;
mod driver;
mod literals;
pub(crate) use driver::Cache;
mod ports;
mod types;

pub struct Suggestion {
    pub term: Id,
    pub text: String,
}

// At top level limit=0 requires the empty residual. A premise can
// return outer resources, but must discharge every variable it binds.
#[derive(Clone, Default)]
struct Request {
    erased: bool,
    limit: usize,
    exact: Option<Residual>,
}
impl Request {
    fn grade(&self, q: Qty) -> Qty {
        if self.erased {
            Qty::Zero
        } else {
            q
        }
    }

    fn accepts(&self, rest: &Residual) -> bool {
        rest.only_before(self.limit) && self.exact.as_ref().is_none_or(|r| r == rest)
    }
}

fn label(k: &Kernel, names: &[String], mut t: Id) -> String {
    while let App(f, _) = k.node(t) {
        t = f;
    }
    match k.node(t) {
        Var(i) => names[names.len() - 1 - i].clone(),
        Const => k.spelling(t).unwrap().to_string(),
        Num(n) => k.pool().show(n),
        Proj(left, _) => if left { "fst" } else { "snd" }.to_string(),
        _ => String::new(),
    }
}

enum Evidence {
    Ready(&'static str, Id),
    Inject(bool, Id),
    Counter(Qty, Id, Id),
    Cases(usize, Id, Id),
    Unpack(usize, Id),
}
impl Evidence {
    fn label(&self) -> &'static str {
        match self {
            Self::Ready(name, _) => name,
            Self::Inject(true, _) => "inl",
            Self::Inject(false, _) => "inr",
            Self::Counter(..) => "counter",
            Self::Cases(..) => "cases",
            Self::Unpack(..) => "unpack",
        }
    }
}

// A head either exposes typed premises or must be applied before
// checking. Replace its arity by the checked terms before selection.
enum Candidate<T> {
    Rule(Plan),
    Inferred { head: Id, operands: T },
}

enum Coverage<'a> {
    None,
    Spines(usize),
    Rule(&'a Plan),
}

struct Applications {
    open: Option<types::Open>,
    short: Vec<Id>,
    resolve: Option<Id>,
}

type Choice = Candidate<Applications>;
type CandidateHead = Candidate<(Vec<Option<Id>>, Option<types::Open>)>;

impl Choice {
    fn head(&self) -> Id {
        match self {
            Self::Rule(plan) => plan.head,
            Self::Inferred { head, .. } => *head,
        }
    }
}

// A plan owns its residual and shares the uninstantiated telescope
// across alternatives. Both proof and witness routing advance this cursor.
#[derive(Clone)]
struct Plan {
    overlap: Option<Box<types::Overlap>>,
    head: Id,
    resolve: Option<Id>,
    needs: Rc<[Premise]>,
    next: usize,
    available: Vec<Qty>,
    depth: Option<usize>,
}

impl Plan {
    fn new(head: Id, needs: Vec<Premise>, available: Vec<Qty>, depth: Option<usize>) -> Self {
        Self {
            head,
            resolve: None,
            overlap: None,
            needs: needs.into(),
            next: 0,
            available,
            depth,
        }
    }

    fn current(&self) -> Option<Premise> {
        self.needs.get(self.next).copied()
    }

    // Earlier linear premises can leave resources for later ones. The
    // final one must satisfy the parent's own residual constraints.
    fn request(&self, grade: Qty, parent: &Request) -> Request {
        if grade != Qty::One {
            Request {
                erased: grade == Qty::Zero,
                ..Request::default()
            }
        } else if self.needs[self.next + 1..]
            .iter()
            .any(|p| p.grade == Qty::One)
        {
            Request {
                limit: self.available.len(),
                ..Request::default()
            }
        } else {
            parent.clone()
        }
    }
}

#[derive(Clone)]
struct Local {
    grade: Qty,
    domain: Id,
    name: BinderName,
}

// The same argument policy applies to ordinary and dependent premises.
// Erasure extends through fresh binders; unrestricted operands stay live.
fn argument_grades(q: Qty, available: &[Qty]) -> Vec<Qty> {
    available
        .iter()
        .map(|grade| match (q, *grade) {
            (Qty::Zero, _) => Qty::Many,
            (Qty::Many, Qty::One) => Qty::Zero,
            (_, g) => g,
        })
        .collect()
}

enum Intro {
    Lambda(Local, Id),
    Pair(Id, Id),
}

impl Intro {
    fn label(&self) -> &'static str {
        match self {
            Self::Lambda(..) => "lambda-intro",
            Self::Pair(..) => "pair-intro",
        }
    }
}

#[derive(Clone, Copy)]
struct Target(Id);

impl Target {
    fn probe(self, s: &mut Search<'_>, term: Id) -> Result<Option<Residual>, String> {
        self.probe_once(s, term, None)
    }

    fn probe_once(
        self,
        s: &mut Search<'_>,
        term: Id,
        seen: Option<&mut SpineSet>,
    ) -> Result<Option<Residual>, String> {
        self.observed(s, term, seen.map(crate::lf::Observation::Distinct))
    }
    fn observed(
        self,
        s: &mut Search<'_>,
        term: Id,
        seen: Option<crate::lf::Observation<'_>>,
    ) -> Result<Option<Residual>, String> {
        let Target(ty) = self;
        let Some((_, rest)) = s.k.probe_once(
            term,
            Some(ty),
            Hypotheses {
                domains: &s.domains,
                givens: &s.givens,
                written: Some(s.written),
            },
            (&s.grades, !s.request.erased),
            Some(s.source.scope),
            seen,
        )?
        else {
            return Ok(None);
        };
        Ok(s.request.accepts(&rest).then_some(rest))
    }
}

pub(crate) const DEFAULT_DEPTH: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Depth(usize);

impl Default for Depth {
    fn default() -> Self {
        Self(DEFAULT_DEPTH)
    }
}

impl Depth {
    // A declaration and an editor hole use the same grammar on each
    // retry. The decoder schedules when a deeper step may proceed.
    fn for_path(self, decoder: &Decoder) -> Self {
        if decoder.progressive {
            Self(crate::lf::MAX_CHECK_DEPTH)
        } else {
            self
        }
    }

    pub fn parse(text: &str) -> Result<Self, String> {
        let max = crate::lf::MAX_CHECK_DEPTH;
        text.parse::<usize>()
            .ok()
            .filter(|n| *n <= max && text.bytes().all(|c| c.is_ascii_digit()))
            .map(Self)
            .ok_or_else(|| format!("expected synthesis depth from 0 through {max}"))
    }
}

// Capture only terms already live at the goal boundary. A nested probe
// discards just its own newer nodes. These contexts are consumed before
// the enclosing matcher attempt or decoder trial can rewind its arena.
#[derive(Clone)]
struct Boundary {
    domains: Vec<Id>,
    givens: Vec<usize>,
    goal: Target,
    grades: Vec<Qty>,
    request: Request,
}

#[derive(Clone, Default)]
struct Limits {
    naturals: Option<Rc<[Id]>>,
    prior_literals: usize,
    site: Option<Id>,
    // Raw type choices carrying omitted parameters, and their checked
    // versions for substitution into the remaining premise domains.
    indices: std::collections::HashMap<Id, Id>,
    // Object proposals use raw syntax, including inner braces and
    // lambda binders. A checked type has its own surface printer.
    object_braces: HashSet<Id>,
    eliminators: Option<Rc<[Id]>>,
    resolution: bool,
    families: std::collections::HashMap<Id, bool>,
    support: Option<ports::Support>,
    preferred: Option<Id>,
    credit: ports::Credit,
    globals: ports::Globals,
    watch: bool,
    deeper: bool,
    boundary: Vec<Boundary>,
    overflow: bool,
}

struct Search<'a> {
    written: &'a mut HashSet<Id>,
    limits: Limits,
    address: Option<(&'a mut Decoder, &'a mut Pool)>,
    request: Request,
    k: &'a mut Kernel,
    source: Candidates<'a>,
    domains: Vec<Id>,
    givens: Vec<usize>,
    grades: Vec<Qty>,
    names: Vec<String>,
    trace: Option<String>,
    offers: Option<&'a mut crate::solver::Offers>,
    blocked: bool,
}

impl<'a> Search<'a> {
    fn new(k: &'a mut Kernel, source: Candidates<'a>, written: &'a mut HashSet<Id>) -> Self {
        Self {
            written,
            limits: Limits::default(),
            address: None,
            request: Request::default(),
            k,
            source,
            domains: Vec::new(),
            givens: Vec::new(),
            grades: Vec::new(),
            names: Vec::new(),
            blocked: false,
            trace: None,
            offers: None,
        }
    }
}

// Only fills in one forward traversal share this classification.
pub(crate) struct Root<'a> {
    pub preferred: Option<Id>,
    pub catalog: &'a mut crate::relational::Catalog,
}

// A path returns only an owned spelling. The decoder and its pool belong
// to the caller, so subsequent obligations subdivide the selected interval.
pub(crate) fn path(
    k: &mut Kernel,
    source: Candidates<'_>,
    (ty, site): (Id, Id),
    depth: Depth,
    d: &mut Decoder,
    p: &mut Pool,
    (root, cache, offers): (
        Option<Root<'_>>,
        Option<&mut Cache>,
        Option<&mut crate::solver::Offers>,
    ),
) -> Result<Option<String>, String> {
    let depth = depth.for_path(d);
    let mut cache = cache;
    if let Some((terms, state)) = cache.as_mut().and_then(|c| c.resume(k, d)) {
        return terms.with(k, |k| {
            trial(
                k,
                source,
                (ty, Some(site)),
                depth,
                d,
                p,
                (driver::Start::Resume(state), None, None),
            )
        });
    }
    trial(
        k,
        source,
        (ty, Some(site)),
        depth,
        d,
        p,
        (driver::Start::Cold(root, cache), None, offers),
    )
}

// One argument of a paid proof, without a new root, cache or budget.
// Its enclosing field fixes whether the term is erased.
pub(crate) fn callback(
    k: &mut Kernel,
    source: Candidates<'_>,
    ty: Id,
    grade: Qty,
    d: &mut Decoder,
    p: &mut Pool,
) -> Result<Option<String>, String> {
    trial(
        k,
        source,
        (ty, None),
        Depth::default(),
        d,
        p,
        (driver::Start::Cold(None, None), Some(grade), None),
    )
}

fn trial(
    k: &mut Kernel,
    source: Candidates<'_>,
    (ty, site): (Id, Option<Id>),
    depth: Depth,
    d: &mut Decoder,
    p: &mut Pool,
    (mut cache, field, offers): (
        driver::Start<'_>,
        Option<Qty>,
        Option<&mut crate::solver::Offers>,
    ),
) -> Result<Option<String>, String> {
    let census = d.census;
    let mut families = std::collections::HashMap::new();
    let (resolution, preferred) = match &mut cache {
        driver::Start::Resume(_) => (false, None),
        driver::Start::Cold(Some(root), _) => {
            // Only the reduced result family and the visible catalog
            // enter eligibility. Nested premises use this same key.
            let goal = k.whnf(ty)?;
            let resolution = if let Some(family) = k.rigid_head(goal) {
                let live = root.catalog.eligible(k, source, family)?;
                families.insert(family, live);
                live
            } else {
                false
            };
            (resolution, root.preferred)
        }
        driver::Start::Cold(None, _) => (crate::relational::eligible(k, source, ty)?, None),
    };
    let mut written = HashSet::new();
    let mut s = Search {
        limits: Limits {
            resolution,
            families,
            site,
            preferred,
            watch: field.is_some() || census || depth != Depth::default(),
            deeper: depth.0 > DEFAULT_DEPTH,
            credit: ports::Credit::new(k),
            ..Limits::default()
        },
        address: Some((d, p)),
        offers,
        ..Search::new(k, source, &mut written)
    };
    let live = field != Some(Qty::Zero);
    s.request.erased = !live;
    let Some(raw) = s.solve(ty, true, true, depth.0, cache)? else {
        let waiting = s
            .address
            .as_ref()
            .is_some_and(|(d, _)| d.pending != 0 || d.deferred);
        if !waiting && (s.blocked || s.truncated()?) {
            d.unresolved();
        }
        return Ok(None);
    };
    let term = s.elaborate(raw, ty)?;
    s.k.check_closed(term, ty, live)?;
    let text = s.display(raw)?;
    // A successful witness cannot certify that a blocked sibling
    // received an interval. A census also checks the depth boundary.
    if (census || field.is_some()) && (s.blocked || s.truncated()?) {
        d.unresolved();
        if census {
            return Ok(None);
        }
    }
    Ok(Some(text))
}

pub fn short_trace(k: &mut Kernel, source: Candidates<'_>, ty: Id) -> Result<String, String> {
    let mut written = HashSet::new();
    let mut s = Search::new(k, source, &mut written);
    s.trace = Some(String::new());
    let raw = s
        .solve(ty, true, false, 0, driver::Start::Cold(None, None))?
        .ok_or("no winner in short synthesis".to_string())?;
    let term = s.elaborate(raw, ty)?;
    s.k.check_closed(term, ty, true)?;
    Ok(s.trace.unwrap())
}

// Direct LF queries reuse exactly the synthesis inventory, scoped
// to the declarations active in the current query.
pub(super) fn query_naturals(k: &mut Kernel, source: Candidates<'_>) -> Result<Rc<[Id]>, String> {
    Search::new(k, source, &mut HashSet::new()).naturals()
}

// Draw only the missing type. The enclosing matcher owns substitution
// and the enclosing decoder owns every unvisited alternative.
pub(super) fn query_type(
    k: &mut Kernel,
    source: Candidates<'_>,
    locals: &[Id],
    remaining: &mut usize,
    d: &mut Decoder,
    pool: &mut Pool,
) -> Result<Option<Id>, String> {
    let mut written = HashSet::new();
    let mut search = Search::new(k, source, &mut written);
    search.address = Some((d, pool));
    search.request.erased = true;
    for (level, &dom) in locals.iter().enumerate() {
        search.k.tick()?;
        search.domains.push(dom);
        search.grades.push(Qty::Many);
        search
            .names
            .push(crate::relational::hypothesis(search.k, level)?);
    }
    let Some(raw) = search.type_choice(remaining, true)? else {
        return Ok(None);
    };
    Ok(Some(
        search.limits.indices.get(&raw).copied().unwrap_or(raw),
    ))
}

pub fn display(k: &mut Kernel, t: Id) -> Result<String, String> {
    display_written(k, t, &mut HashSet::new())
}
pub(super) fn display_written(
    k: &mut Kernel,
    t: Id,
    written: &mut HashSet<Id>,
) -> Result<String, String> {
    display_objects(k, t, written, HashSet::new())
}

pub(super) fn display_objects(
    k: &mut Kernel,
    t: Id,
    written: &mut HashSet<Id>,
    objects: HashSet<Id>,
) -> Result<String, String> {
    let scope = Default::default();
    let mut search = Search::new(
        k,
        Candidates {
            objects: &[],
            scope: &scope,
        },
        written,
    );
    search.limits.object_braces = objects;
    search.display(t)
}

impl Search<'_> {
    fn defer(&mut self, next: Option<usize>) -> bool {
        next.is_some_and(|n| self.address.as_mut().is_some_and(|(d, _)| d.defer(n)))
    }

    fn ordinary(&self) -> bool {
        self.address.as_ref().is_some_and(|(d, _)| d.ordinary())
    }

    fn boundary(&mut self, target: Target) {
        if !self.limits.watch {
            return;
        }
        if self.limits.boundary.len() >= crate::lf::MAX_CHECK_DEPTH {
            self.limits.overflow = true;
            return;
        }
        self.limits.boundary.push(Boundary {
            domains: self.domains.clone(),
            givens: self.givens.clone(),
            goal: target,
            grades: self.grades.clone(),
            request: self.request.clone(),
        });
    }

    // Match only after a miss, so a successful first pass still costs
    // the original amount. An omitted boundary cannot establish failure.
    fn truncated(mut self) -> Result<bool, String> {
        if self.limits.overflow {
            return Ok(true);
        }
        let checks = std::mem::take(&mut self.limits.boundary);
        for Boundary {
            domains,
            givens,
            goal,
            grades,
            request,
        } in checks
        {
            self.k.tick()?;
            self.domains = domains;
            self.givens = givens;
            self.grades = grades;
            self.request = request;
            let mut atoms = Self::values(self.k, &self.grades, self.source.objects);
            self.projections(&mut atoms)?;
            let mut rules = Vec::new();
            self.backward_evidence(goal.0, &mut rules)?;
            if !rules.is_empty() {
                return Ok(true);
            }
            if self
                .plans(goal, &atoms, 1, false, false)?
                .0
                .iter()
                .any(|choice| match choice {
                    Candidate::Rule(plan) => plan.depth.is_some(),
                    Candidate::Inferred { .. } => true,
                })
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn probe(
        &mut self,
        raw: Id,
        expected: Option<Id>,
        grades: Option<&[Qty]>,
        live: bool,
    ) -> Result<Option<(Id, Residual)>, String> {
        self.k.probe_in(
            raw,
            expected,
            Hypotheses {
                domains: &self.domains,
                givens: &self.givens,
                written: Some(self.written),
            },
            grades.unwrap_or(&self.grades),
            live,
            Some(self.source.scope),
        )
    }

    fn elaborate(&mut self, raw: Id, expected: Id) -> Result<Id, String> {
        crate::elab::candidate(
            self.k,
            raw,
            Some(expected),
            Hypotheses {
                domains: &self.domains,
                givens: &self.givens,
                written: Some(self.written),
            },
            Some(self.source.scope),
        )
    }

    fn display(&mut self, t: Id) -> Result<String, String> {
        // A nested application can be much wider than its backward
        // height. Keep punctuation and binder scope on the same stack.
        enum Part {
            Term(Id),
            Explicit(Id),
            Text(&'static str),
            Leave(usize),
        }
        use Part::{Leave, Term, Text};
        let base = self.names.len();
        let mut out = String::new();
        let mut pending = vec![Term(t)];
        while let Some(part) = pending.pop() {
            match part {
                Text(text) => out.push_str(text),
                Part::Explicit(ty) if self.limits.indices.contains_key(&ty) => out.push_str(
                    &self
                        .k
                        .pretty_surface_type(ty, &mut self.names, crate::lf::MAX_CHECK_DEPTH),
                ),
                Part::Explicit(ty) => out.push_str(&self.k.pretty(
                    ty,
                    &mut self.names,
                    crate::lf::MAX_CHECK_DEPTH,
                )),
                Leave(level) => self.names.truncate(level),
                Term(t) => match self.k.node(t) {
                    Lam(..) => {
                        let start = self.names.len();
                        let mut body = t;
                        let mut written = false;
                        while let Lam(i, b) = self.k.node(body) {
                            let BinderName::Named(hint) = self.k.binder(i) else {
                                // Keep the lexical slot while eliding its binder.
                                self.names.push(String::new());
                                body = b;
                                continue;
                            };
                            written = true;
                            // Moving a witness under fresh evidence binders can
                            // bring independently chosen names into scope.
                            let name = self.fresh(hint);
                            out.push_str(&name);
                            out.push(' ');
                            self.names.push(name);
                            body = b;
                        }
                        if written {
                            out.push_str("=> ");
                        }
                        pending.extend([Leave(start), Term(body)]);
                    }
                    App(f, x) if self.limits.object_braces.contains(&t) => {
                        pending.extend([Text("}"), Term(x), Text(" {"), Term(f)]);
                    }
                    App(f, x) if self.written.contains(&t) => {
                        pending.extend([Text("}"), Part::Explicit(x), Text(" {"), Term(f)]);
                    }
                    App(f, x) => {
                        if matches!(self.k.node(x), App(..) | Lam(..)) {
                            pending.extend([Text(")"), Term(x), Text(" ("), Term(f)]);
                        } else {
                            pending.extend([Term(x), Text(" "), Term(f)]);
                        }
                    }
                    Proj(left, x) | Inj(left, x) => {
                        out.push_str(match (self.k.node(t), left) {
                            (Proj(..), true) => "fst (",
                            (Proj(..), false) => "snd (",
                            (_, true) => "inl (",
                            (_, false) => "inr (",
                        });
                        pending.extend([Text(")"), Term(x)]);
                    }
                    Decide => out.push_str("decide"),
                    Cut(a, b) | Unpack(a, b) | Counter(a, b) => {
                        out.push_str(match self.k.node(t) {
                            Cut(..) => "cut (",
                            Unpack(..) => "unpack (",
                            _ => "counter (",
                        });
                        pending.extend([Text(")"), Term(b), Text(") ("), Term(a)]);
                    }
                    Cases(s, l, r) => {
                        out.push_str("cases (");
                        pending.extend([
                            Text(")"),
                            Term(r),
                            Text(") ("),
                            Term(l),
                            Text(") ("),
                            Term(s),
                        ]);
                    }
                    Pair(a, b) => {
                        out.push('<');
                        pending.extend([Text(">"), Term(b), Text(", "), Term(a)]);
                    }
                    Var(i) => out.push_str(&self.names[self.names.len() - 1 - i]),
                    Integer(n) if n.same(crate::number::zero()) => out.push_str("-0"),
                    Num(_) | Integer(_) | Const | Type => out.push_str(&self.k.render(t, 1)),
                    Pi(..) | Not(..) | With(..) => {
                        // A fixed explicit operand can itself be a type,
                        // including one exposed by reducing an alias.
                        out.push('(');
                        out.push_str(&self.k.pretty(
                            t,
                            &mut self.names,
                            crate::lf::MAX_CHECK_DEPTH,
                        ));
                        out.push(')');
                    }
                    _ => {
                        self.names.truncate(base);
                        return Err("unsupported synthesis output form".to_string());
                    }
                },
            }
        }
        Ok(out)
    }
    fn fresh(&self, hint: &str) -> String {
        let mut name = hint.to_string();
        while self.names.contains(&name) || self.k.lookup(&name).is_ok() {
            name.push('\'');
        }
        name
    }
    fn introduction(&self, goal: Id) -> Option<Intro> {
        match self.k.node(goal) {
            Pi(grade, domain, body, binder) => {
                let hint = match binder {
                    Binder::Named(i) => self.k.binder_name(i),
                    _ => "x",
                };
                let local = Local {
                    grade,
                    domain,
                    name: if self.k.constraint_binder(grade, domain, binder) {
                        BinderName::Evidence
                    } else {
                        BinderName::Named(self.fresh(hint))
                    },
                };
                Some(Intro::Lambda(local, body))
            }
            With(left, right) => Some(Intro::Pair(left, right)),
            _ => None,
        }
    }

    fn enter(&mut self, local: &Local) {
        if matches!(local.name, BinderName::Evidence) {
            self.givens.push(self.domains.len());
        }
        self.domains.push(local.domain);
        self.grades.push(if self.request.erased {
            Qty::Many
        } else {
            local.grade
        });
        self.names.push(local.name.hint().to_owned());
    }

    fn leave(&mut self, depth: usize) {
        while self.givens.last().is_some_and(|&i| i >= depth) {
            self.givens.pop();
        }
        self.domains.truncate(depth);
        self.grades.truncate(depth);
        self.names.truncate(depth);
    }

    fn values(k: &mut Kernel, grades: &[Qty], objects: &[Id]) -> Vec<Id> {
        let mut atoms = Vec::new();
        for (j, &q) in grades.iter().rev().enumerate() {
            if q != Qty::Zero {
                atoms.push(k.push(Var(j)));
            }
        }
        atoms.extend_from_slice(objects);
        atoms
    }
    // Reuse natural operands of checked facts already in this lexical
    // prefix. Keep original declaration and operand order, independent
    // of the address being drawn. IDs stay in the current search only.
    fn naturals(&mut self) -> Result<Rc<[Id]>, String> {
        if let Some(ready) = &self.limits.naturals {
            return Ok(ready.clone());
        }
        let mut unique = HashSet::new();
        let mut values = Vec::new();
        let mut found = Vec::new();
        let mut pending = Vec::new();
        // An unsupported operand invalidates a whole prior fact. At
        // this site only follow written applications and products.
        let mut collect = |k: &mut Kernel, ty, site, values: &mut Vec<Id>| -> Result<(), String> {
            found.clear();
            pending.clear();
            let mut seen = HashSet::new();
            pending.push(ty);
            while let Some(id) = pending.pop() {
                k.tick()?;
                if !seen.insert(id) {
                    continue;
                }
                match k.node(id) {
                    App(f, x) => pending.extend([x, f]),
                    Pi(_, dom, body, _) if site => pending.extend([body, dom]),
                    Num(n) if !site || k.pool().fits_bits(n, 256) => found.push((n, id)),
                    _ if site => (),
                    Const if self.source.visible_name(k, id) => (),
                    Integer(_) => (),
                    _ => return Ok(()),
                }
            }
            for (n, id) in found.drain(..) {
                k.tick()?;
                if unique.insert(n) {
                    values.push(id);
                }
            }
            Ok(())
        };
        for &object in self.source.objects {
            self.k.tick()?;
            let ty = self.k.constant_type(object);
            if matches!(self.k.node(ty), App(..)) && self.source.visible_name(self.k, object) {
                collect(self.k, ty, false, &mut values)?;
            }
        }
        self.limits.prior_literals = values.len();
        if let Some(site) = self.limits.site {
            collect(self.k, site, true, &mut values)?;
        }
        let ready: Rc<[Id]> = values.into();
        self.limits.naturals = Some(ready.clone());
        Ok(ready)
    }

    // Projection paths are neutral heads. The checker charges the
    // original hypothesis when one is selected. Introducing alternatives
    // can reuse that hypothesis in each arm with the same residual.
    fn projections(&mut self, atoms: &mut Vec<Id>) -> Result<(), String> {
        let mut pending = Vec::new();
        for &t in atoms.iter() {
            let ty = match self.k.node(t) {
                Var(i) => self.domains[self.domains.len() - 1 - i],
                Const => self.k.constant_type(t),
                _ => continue,
            };
            pending.push((t, ty));
        }
        let mut i = 0;
        while i < pending.len() {
            let (t, ty) = pending[i];
            i += 1;
            // A projection can expose a pair after insertion of erased
            // parameters and class evidence. Inspect only the shape.
            // Replay will infer those arguments on the original head.
            let mut wh = self.k.whnf(ty)?;
            while let Pi(_, _, body, Binder::Implicit) = self.k.node(wh) {
                wh = self.k.whnf(body)?;
            }
            if let With(l, r) = self.k.node(wh) {
                for (side, part) in [(true, l), (false, r)] {
                    let v = self.k.push(Proj(side, t));
                    atoms.push(v);
                    pending.push((v, part));
                }
            }
        }
        Ok(())
    }
    // Try neutral terms by increasing application count. The linear checker
    // prunes candidates before they can be used to fill another goal.
    // The trace is opt-in. Both modes test exactly the same terms in
    // the same order. Zero means that an argument position is absent.
    fn attempt(
        &mut self,
        t: Id,
        goal: Id,
        head: usize,
        x: usize,
        y: usize,
    ) -> Result<bool, String> {
        let ok = Target(goal).probe(self, t)?.is_some();
        if let Some(log) = &mut self.trace {
            log.push_str(&format!("{} {} {} {}\n", head + 1, x, y, usize::from(ok)));
        }
        Ok(ok)
    }
    // An omitted dictionary for C a constrains the type variable a.
    // Only record a direct reference, with no unfolding or inference.
    fn carrier_var(&self, dom: Id) -> Option<usize> {
        let App(class, a) = self.k.node(dom) else {
            return None;
        };
        let Var(i) = self.k.node(a) else {
            return None;
        };
        self.k.class_methods(class).map(|_| i)
    }

    // Rigid result heads survive weakening and substitution. A function
    // cannot have such a head, and its domain is invariant (including
    // for nat and int, since widening applies to values).
    fn mismatch(&self, left: Id, right: Id) -> bool {
        match (self.k.rigid_head(left), self.k.rigid_head(right)) {
            (Some(x), Some(y)) => x != y,
            (Some(_), None) => matches!(self.k.node(right), Pi(..)),
            (None, Some(_)) => matches!(self.k.node(left), Pi(..)),
            _ => false,
        }
    }

    fn product_fits(&mut self, mut ty: Id, mut goal: Id) -> Result<bool, String> {
        while let (Pi(q, a, body, _), Pi(r, b, tail, _)) = (self.k.node(ty), self.k.node(goal)) {
            self.k.tick()?;
            if q != r || self.mismatch(a, b) {
                return Ok(false);
            }
            ty = body;
            goal = tail;
        }
        Ok(!self.mismatch(ty, goal))
    }

    fn atom_type(&self, head: Id) -> Option<Id> {
        match self.k.node(head) {
            Var(i) => Some(self.domains[self.domains.len() - 1 - i]),
            Const => Some(self.k.constant_type(head)),
            Num(_) => Some(NAT),
            _ => None,
        }
    }

    // Discard impossible short spines before enumerating their arguments.
    // Unfold aliases while tracking a dictionary's carrier. Without this
    // constraint a class method could appear to take every possible
    // argument tuple at a stuck predicate in a later premise.
    fn possible(&mut self, head: Id, mut arity: usize, goal: Id) -> Result<bool, String> {
        let Some(mut ty) = self.atom_type(head) else {
            return Ok(true);
        };
        let want = self.k.node(goal);
        let mut depth = 0usize;
        // Track one carrier by binder level. Forgetting an earlier
        // constraint only sends more tuples to the full probe.
        let mut carrier = None;
        loop {
            ty = self.k.whnf(ty)?;
            match self.k.node(ty) {
                Pi(q, dom, b, Binder::Implicit)
                    if arity != 0 || !matches!(want, Pi(_, _, _, Binder::Implicit)) =>
                {
                    // Once all written arguments are consumed, the expected
                    // product can reserve this implicit slot. Visibility of
                    // an ordinary binder need not match for LF conversion.
                    // Let the full probe decide insertion and dictionaries.
                    if arity == 0 && matches!(want, Pi(..)) && self.product_fits(ty, goal)? {
                        return Ok(true);
                    }
                    if q == Qty::Many {
                        if let Some(i) = self.carrier_var(dom) {
                            carrier = depth.checked_sub(i);
                        }
                    }
                    ty = b;
                }
                Pi(_, _, b, _) if arity > 0 => {
                    arity -= 1;
                    ty = b;
                }
                Pi(..) => {
                    return if matches!(want, Pi(..)) {
                        self.product_fits(ty, goal)
                    } else {
                        Ok(false)
                    }
                }
                Var(i) if i < depth && carrier == Some(depth - i) => {
                    // A resolved implicit dictionary requires a named
                    // carrier or a local type parameter. Neither can
                    // accept an argument or expose an additive offer.
                    return Ok(arity == 0
                        && match want {
                            Pi(..) | With(..) => false,
                            Var(_) => !self.givens.is_empty(),
                            App(f, _) => !matches!(self.k.node(f), Var(_)),
                            _ => true,
                        });
                }
                Var(i) if i >= depth => {
                    // This result refers to an outer parameter, not to
                    // one of the operands. Rebase the declaration before
                    // comparing two rigid locals. Keep open goals.
                    let outer = match self.k.node(head) {
                        Var(j) => j + 1,
                        _ => 0,
                    };
                    return Ok(arity == 0
                        && (!self.k.fixed_under(goal, self.domains.len())
                            || matches!(want, Var(j) if j == i - depth + outer)));
                }
                App(f, _) if matches!(self.k.node(f), Var(i) if i >= depth) => {
                    return Ok(arity == 0);
                }
                _ => {
                    let Some(c) = self.k.rigid_head(ty) else {
                        return Ok(true);
                    };
                    return Ok(arity == 0
                        && !matches!(want, Pi(..))
                        && self
                            .k
                            .rigid_head(goal)
                            .is_none_or(|d| d == c || (c == NAT && d == INT)));
                }
            }
            depth += 1;
        }
    }
    // Stream short applications in the same order for both searches.
    // Each visit probes the actual term before the next tuple is built.
    fn spines(
        &mut self,
        head: Id,
        size: usize,
        [first, second]: [&[Id]; 2],
        mut visit: impl FnMut(&mut Self, Id, usize, usize) -> Result<bool, String>,
    ) -> Result<Option<Id>, String> {
        if size == 0 {
            return Ok(visit(self, head, 0, 0)?.then_some(head));
        }
        for (i, &x) in first.iter().enumerate() {
            let f = self.k.push(App(head, x));
            if size == 1 {
                if visit(self, f, i + 1, 0)? {
                    return Ok(Some(f));
                }
            } else {
                for (j, &y) in second.iter().enumerate() {
                    let t = self.k.push(App(f, y));
                    if visit(self, t, i + 1, j + 1)? {
                        return Ok(Some(t));
                    }
                }
            }
        }
        Ok(None)
    }
    fn short(&mut self, goal: Id, atoms: &[Id]) -> Result<Option<Id>, String> {
        // The AIR trace is a separate deterministic certificate of the
        // first successful short probe. Every trial must be retained.
        for size in 0..=2 {
            for (h, &head) in atoms.iter().enumerate() {
                if let Some(first) = self.spines(head, size, [atoms, atoms], |s, t, x, y| {
                    s.attempt(t, goal, h, x, y)
                })? {
                    return Ok(Some(first));
                }
            }
        }
        Ok(None)
    }
    // Choose the rule first, then its premises. A forced rule consumes
    // no bits. An ordinary proof may also offer evidence constructors.
    fn select(
        &mut self,
        plans: &[Choice],
        evidence: &[Evidence],
        intro: Option<&Intro>,
        mut extra: Option<&mut crate::solver::Offers>,
        tail: bool,
    ) -> Option<usize> {
        let prior = plans.len() + evidence.len() + usize::from(intro.is_some());
        let fixed = prior + extra.as_ref().map_or(0, |x| x.len());
        let count = fixed + usize::from(tail);
        if count == 0 {
            return None;
        }
        let (decoder, pool) = self.address.as_mut()?;
        // Bias an ordinary fresh draw toward introduction over recursion.
        // Child indices and the intervals used for replay never change.
        if decoder.ordinary()
            && intro.is_some()
            && matches!(plans.first(), Some(Candidate::Rule(plan)) if plan.current().is_some())
        {
            decoder.prefer(count - 1);
        }
        // Prefer structural evidence over another recursive application.
        // Direct witnesses and all siblings retain their original ranges.
        if decoder.progressive
            && !evidence.is_empty()
            && !matches!(plans.first(),Some(Candidate::Rule(p)) if p.current().is_none() && p.resolve.is_none())
        {
            decoder.prefer(plans.len());
        }
        decoder.split(self.k, count);
        decoder.select(count, pool, |i, _| {
            if tail && i == fixed {
                return String::new();
            }
            if i >= prior {
                return extra.as_mut().unwrap().label(i - prior);
            }
            if let Some(plan) = plans.get(i) {
                return label(self.k, &self.names, plan.head());
            }
            if let Some(rule) = evidence.get(i - plans.len()) {
                return rule.label().to_string();
            }
            intro.unwrap().label().to_string()
        })
    }

    // The rule already determines one head interval. Probe its short
    // alternatives only after it wins the head choice, then divide that
    // interval between the plan and the checked extra applications.
    fn dispatch(&mut self, choice: Choice, goal: Id, atoms: &[Id]) -> Result<Option<Plan>, String> {
        if let Candidate::Rule(plan) = &choice {
            if let Some(depth) = plan
                .depth
                .filter(|_| !matches!(self.k.node(plan.head), App(..)))
            {
                let short = self.short_choice(
                    plan.head,
                    atoms,
                    goal,
                    &mut SpineSet::default(),
                    depth + 1,
                    Coverage::Rule(plan),
                )?;
                if !short.is_empty() {
                    let (decoder, pool) = self.address.as_mut().unwrap();
                    let Some(i) = decoder.lf_uniform(self.k, 1 + short.len(), pool) else {
                        return Ok(None);
                    };
                    if i != 0 {
                        return Ok(Some(Plan::new(short[i - 1], Vec::new(), Vec::new(), None)));
                    }
                }
            }
        }
        self.pick(choice, Target(goal))
    }

    // A polymorphic return can always match the goal again. If another
    // producer declares that very family, try it before instantiating
    // the flexible head. This is a hint for an unprovided suffix only.
    fn prefer_rigid(&mut self, goal: Id, choices: &[Choice]) -> Result<(), String> {
        let Some(family) = self.k.rigid_head(goal) else {
            return Ok(());
        };
        // An indexed prefix has already established the family and its
        // input. Try it before a rule still awaiting its first operand.
        if choices.first().is_some_and(|choice| match choice {
            Choice::Inferred { operands, .. } => operands.short.is_empty(),
            Choice::Rule(plan) => {
                plan.current().is_some() && !matches!(self.k.node(plan.head), App(..))
            }
        }) {
            for (i, choice) in choices.iter().enumerate().skip(1) {
                self.k.tick()?;
                if matches!(choice,Choice::Rule(p) if matches!(self.k.node(p.head),App(..))) {
                    self.address.as_mut().unwrap().0.prefer(i);
                    return Ok(());
                }
            }
        }
        for (i, choice) in choices.iter().enumerate() {
            let Candidate::Rule(plan) = choice else {
                if i == 0 {
                    return Ok(());
                } else {
                    continue;
                }
            };
            if plan.current().is_none() {
                return Ok(());
            }
            let Some(mut ty) = self.atom_type(plan.head) else {
                return Ok(());
            };
            let mut depth = 0;
            while let Pi(_, _, body, _) = self.k.node(ty) {
                self.k.tick()?;
                ty = body;
                depth += 1;
            }
            if i == 0 && !matches!(self.k.node(ty),Var(j) if j<depth) {
                break;
            }
            if self.k.rigid_head(ty) == Some(family) {
                self.address.as_mut().unwrap().0.prefer(i);
                break;
            }
        }
        Ok(())
    }

    // The head has already paid its weight. A singleton is forced.
    fn pick(&mut self, choice: Choice, target: Target) -> Result<Option<Plan>, String> {
        Ok(match choice {
            Candidate::Rule(plan) => Some(plan),
            Candidate::Inferred { head, operands } => {
                let (decoder, pool) = self.address.as_mut().unwrap();
                let count = operands.short.len()
                    + usize::from(operands.resolve.is_some())
                    + usize::from(operands.open.is_some());
                let Some(i) = decoder.lf_uniform(self.k, count, pool) else {
                    return Ok(None);
                };
                if let Some(&raw) = operands.short.get(i) {
                    Some(Plan::new(raw, Vec::new(), Vec::new(), None))
                } else if i == operands.short.len() && operands.resolve.is_some() {
                    let mut plan = Plan::new(head, Vec::new(), Vec::new(), None);
                    plan.resolve = operands.resolve;
                    Some(plan)
                } else {
                    return self.specialize(head, operands.open.unwrap(), operands.short, target);
                }
            }
        })
    }

    // Forced arguments never introduce decoder choices. Only a live
    // linear argument changes the residual before the next premise.
    fn fixed(&mut self, plan: &mut Plan, live: bool) -> Result<bool, String> {
        while let Some(Premise {
            grade,
            domain,
            argument: Argument::Fixed(arg) | Argument::Prefix(arg) | Argument::Supplied(arg),
        }) = plan.current()
        {
            self.k.tick()?;
            // A fixed value can still lack a visible spelling. Leave it
            // to witness enumeration. The complete application must check
            // against the original goal, including any fixed arguments.
            let position = plan.needs[plan.next].argument;
            let braced = matches!(position, Argument::Prefix(_) | Argument::Supplied(_));
            if !self.source.visible(self.k, arg)? {
                self.blocked = true;
                if braced {
                    return Ok(false);
                }
                break;
            }
            if live && grade == Qty::One {
                let Some((_, rest)) = self.probe(arg, Some(domain), Some(&plan.available), true)?
                else {
                    return Ok(false);
                };
                rest.restrict(&mut plan.available);
            }
            plan.head = self.k.push(App(plan.head, arg));
            if braced {
                if matches!(position, Argument::Prefix(_)) {
                    crate::relational::mark_inferred(self.k, arg, self.written)?;
                }
                self.written.insert(plan.head);
                if domain != TYPE {
                    self.limits.object_braces.insert(plan.head);
                }
            }
            plan.next += 1;
        }
        Ok(true)
    }

    // Enter one checked premise. Both ordinary routing and observable
    // witnesses substitute at the original lexical depth.
    fn supply(&mut self, plan: &mut Plan, arg: Id, rest: &Residual) -> Result<(), String> {
        let need = plan.needs[plan.next];
        if need.grade == Qty::One {
            rest.restrict(&mut plan.available);
        }
        plan.next += 1;
        if let Argument::Choose(marker) = need.argument {
            let witness = self.elaborate(arg, need.domain)?;
            let tail = crate::elab::instantiate(
                self.k,
                &self.domains,
                marker,
                witness,
                &plan.needs[plan.next..],
            )?;
            plan.needs = tail.into();
            plan.next = 0;
        }
        plan.head = self.k.push(App(plan.head, arg));
        if matches!(need.argument, Argument::Braced) {
            self.written.insert(plan.head);
            self.limits.object_braces.insert(plan.head);
        }
        Ok(())
    }

    // Evidence rules operate on positive proof objects. A failed proof
    // search never supplies the negative evidence needed by a cut.
    fn evidence(&mut self, goal: Id, atoms: &[Id], depth: usize) -> Result<Vec<Evidence>, String> {
        let mut rules = Vec::new();
        if matches!(self.k.node(goal), App(..) | Not(..) | With(..)) {
            let t = self.k.push(Decide);
            if Target(goal).probe(self, t)?.is_some() {
                rules.push(Evidence::Ready("decide", t));
            }
        }
        if goal == self.k.void() {
            let mut cut = |s: &mut Self, x, y| -> Result<(), String> {
                let t = s.k.push(Cut(x, y));
                if Target(goal).probe(s, t)?.is_some() {
                    rules.push(Evidence::Ready("cut", t));
                }
                Ok(())
            };
            for &x in atoms {
                for &y in atoms {
                    cut(self, x, y)?;
                }
            }
            // A literal can only meet a negative premise. Leave the
            // orientation and any widening to the usual whole-term probe.
            for &x in atoms {
                if self
                    .atom_type(x)
                    .is_some_and(|ty| self.k.rigid_head(ty).is_some())
                {
                    continue;
                }
                for &n in self.naturals()?.iter().take(self.limits.prior_literals) {
                    cut(self, x, n)?;
                    cut(self, n, x)?;
                }
            }
        }
        if depth != 0 {
            self.backward_evidence(goal, &mut rules)?;
        }
        Ok(rules)
    }

    fn backward_evidence(&mut self, goal: Id, rules: &mut Vec<Evidence>) -> Result<(), String> {
        if let Not(a) = self.k.node(goal) {
            let v = self.k.whnf(a)?;
            match self.k.node(v) {
                With(l, r) => {
                    rules.push(Evidence::Inject(true, self.k.push(Not(l))));
                    rules.push(Evidence::Inject(false, self.k.push(Not(r))));
                }
                Pi(q, dom, cod, _) => rules.push(Evidence::Counter(q, dom, cod)),
                _ => (),
            }
        }
        for i in 0..self.domains.len() {
            if self.grades[i] == Qty::Zero || !self.request.erased && self.grades[i] != Qty::One {
                continue;
            }
            let ty = self.k.whnf(self.domains[i])?;
            if let Not(a) = self.k.node(ty) {
                let v = self.k.whnf(a)?;
                if let With(l, r) = self.k.node(v) {
                    let by = self.domains.len() - i;
                    let l = self.k.weaken(l, by)?;
                    let r = self.k.weaken(r, by)?;
                    let left = self.k.push(Not(l));
                    let right = self.k.push(Not(r));
                    rules.push(Evidence::Cases(i, left, right));
                } else if matches!(self.k.node(v), Pi(..)) {
                    let ty = self.k.weaken(ty, self.domains.len() - i)?;
                    let handler = self.k.unpack_handler(ty, goal)?;
                    rules.push(Evidence::Unpack(i, handler));
                }
            }
        }
        Ok(())
    }

    // A rigid result head cannot change when earlier arguments become
    // known. Retain projections, flexible results and numeric widening.
    fn operands<'b>(
        &mut self,
        atoms: &'b [Id],
        expected: Option<Id>,
    ) -> Result<std::borrow::Cow<'b, [Id]>, String> {
        let Some(want) = expected else {
            let nums = self.naturals()?;
            if nums.is_empty() {
                return Ok(atoms.into());
            }
            self.k.charge(nums.len() + atoms.len());
            self.k.check_budget()?;
            return Ok([atoms, &nums].concat().into());
        };
        let mut out = Vec::new();
        for &atom in atoms {
            self.k.tick()?;
            let mut ty = match self.k.node(atom) {
                Var(i) => self.domains[self.domains.len() - 1 - i],
                Const => self.k.constant_type(atom),
                _ => {
                    out.push(atom);
                    continue;
                }
            };
            loop {
                ty = self.k.whnf(ty)?;
                match self.k.node(ty) {
                    Pi(_, _, body, Binder::Implicit) => ty = body,
                    _ => break,
                }
            }
            if !matches!(self.k.node(ty), Pi(..))
                && self
                    .k
                    .rigid_head(ty)
                    .is_none_or(|got| got == want || got == NAT && want == INT)
            {
                out.push(atom);
            }
        }
        if matches!(want, NAT | INT) {
            let nums = self.naturals()?;
            self.k.charge(nums.len());
            self.k.check_budget()?;
            out.extend_from_slice(&nums);
        }
        Ok(out.into())
    }

    fn checked_spines(
        &mut self,
        target: Target,
        head: Id,
        atoms: &[Id],
        operands: &[Option<Id>],
        seen: &mut SpineSet,
    ) -> Result<(Vec<Id>, bool), String> {
        let mut terms = Vec::new();
        let Some(&first) = operands.first() else {
            return Ok((terms, false));
        };
        // Visit each candidate tuple once. A successful extra tuple
        // can never compensate for a rejected or ambiguous one.
        let mut complete = true;
        let first = self.operands(atoms, first)?;
        if !first.is_empty() {
            let second = if operands.len() > 1 {
                self.operands(atoms, operands[1])?
            } else {
                std::borrow::Cow::Borrowed(&[][..])
            };
            self.spines(head, operands.len(), [&first, &second], |s, t, _, _| {
                s.k.tick()?;
                if target.probe_once(s, t, Some(seen))?.is_some() {
                    terms.push(t);
                } else {
                    complete = false;
                }
                Ok(false)
            })?;
        }
        Ok((terms, complete))
    }

    // A short spine can expose a different argument list from the
    // telescope obtained by matching the conclusion. Check the actual
    // operands when a hidden or dependent binder controls their types.
    fn covered(&mut self, plan: &Plan, goal: Id, term: Id, args: &[Id]) -> Result<bool, String> {
        if plan.needs.len() != args.len() {
            return Ok(false);
        }
        let mut p = plan.clone();
        let mut used = 0;
        let mut fixed = false;
        while let Some(need) = p.current() {
            if matches!(
                need.argument,
                Argument::Fixed(_) | Argument::Prefix(_) | Argument::Supplied(_)
            ) {
                let start = p.next;
                if !self.fixed(&mut p, !self.request.erased)? {
                    return Ok(false);
                }
                if p.next > start {
                    used += p.next - start;
                    fixed = true;
                    continue;
                }
            }
            let arg = args[used];
            used += 1;
            let grade = self.request.grade(need.grade);
            let rest = self.atomic(&p, p.next, arg)?;
            let request = p.request(grade, &self.request);
            let Some(rest) = rest.filter(|r| request.accepts(r)) else {
                return Ok(false);
            };
            self.supply(&mut p, arg, &rest)?;
        }
        if !fixed {
            return Ok(true);
        }
        let mut pair = SpineSet::checked(self.source.scope);
        let target = Target(goal);
        if target.probe_once(self, p.head, Some(&mut pair))?.is_none() {
            return Ok(false);
        }
        Ok(target.probe_once(self, term, Some(&mut pair))?.is_none())
    }

    // An independent position already accepts this atom under its
    // declared type. Whole-spine success supplies the usage condition.
    fn atomic(&mut self, plan: &Plan, index: usize, arg: Id) -> Result<Option<Residual>, String> {
        let need = plan.needs[index];
        let grade = self.request.grade(need.grade);
        let local = argument_grades(grade, &plan.available);
        let ty = if need.domain == self.k.void() {
            need.domain
        } else {
            self.k.whnf(need.domain)?
        };
        if ty != self.k.void() && !self.possible(arg, 0, ty)? {
            return Ok(None);
        }
        let live = grade != Qty::Zero;
        let rest = self.probe(arg, Some(ty), Some(&local), live)?;
        if ty == need.domain || rest.is_none() {
            return Ok(rest.map(|(_, r)| r));
        }
        // The full driver checks the original domain again at return.
        Ok(self
            .probe(arg, Some(need.domain), Some(&local), live)?
            .map(|(_, r)| r))
    }

    // A flexible result can accept another argument, unless the first
    // operand already fixes that result to a rigid nonfunction. Follow
    // only direct binder occurrences in an injective family. A computed
    // type, hidden argument of the operand or projection keeps the trial.
    fn rigid_prefix(&mut self, head: Id, arg: Id) -> Result<bool, String> {
        let (Some(mut ty), Some(mut actual)) = (self.atom_type(head), self.atom_type(arg)) else {
            return Ok(false);
        };
        while let Pi(_, _, body, Binder::Implicit) = self.k.node(ty) {
            self.k.tick()?;
            ty = body;
        }
        let Pi(_, mut dom, body, _) = self.k.node(ty) else {
            return Ok(false);
        };
        let Var(i) = self.k.node(body) else {
            return Ok(false);
        };
        let Some(index) = i.checked_sub(1) else {
            return Ok(false);
        };
        let Some(family) = self.k.rigid_head(actual) else {
            return Ok(false);
        };
        if self.k.node(dom) == Var(index) {
            return Ok(true);
        }
        if self.k.rigid_head(dom) != Some(family) {
            return Ok(false);
        }
        while let (App(f, x), App(g, y)) = (self.k.node(dom), self.k.node(actual)) {
            self.k.tick()?;
            if self.k.node(x) == Var(index) && self.k.rigid_head(y).is_some() {
                return Ok(true);
            }
            dom = f;
            actual = g;
        }
        Ok(false)
    }

    // Independent explicit arrows already offer every atomic argument.
    fn independent(&self, head: Id, size: usize) -> bool {
        let Some(mut ty) = self.atom_type(head) else {
            return false;
        };
        for _ in 0..size {
            match self.k.node(ty) {
                Pi(Qty::One | Qty::Many, _, body, Binder::Arrow) => ty = body,
                _ => return false,
            }
        }
        true
    }

    // Preserve checked short applications not already represented by
    // the selected head's ordinary premises or inferred operands.
    fn short_choice(
        &mut self,
        head: Id,
        atoms: &[Id],
        goal: Id,
        seen: &mut SpineSet,
        depth: usize,
        prior: Coverage<'_>,
    ) -> Result<Vec<Id>, String> {
        let mut operands = Vec::new();
        let mut domains = [None; 2];
        let mut inspected = false;
        for size in 1..=2 {
            match prior {
                Coverage::Spines(n) if n == size => continue,
                Coverage::Rule(p) if size < p.needs.len() => continue,
                Coverage::Rule(p) if size == p.needs.len() && self.independent(head, size) => {
                    continue
                }
                _ => (),
            }
            if !self.possible(head, size, goal)? {
                continue;
            }
            if !inspected {
                inspected = true;
                let ty = self.atom_type(head);
                let locals = Hypotheses {
                    domains: &self.domains,
                    givens: &self.givens,
                    written: Some(self.written),
                };
                if let Some(mut ty) = ty {
                    // At positive depth an explicit projected head already
                    // owns this application. At the boundary the checked
                    // spine table unifies its two spellings.
                    if depth > 0 && self.k.application_path(ty)?.is_some() {
                        break;
                    }
                    if !self.k.possible_instances(ty, locals, self.source.scope)? {
                        break;
                    }
                    for domain in &mut domains {
                        while let Pi(_, dom, body, binder) = self.k.node(ty) {
                            ty = body;
                            if binder != Binder::Implicit {
                                *domain = self.k.rigid_head(dom);
                                break;
                            }
                        }
                    }
                }
            }
            let first = self.operands(atoms, domains[0])?;
            if first.is_empty() {
                continue;
            }
            let second = if size == 2 {
                self.operands(atoms, domains[1])?
            } else {
                std::borrow::Cow::Borrowed(&[][..])
            };
            let independent = match prior {
                Coverage::Rule(plan)
                    if plan.needs.len() == size
                        && plan
                            .needs
                            .iter()
                            .all(|p| matches!(p.argument, Argument::Search)) =>
                {
                    Some(plan)
                }
                _ => None,
            };
            let mut missing = Vec::new();
            if size == 2 {
                if let Some(plan) = independent {
                    for &arg in second.iter() {
                        if self.atomic(plan, 1, arg)?.is_none() {
                            missing.push(arg);
                        }
                    }
                }
            }
            let mut check = |s: &mut Self, term, args: &[Id]| -> Result<(), String> {
                if Target(goal).probe_once(s, term, Some(seen))?.is_some() {
                    if let Coverage::Rule(plan) = prior {
                        // A speculative probe cannot mark the selected
                        // path blocked by a hidden fixed argument.
                        let blocked = s.blocked;
                        let covered = s.covered(plan, goal, term, args).unwrap_or(false);
                        s.blocked = blocked;
                        s.k.check_budget()?;
                        if covered {
                            return Ok(());
                        }
                    }
                    operands.push(term);
                }
                Ok(())
            };
            for &x in first.iter() {
                if size == 2 && !matches!(prior, Coverage::None) && self.rigid_prefix(head, x)? {
                    continue;
                }
                let covered = if let Some(plan) = independent {
                    self.atomic(plan, 0, x)?.is_some()
                } else {
                    false
                };
                if size == 1 {
                    if !covered {
                        let term = self.k.push(App(head, x));
                        check(self, term, &[x])?;
                    }
                    continue;
                }
                // Only pairs with at least one uncertain operand need
                // the full application check. Visit them in source order.
                let ys = if covered {
                    missing.as_slice()
                } else {
                    second.as_ref()
                };
                if !ys.is_empty() {
                    let f = self.k.push(App(head, x));
                    for &y in ys {
                        let term = self.k.push(App(f, y));
                        check(self, term, &[x, y])?;
                    }
                }
            }
        }
        Ok(operands)
    }

    fn fact_family(&mut self, f: Id, atoms: &[Id]) -> Result<bool, String> {
        let mut facts = true;
        for &atom in atoms {
            self.k.tick()?;
            let Some(mut ty) = self.atom_type(atom) else {
                facts = false;
                break;
            };
            let mut rule = false;
            loop {
                ty = self.k.whnf(ty)?;
                let Pi(_, _, b, _) = self.k.node(ty) else {
                    break;
                };
                rule = true;
                ty = b;
            }
            if self.k.rigid_head(ty).is_none_or(|key| key == f && rule) {
                facts = false;
                break;
            }
        }
        Ok(facts)
    }
    // Before filtering applications, a direct rigid result index fixes
    // a scalar. A computed occurrence or a later proof does not by itself.
    fn open_indices(&mut self, head: Id, goal: Id, atoms: &[Id]) -> Result<bool, String> {
        let Some(want) = self.k.rigid_head(goal) else {
            return Ok(false);
        };
        let Some(mut t) = self.atom_type(head) else {
            return Ok(false);
        };
        let mut fields = Vec::new();
        loop {
            t = self.k.whnf(t)?;
            let Pi(_, domain, body, _) = self.k.node(t) else {
                break;
            };
            fields.push(domain);
            t = body;
        }
        if self.k.rigid_head(t) != Some(want) {
            return Ok(false);
        }
        for (i, &domain) in fields.iter().enumerate() {
            if !matches!(self.k.whnf(domain)?, NAT | INT) {
                continue;
            }
            let mut result = t;
            let mut fixed = false;
            while let App(f, x) = self.k.node(result) {
                self.k.tick()?;
                fixed |= self.k.node(x) == Var(fields.len() - 1 - i);
                result = f;
            }
            if fixed {
                continue;
            }
            // A unary rigid premise can supply an index from a closed
            // fact list. A decision or another rule can escape that list.
            for (index, &later) in fields[i + 1..].iter().enumerate() {
                self.k.tick()?;
                let App(f, x) = self.k.node(later) else {
                    continue;
                };
                if self.k.node(x) != Var(index)
                    || self.k.rigid_head(f) != Some(f)
                    || self.k.comparison_head(f)
                {
                    continue;
                }
                if self.fact_family(f, atoms)? {
                    fixed = true;
                    break;
                }
            }
            if !fixed {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // Ordinary backward rules own their premises. When those premises
    // need an implicit argument from a short application, stream checked
    // tuples under one label. An empty group contributes no interval.
    fn plans(
        &mut self,
        target: Target,
        atoms: &[Id],
        depth: usize,
        root: bool,
        operand: bool,
    ) -> Result<(Vec<Choice>, Option<usize>), String> {
        let mut rank = None;
        let preferred = if root {
            self.limits.preferred.take()
        } else {
            None
        };
        let Target(goal) = target;
        let mut choices = Vec::new();
        // %apply can make a bare neutral elaborate to exactly the
        // same projection as a later explicit fst or snd.
        let mut seen = SpineSet::default();
        for &head in atoms {
            if !matches!(goal, NAT | INT | TYPE)
                && self
                    .address
                    .as_ref()
                    .is_some_and(|(d, _)| d.census && !d.incomplete)
                && self.open_indices(head, goal, atoms)?
            {
                self.address.as_mut().unwrap().0.mark_uncovered();
            }
            if goal != self.k.void() && !self.possible(head, 0, goal)? {
                continue;
            }
            if target.probe_once(self, head, Some(&mut seen))?.is_some() {
                // This is the actual direct plan, after checking and
                // deduplication. No declaration ordinal names a branch.
                if rank.is_none() && preferred == Some(head) {
                    rank = Some(choices.len());
                }
                choices.push(Choice::Rule(Plan::new(head, Vec::new(), Vec::new(), None)));
            }
        }
        if matches!(goal, NAT | INT) && !self.grades[self.request.limit..].contains(&Qty::One) {
            let nums = self.naturals()?;
            let count = if operand {
                nums.len()
            } else {
                self.limits.prior_literals
            };
            for &n in &nums[..count] {
                if target.probe_once(self, n, Some(&mut seen))?.is_some() {
                    choices.push(Choice::Rule(Plan::new(n, Vec::new(), Vec::new(), None)));
                }
            }
        }
        let want = self.k.rigid_head(goal);
        // A closed family has its own reconstruction policy. During
        // ordinary backward search the reduced family of a premise can
        // also use shared matching, within its remaining height.
        let mut producers = types::Producers::default();
        let mut resolve_family = root && self.limits.resolution;
        if !resolve_family && depth != 0 {
            if let Some(family) = want {
                resolve_family = match self.limits.families.entry(family) {
                    std::collections::hash_map::Entry::Occupied(e) => *e.get(),
                    std::collections::hash_map::Entry::Vacant(e) => {
                        *e.insert(crate::relational::eligible(self.k, self.source, goal)?)
                    }
                };
            }
        }
        for &head in atoms {
            self.k.tick()?;
            if let Some(mut ty) = self.atom_type(head) {
                // A rigid atom cannot expose a telescope. For a rigid
                // goal, a visible product must also end in that family,
                // modulo a possible widening. Check this before copying
                // and instantiating a long dependent telescope.
                if self.k.rigid_head(ty).is_some() {
                    continue;
                }
                if let Some(want) = want {
                    while let Pi(_, _, body, _) = self.k.node(ty) {
                        self.k.tick()?;
                        ty = body;
                    }
                    if self
                        .k
                        .rigid_head(ty)
                        .is_some_and(|got| got != want && !(got == NAT && want == INT))
                    {
                        continue;
                    }
                }
            }
            let mut open = None;
            let mut short = match self.plan(target, head, depth)? {
                Some(Candidate::Rule(plan)) => {
                    choices.push(Choice::Rule(plan));
                    continue;
                }
                Some(Candidate::Inferred {
                    operands: (operands, slot),
                    ..
                }) => {
                    let (mut terms, complete) =
                        self.checked_spines(target, head, atoms, &operands, &mut seen)?;

                    terms.extend(self.short_choice(
                        head,
                        atoms,
                        goal,
                        &mut seen,
                        depth,
                        Coverage::Spines(operands.len()),
                    )?);

                    let covered = complete
                        && slot.as_ref().is_some_and(|s| s.direct)
                        && producers.covered(self, atoms, &operands)?;
                    if !covered {
                        open = slot;
                    }
                    terms
                }
                None => self.short_choice(head, atoms, goal, &mut seen, depth, Coverage::None)?,
            };
            // Unsolved implicit operands can require a shared substitution
            // across several subproofs. A head still owns only one weight.
            let mut resolve = None;
            // Reaching the boundary cannot promote an independently
            // typed rule to unbounded LF resolution. Its checked short
            // applications have already been collected above.
            let typed = resolve_family
                && depth == 0
                && matches!(self.plan(target, head, 1)?, Some(Candidate::Rule(_)));
            if resolve_family && !typed {
                let ty = match self.k.node(head) {
                    Const => Some(self.k.constant_type(head)),
                    Var(i) => Some(
                        self.k
                            .weaken(self.domains[self.domains.len() - i - 1], i + 1)?,
                    ),
                    _ => None,
                };
                if let Some(ty) = ty {
                    use crate::relational::Viability;
                    match crate::relational::viable(
                        self.k,
                        goal,
                        head,
                        ty,
                        &self.domains,
                        &mut short,
                    )? {
                        Viability::Ready => {
                            if let Some(slot) = &mut open {
                                slot.origin = Some(types::Origin {
                                    head,
                                    ty,
                                    height: (!root).then_some(slot.remaining),
                                });
                            }
                            resolve = Some(ty);
                        }
                        Viability::Blocked => self.blocked |= open.is_none(),
                        Viability::Absent => (),
                    }
                }
            }
            if !short.is_empty() || resolve.is_some() || open.is_some() {
                choices.push(Choice::Inferred {
                    head,
                    operands: Applications {
                        short,
                        resolve,
                        open,
                    },
                });
            }
        }
        Ok((choices, rank))
    }

    // A matched head consumes its own resources before exposing any arguments.
    fn plan(
        &mut self,
        target: Target,
        head: Id,
        depth: usize,
    ) -> Result<Option<CandidateHead>, String> {
        if depth == 0 {
            return Ok(None);
        }
        let d = self.domains.len();
        let Target(goal) = target;
        let mut available = self.grades.clone();
        let limit = self.request.limit;
        let ty = match self.k.node(head) {
            Var(i) => {
                if available[d - 1 - i] == Qty::One {
                    available[d - 1 - i] = Qty::Zero;
                }
                self.k.weaken(self.domains[d - 1 - i], i + 1)?
            }
            Const => self.k.constant_type(head),
            Proj(..) => {
                let Some((ty, rest)) =
                    self.probe(head, None, Some(&available), !self.request.erased)?
                else {
                    return Ok(None);
                };
                rest.restrict(&mut available);
                ty
            }
            _ => return Ok(None),
        };
        // The candidate and the final application see the same dictionaries.
        let scope = Some(self.source.scope);
        let needs = crate::elab::premises(
            self.k,
            head,
            ty,
            goal,
            Hypotheses {
                domains: &self.domains,
                givens: &self.givens,
                written: Some(self.written),
            },
            scope,
        );
        self.k.check_budget()?;
        let needs = match needs {
            Ok(Premises::Ready(needs)) => needs,
            Ok(Premises::OpenType {
                direct,
                prefix,
                operands,
                carriers,
            }) => {
                let open = types::Open {
                    direct,
                    carriers,
                    origin: None,
                    ty,
                    goal,
                    available,
                    remaining: depth - 1,
                    prefix,
                };
                return Ok(Some(Candidate::Inferred {
                    head,
                    operands: (operands, Some(open)),
                }));
            }
            Ok(Premises::NeedsOperands(operands)) => {
                let locals = Hypotheses {
                    domains: &self.domains,
                    givens: &self.givens,
                    written: Some(self.written),
                };
                if !self.k.possible_instances(ty, locals, self.source.scope)? {
                    return Ok(None);
                }
                return Ok(Some(Candidate::Inferred {
                    head,
                    operands: (operands, None),
                }));
            }
            Err(_) => return Ok(None),
        };
        if !needs.iter().any(|p| p.grade == Qty::One) && available[limit..].contains(&Qty::One) {
            return Ok(None);
        }
        Ok(Some(Candidate::Rule(Plan::new(
            head,
            needs,
            available,
            Some(depth - 1),
        ))))
    }

    // Abstract one local index from a first-order result type. If a dependent
    // eliminator consumes the input, try using this family as its motive.
    fn abstract_index(&mut self, t: Id, index: usize) -> Result<Option<Id>, String> {
        // Every child sees the same binder and index. Cache only in this
        // abstraction so another local index gets its own substitution.
        enum Step {
            Visit(Id),
            Apply(Id, Id, Id),
        }
        let mut done = std::collections::HashMap::new();
        let mut pending = vec![Step::Visit(t)];
        while let Some(step) = pending.pop() {
            match step {
                Step::Visit(id) => {
                    if done.contains_key(&id) {
                        continue;
                    }
                    self.k.tick()?;
                    let body = match self.k.node(id) {
                        Var(i) => self.k.push(Var(if i == index { 0 } else { i + 1 })),
                        App(f, x) => {
                            pending.extend([Step::Apply(id, f, x), Step::Visit(x), Step::Visit(f)]);
                            continue;
                        }
                        Const | Num(_) | Integer(_) => id,
                        _ => return Ok(None),
                    };
                    done.insert(id, body);
                }
                Step::Apply(id, f, x) => {
                    let body = self.k.push(App(done[&f], done[&x]));
                    done.insert(id, body);
                }
            }
        }
        Ok(Some(done[&t]))
    }
    // Test only the visible shape of each declaration. Inserting
    // implicits or reducing a flexible result can reveal a motive,
    // so an uncertain head still receives a full prefix probe.
    fn possible_eliminator(&mut self, head: Id) -> Result<bool, String> {
        let mut ty = self.k.constant_type(head);
        let mut input = None;
        let mut carrier = None;
        let mut depth = 0usize;
        loop {
            ty = self.k.whnf(ty)?;
            match self.k.node(ty) {
                Pi(q, dom, body, Binder::Implicit) => {
                    if q == Qty::Many {
                        if let Some(i) = self.carrier_var(dom) {
                            carrier = depth.checked_sub(i);
                        }
                    }
                    ty = body;
                }
                Pi(_, _, body, _) if input.is_none() => {
                    input = Some(depth);
                    ty = body;
                }
                Pi(Qty::Zero, dom, _, _) => {
                    let kind = self.k.whnf(dom)?;
                    return Ok(match self.k.node(kind) {
                        Pi(_, _, TYPE, _) => true,
                        Type | Kind => false,
                        Var(i) if depth.checked_sub(i + 1) == input => false,
                        _ => !self.k.fixed_under(kind, 0) && self.k.rigid_head(kind).is_none(),
                    });
                }
                Pi(..) | Type | Kind => return Ok(false),
                Var(i) if i < depth && carrier == Some(depth - i) => return Ok(false),
                _ => return Ok(self.k.rigid_head(ty).is_none()),
            }
            depth += 1;
        }
    }

    fn eliminate(
        &mut self,
        goal: Id,
        depth: Option<usize>,
        choices: &mut Vec<Choice>,
    ) -> Result<(), String> {
        let d = self.domains.len();
        if d == 0
            || !matches!(
                self.k.node(goal),
                App(..) | Var(_) | Const | Num(_) | Integer(_)
            )
        {
            return Ok(());
        }
        if self.limits.eliminators.is_none() {
            let mut heads = Vec::new();
            for &head in self.source.objects {
                if self.possible_eliminator(head)? {
                    heads.push(head);
                }
            }
            self.limits.eliminators = Some(heads.into());
        }
        let heads = self.limits.eliminators.clone().unwrap();
        if heads.is_empty() {
            return Ok(());
        }
        let mut seen = SpineSet::checked(self.source.scope);
        let live = !self.request.erased;
        // The eliminator itself can erase its input. Only the checked
        // application knows whether a local must still be live.
        for i in 0..d {
            let x = self.k.push(Var(i));
            for &f in heads.iter() {
                let fx = self.k.push(App(f, x));
                let Some((ty, _)) = self.probe(fx, None, None, live)? else {
                    continue;
                };
                let wh = self.k.whnf(ty)?;
                let Pi(Qty::Zero, kind, _, _) = self.k.node(wh) else {
                    continue;
                };
                let kt = self.k.whnf(kind)?;
                let Pi(_, index_type, TYPE, _) = self.k.node(kt) else {
                    continue;
                };
                for j in 0..d {
                    let domain = self.k.weaken(self.domains[d - 1 - j], j + 1)?;
                    if !self.k.equal_at(domain, index_type, d)? {
                        continue;
                    }
                    let Some(body) = self.abstract_index(goal, j)? else {
                        continue;
                    };
                    if !self.source.visible(self.k, body)? {
                        self.blocked = true;
                        continue;
                    }
                    let hint = self.fresh("i");
                    let motive = self.k.lambda(hint, body);
                    let call = self.k.push(App(fx, motive));
                    let Some((rest, residual)) = self.k.probe_once(
                        call,
                        None,
                        Hypotheses {
                            domains: &self.domains,
                            givens: &self.givens,
                            written: Some(self.written),
                        },
                        (&self.grades, live),
                        Some(self.source.scope),
                        Some(crate::lf::Observation::Distinct(&mut seen)),
                    )?
                    else {
                        continue;
                    };
                    let mut available = self.grades.clone();
                    residual.restrict(&mut available);
                    self.premises(call, rest, goal, available, depth, choices)?;
                }
            }
        }
        Ok(())
    }
    fn premises(
        &mut self,
        f: Id,
        mut ty: Id,
        goal: Id,
        available: Vec<Qty>,
        depth: Option<usize>,
        choices: &mut Vec<Choice>,
    ) -> Result<(), String> {
        let mut subgoals = Vec::new();
        loop {
            let t = self.k.whnf(ty)?;
            let Pi(q, dom, cod, Binder::Arrow) = self.k.node(t) else {
                if !self.k.equal_at(t, goal, self.domains.len())? {
                    return Ok(());
                }
                break;
            };
            subgoals.push(Premise {
                grade: q,
                domain: dom,
                argument: Argument::Search,
            });
            // Arrow codomains cannot mention their anonymous binder.
            ty = self.k.subst(cod, TYPE)?;
        }
        if !subgoals.iter().any(|p| p.grade == Qty::One)
            && available[self.request.limit..].contains(&Qty::One)
        {
            return Ok(());
        }
        let plan = Plan::new(f, subgoals, available, depth);
        choices.push(Choice::Rule(plan));
        Ok(())
    }
}

// Intern the finite simple-type algebra without testing any candidates.
// Only matching type IDs and usage annotations matter in this fragment.
fn type_id(k: &Kernel, t: Id, types: &mut Vec<String>, term: bool) -> Result<usize, String> {
    let key = match k.node(t) {
        Const if k.constant_type(t) == TYPE => format!("sort {}", k.spelling(t).unwrap()),
        Pi(q, a, b, Binder::Arrow | Binder::Named(_)) if q != Qty::Zero => {
            let x = type_id(k, a, types, term)?;
            let y = type_id(k, b, types, term)?;
            format!("arrow {} {} {}", if q == Qty::One { 1 } else { 2 }, x, y)
        }
        With(a, b) if term => {
            let x = type_id(k, a, types, term)?;
            let y = type_id(k, b, types, term)?;
            format!("with {} {}", x, y)
        }
        _ => return Err(
            "search AIR requires simple explicit linear or unrestricted arrows over atomic types"
                .to_string(),
        ),
    };
    if let Some(i) = types.iter().position(|s| *s == key) {
        return Ok(i + 1);
    }
    types.push(key);
    Ok(types.len())
}
pub fn statement(
    k: &mut Kernel,
    objects: &[Id],
    name: &str,
    mut goal: Id,
    term: bool,
) -> Result<String, String> {
    let mut types = Vec::new();
    let mut entries = Vec::new();
    let mut linear = 0;
    for &o in objects {
        let ty = type_id(k, k.constant_type(o), &mut types, term)?;
        entries.push(format!("object {} {}", k.spelling(o).unwrap(), ty));
    }
    let mut names = Vec::new();
    while let Pi(q, a, b, vis) = k.node(goal) {
        if q == Qty::Zero || vis == Binder::Implicit {
            return Err("search AIR requires explicit runtime parameters".to_string());
        }
        if q == Qty::One {
            linear += 1;
        }
        let ty = type_id(k, a, &mut types, term)?;
        let mut x = if let Binder::Named(i) = vis {
            k.binder_name(i).to_string()
        } else {
            "x".to_string()
        };
        while names.contains(&x) || k.lookup(&x).is_ok() {
            x.push('\'');
        }
        entries.push(format!(
            "arg {} {} {}",
            x,
            if q == Qty::One { 1 } else { 2 },
            ty
        ));
        names.push(x);
        goal = b;
    }
    let ty = type_id(k, goal, &mut types, term)?;
    if entries.is_empty() || entries.len() > 48 || types.len() > 1024 {
        return Err("search AIR requires 1 to 48 candidates and at most 1024 types".to_string());
    }
    if term {
        // Mirror the independent verifier's width bound before exporting.
        let arrows = types.iter().filter(|t| t.starts_with("arrow ")).count();
        let pairs = types.iter().filter(|t| t.starts_with("with ")).count();
        let stride = if pairs == 0 { 1 } else { 12 };
        if 25 + entries.len() + arrows + 3 * pairs + stride * linear >= 255 {
            return Err("term signature exceeds trace capacity".to_string());
        }
    }
    Ok(format!(
        "NO-SEARCH-1\n{}\n{}\ngoal {} {}\n",
        types.join("\n"),
        entries.join("\n"),
        name,
        ty
    ))
}

// A certificate for inhabitation carries no enumeration history. Visit the
// argument before the function so f (g (h x)) takes two stack entries.
pub fn instructions(
    k: &Kernel,
    objects: &[Id],
    mut goal: Id,
    mut term: Id,
) -> Result<String, String> {
    let mut depth = 0;
    while let Pi(_, _, cod, _) = k.node(goal) {
        let Lam(_, body) = k.node(term) else {
            return Err("term AIR expects explicit leading lambdas".to_string());
        };
        depth += 1;
        term = body;
        goal = cod;
    }
    let mut stack = vec![(term, false)];
    let mut out = String::new();
    while let Some((t, ready)) = stack.pop() {
        match k.node(t) {
            Var(i) if i < depth => out.push_str(&format!("push {}\n", i + 1)),
            Const => {
                let i = objects
                    .iter()
                    .position(|&o| o == t)
                    .ok_or("unknown witness constant".to_string())?;
                out.push_str(&format!("push {}\n", depth + 1 + i));
            }
            App(_, _) if ready => out.push_str("apply\n"),
            App(f, x) => {
                stack.push((t, true));
                stack.push((f, false));
                stack.push((x, false));
            }
            Pair(_, _) if ready => out.push_str("pair\n"),
            Pair(l, r) => {
                stack.push((t, true));
                stack.push((l, false));
                stack.push((r, false));
            }
            Proj(left, _) if ready => out.push_str(if left { "fst\n" } else { "snd\n" }),
            Proj(_, v) => {
                stack.push((t, true));
                stack.push((v, false));
            }
            _ => {
                return Err(
                    "term AIR expects a body of applications, pairs and projections".to_string(),
                )
            }
        }
    }
    Ok(out)
}

// A linked edit runs one decoded path across all holes. Earlier
// replacements may leave assumptions for the rest of the declaration.
pub fn fill(
    k: &mut Kernel,
    source: Candidates<'_>,
    goal: crate::elab::Goal,
    address: (&mut Decoder, &mut Pool),
    partial: bool,
    written: &mut HashSet<Id>,
) -> Result<Option<Suggestion>, String> {
    let depth = Depth::default().for_path(address.0);
    let mut s = Search {
        written,
        limits: Limits {
            resolution: crate::relational::eligible(k, source, goal.ty)?,
            deeper: depth.0 > DEFAULT_DEPTH,
            credit: ports::Credit::new(k),
            ..Limits::default()
        },
        address: Some(address),
        request: Request {
            limit: if partial { goal.domains.len() } else { 0 },
            ..Request::default()
        },
        k,
        source,
        blocked: false,
        trace: None,
        offers: None,
        domains: goal.domains,
        givens: goal.givens,
        grades: goal.grades,
        names: goal.names,
    };
    match s.solve(
        goal.ty,
        true,
        true,
        depth.0,
        driver::Start::Cold(None, None),
    )? {
        Some(term) => Ok(Some(Suggestion {
            term,
            text: s.display(term)?,
        })),
        None => Ok(None),
    }
}
