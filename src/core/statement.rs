//! Verifier-owned replay boundaries. A supplied binding may occur in every
//! later declaration. Check the preceding declarations once, then suspend
//! at the already typed request. Query-only entries can freeze all goals.
#[path = "scalar_facts.rs"]
mod scalar_facts;
use super::publication::Publication;
use super::{
    cursor, evidence, Binding, Candidates, Certificate, Checked, CheckedImports, Declaration,
    Input, Kernel, Modules, Parser, Prefix, Request, Scope, Search, Token, VecDeque,
};
use crate::frontend::{Id, Query};
use crate::lf::evidence::GraphError;
use crate::lf::CheckError;
use std::collections::{HashMap, HashSet};

/// One fixed entry and import revision. No certificate or discovery state
/// enters this snapshot. Each attempt gets the original remaining budget.
pub struct CheckedStatement {
    kernel: Kernel,
    scope: Scope,
    requests: Requests,
}

enum Requests {
    Answers(Vec<Query>),
    Bind(Binding, Box<Tail>),
}

// Preserve the unconsumed source and its lexical state. A query before
// the first binding still needs the *completed* signature for lowering.
// Its written argument marks refer to terms in the checked prefix.
struct Tail {
    tokens: Vec<Token>,
    written: HashSet<Id>,
    rules: HashSet<String>,
    search_heads: HashSet<String>,
    pending: Vec<(usize, Id, Search)>,
}

impl Tail {
    fn capture(mut p: Parser) -> Self {
        Self {
            tokens: p.tokens.split_off(p.at),
            written: p.written,
            rules: p.rules,
            search_heads: p.search_heads,
            pending: p.pending_search,
        }
    }
    fn resume(&self, scope: &Scope) -> Parser {
        let mut input = Parser::from_tokens(self.tokens.clone());
        input.scope = scope.clone();
        input.written = self.written.clone();
        input.rules = self.rules.clone();
        input.search_heads = self.search_heads.clone();
        input.pending_search = self.pending.clone();
        input
    }
}

/// Discovery follows one path through every outstanding obligation.
/// Only text crosses the proposal boundary, including for dependent goals.
pub enum Obligation<'a> {
    Fill(Pending<'a>, Request),
    Queries(&'a mut crate::frontend::Program, &'a [Id]),
}

/// A negative conversion or a false closed decision in a later source
/// declaration rejects this assignment. Other errors remain errors.
#[derive(Debug)]
pub enum Attempt {
    Malformed(String),
    Accepted(String),
    Rejected(String),
}

/// The first checked request pins the signature and token cursor. A new
/// address replays decisions after this point in their original order.
pub struct Synthesis<'a> {
    input: &'a mut Parser,
    kernel: &'a mut Kernel,
    first: Option<Binding>,
    proposal_owner: Option<std::sync::Arc<()>>,
    prefix: cursor::Checkpoint,
    verbose: bool,
    queries: bool,
    publication: Option<Box<Publication>>,
    record: Option<&'a mut Recording>,
}

impl Parser {
    fn advance(
        &mut self,
        k: &mut Kernel,
        verbose: bool,
        mut publication: Option<&mut Publication>,
        mut record: Option<&mut Recording>,
    ) -> Result<Option<Binding>, CheckError> {
        while !self.peek().is_empty() {
            let line = self.tokens[self.at].line;
            let first = self.at;
            if record.is_some() {
                k.check_budget()?;
            }
            let declaration = self.checked_start(k).map_err(|e| match e {
                CheckError::Source(reason) => CheckError::Source(self.failure(line, reason)),
                CheckError::Mismatch(reason) => CheckError::Mismatch(self.failure(line, reason)),
                CheckError::Other(reason) => CheckError::Other(self.failure(line, reason)),
            })?;
            if let Some(output) = publication.as_deref_mut() {
                if !output.select(self.publishes(first), &declaration) {
                    continue;
                }
            }
            match declaration {
                Declaration::Await(b) => return Ok(Some(b)),
                Declaration::Checked(msg) if verbose => self.reports.push((line, msg)),
                Declaration::Checked(msg) => {
                    if let Some(log) = record.as_deref_mut() {
                        log.checked(self, k, msg);
                    }
                }
            }
        }
        Ok(None)
    }

    fn failure(&self, line: usize, e: String) -> String {
        format!(
            "LF declaration at line {} (near line {}): {}",
            line, self.tokens[self.at].line, e
        )
    }

    pub fn synthesis<'a>(
        &'a mut self,
        k: &'a mut Kernel,
        verbose: bool,
    ) -> Result<Option<Synthesis<'a>>, String> {
        self.begin(k, verbose, None, false)
    }

    /// Several paid queries share one address. Keep the checked
    /// signature and pending declarations for every attempted suffix.
    /// A single query can still use its fixed projection and cache.
    pub fn query_walk<'a>(
        &'a mut self,
        k: &'a mut Kernel,
    ) -> Result<Option<Synthesis<'a>>, String> {
        let multiple = self
            .tokens
            .iter()
            .filter(|t| t.text == "%query")
            .nth(1)
            .is_some();
        self.begin(k, false, None, multiple)
    }

    /// A recipient binding or expected query couples all claims. Keep
    /// a query-only sequence inside the same declaration checkpoint.
    pub fn certification<'a>(
        &'a mut self,
        k: &'a mut Kernel,
    ) -> Result<Option<Synthesis<'a>>, String> {
        self.begin(k, false, None, true)
    }

    /// Suspend only at marked requests. For a static publication the
    /// checked graph is already in certificates on return.
    pub fn publication<'a>(
        &'a mut self,
        k: &'a mut Kernel,
        verifier: &Modules,
        signature: &str,
    ) -> Result<Option<Synthesis<'a>>, String> {
        let start = k.remaining_steps();
        let recipient = verifier.statement(signature, start)?;
        k.charge(start - recipient.kernel.remaining_steps());
        self.begin(k, false, Some(Box::new(Publication::new(recipient))), false)
    }

    fn begin<'a>(
        &'a mut self,
        k: &'a mut Kernel,
        verbose: bool,
        mut publication: Option<Box<Publication>>,
        joint: bool,
    ) -> Result<Option<Synthesis<'a>>, String> {
        if self.discovery.is_none() {
            return Err("expected discovery input".into());
        }
        if self.peek().is_empty() && self.at == 0 {
            return Err("empty LF source".into());
        }
        let queries = self.has_queries();
        let verbose = verbose && !queries;
        let first = self.advance(k, verbose, publication.as_deref_mut(), None)?;
        if first.is_none() && !(joint && queries) {
            if let Some(mut output) = publication {
                self.certificates = output.finish(self, k)?;
            } else {
                self.finish_program(k)?;
            }
            return Ok(None);
        }
        Ok(Some(Synthesis {
            proposal_owner: None,
            prefix: cursor::Checkpoint::capture(self, k),
            input: self,
            kernel: k,
            first,
            verbose,
            queries,
            publication,
            record: None,
        }))
    }
}

// An observation is only a proposal. No deferred comparison or
// equation can certify a declaration, query, or missing answer.
#[derive(Clone, Copy)]
pub enum ScalarTest {
    Below(crate::number::Word),
    Above(crate::number::Word),
    Different(crate::number::Word),
    Equal(crate::number::Word),
    // A checked direct fact suggests a point, never a restriction.
    Point(crate::number::Word, usize),
    // The other operand is a position in this run, never a kernel ID.
    LessThan(usize),
    Apart(usize),
}
impl ScalarTest {
    // Query lowering and %check elaboration have already resolved
    // overloading. Match the registered primitive at the slot's sort.
    fn comparison(
        k: &Kernel,
        op: Id,
        slot: Id,
        first: bool,
        n: crate::number::Word,
    ) -> Option<(Id, Self)> {
        let (lt, ne) = match k.constant_type(slot) {
            crate::lf::NAT if !k.pool().negative(n) => ("lt", "ne"),
            crate::lf::INT => ("int_lt", "int_ne"),
            _ => return None,
        };
        if k.declaration_is(op, lt) {
            Some((
                slot,
                if first {
                    Self::Below(n)
                } else {
                    Self::Above(n)
                },
            ))
        } else if k.declaration_is(op, ne) {
            Some((slot, Self::Different(n)))
        } else {
            None
        }
    }

    fn pair(k: &Kernel, op: Id, x: Id, y: Id, slots: &HashMap<Id, usize>) -> Option<(Id, Self)> {
        let other = *slots.get(&y)?;
        if !slots.contains_key(&x) || k.constant_type(x) != k.constant_type(y) {
            return None;
        }
        let (lt, ne) = match k.constant_type(x) {
            crate::lf::NAT => ("lt", "ne"),
            crate::lf::INT => ("int_lt", "int_ne"),
            _ => return None,
        };
        let link = if k.declaration_is(op, lt) {
            Self::LessThan(other)
        } else if k.declaration_is(op, ne) {
            Self::Apart(other)
        } else {
            return None;
        };
        Some((x, link))
    }

    fn reached(
        k: &mut Kernel,
        q: &Query,
        slots: &HashMap<Id, usize>,
        prior: &[Id],
        earlier: &mut Vec<(usize, Self)>,
    ) -> Option<(Id, Self)> {
        use crate::frontend::Term;
        if !q.setup.is_empty() || !q.typed(k) {
            return None;
        }
        let ts = q.pattern();
        let Term::Call(name, args) = &ts[q.root] else {
            return None;
        };
        let &[x, y] = args.as_slice() else {
            return None;
        };
        let arg = |id: usize| match &ts[id] {
            Term::Call(f, xs) if xs.is_empty() => k.lookup(f).ok(),
            _ => None,
        };
        let (slot, first, value) = if let Some(slot) = arg(x) {
            if let Some(other) = arg(y) {
                let op = k.lookup(name).ok()?;
                if let Some(pair) = Self::pair(k, op, slot, other, slots) {
                    return Some(pair);
                }
                if let Some((id, bound)) = Self::assigned(k, op, slot, other, slots, prior) {
                    earlier.push((*slots.get(&id)?, bound));
                }
                return None;
            }
            (slot, true, y)
        } else {
            (arg(y)?, false, x)
        };
        let n = match &ts[value] {
            Term::Num(n) | Term::Integer(n) => *n,
            Term::Call(f, xs) if k.declaration_is(k.lookup(f).ok()?, "of_nat") => {
                let &[x] = xs.as_slice() else { return None };
                let Term::Num(n) = ts[x] else { return None };
                n
            }
            _ => return None,
        };
        Self::comparison(k, k.lookup(name).ok()?, slot, first, n)
    }

    // A nonnegative numeral checked at int has an explicit
    // of_nat node. Never remove a cast from the unknown itself.
    fn literal(k: &Kernel, id: Id) -> Option<crate::number::Word> {
        use crate::lf::Node::*;
        match k.node(id) {
            Num(n) | Integer(n) => Some(n),
            App(f, x) if k.declaration_is(f, "of_nat") => match k.node(x) {
                Num(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }
    // Only actual checked scalar assignments in this attempt can
    // stand for a literal here. Read the compared declaration on demand
    // instead of inspecting unrelated definitions in the signature.
    fn assigned(
        k: &mut Kernel,
        op: Id,
        x: Id,
        y: Id,
        slots: &HashMap<Id, usize>,
        prior: &[Id],
    ) -> Option<(Id, Self)> {
        if prior.is_empty() || !k.comparison_head(op) {
            return None;
        }
        let (slot, known, first) = match (slots.contains_key(&x), slots.contains_key(&y)) {
            (true, false) => (x, y, true),
            (false, true) => (y, x, false),
            _ => return None,
        };
        k.charge(prior.len().ilog2() as usize + 1);
        k.check_budget().ok()?;
        prior.binary_search(&known).ok()?;
        let ty = k.constant_type(slot);
        if k.constant_type(known) != ty {
            return None;
        }
        let value = k.whnf(known).ok()?;
        let n = match (ty, k.node(value)) {
            (crate::lf::NAT, crate::lf::Node::Num(n))
            | (crate::lf::INT, crate::lf::Node::Integer(n)) => n,
            _ => return None,
        };
        Self::comparison(k, op, slot, first, n)
    }

    fn blocked(
        k: &mut Kernel,
        proof: Id,
        goal: Id,
        slots: &HashMap<Id, usize>,
        prior: &[Id],
    ) -> Option<(Id, Self)> {
        use crate::lf::Node::*;
        let App(f, y) = k.node(goal) else { return None };
        match k.node(proof) {
            Decide => {
                let App(op, x) = k.node(f) else { return None };
                let (slot, first, value) = match (k.node(x), k.node(y)) {
                    (Const, Const) => {
                        return Self::pair(k, op, x, y, slots)
                            .or_else(|| Self::assigned(k, op, x, y, slots, prior))
                    }
                    (Const, _) => (x, true, y),
                    (_, Const) => (y, false, x),
                    _ => return None,
                };
                Self::comparison(k, op, slot, first, Self::literal(k, value)?)
            }
            Const if matches!(k.node(f), Const) && k.inert_constant(f) => {
                let App(g, z) = k.node(k.constant_type(proof)) else {
                    return None;
                };
                if f != g {
                    return None;
                }
                Some((y, Self::Equal(Self::literal(k, z)?)))
            }
            _ => None,
        }
    }
}

impl Binding {
    fn scalar(&self) -> bool {
        matches!(
            self.request,
            Request::Synthesize {
                ty: crate::lf::NAT | crate::lf::INT,
                ..
            }
        )
    }
}

/// A typed request at the current declaration boundary. A late probe
/// has to finish and restore the cursor before borrowing its candidates.
pub struct Pending<'a> {
    input: &'a mut Parser,
    binding: &'a Binding,
    prior: &'a [Id],
}
impl Pending<'_> {
    pub fn candidates(&self) -> Candidates<'_> {
        self.input.candidates()
    }

    pub fn trial_scalars(
        &mut self,
        k: &mut Kernel,
        propose: impl FnOnce(
            &mut Kernel,
            Candidates<'_>,
            Vec<(Id, Vec<ScalarTest>)>,
            Vec<(usize, ScalarTest)>,
        ) -> Result<(), String>,
    ) -> Result<usize, String> {
        if !self.binding.scalar()
            || (self.input.peek().is_empty() && self.input.pending_search.is_empty())
        {
            return Ok(1);
        }
        let at = cursor::Checkpoint::capture(self.input, k);
        let result = self.input.observe_run(k, self.binding, self.prior, propose);
        at.restore(self.input, k);
        k.check_budget()?;
        result
    }
}

impl Parser {
    // Install one run of independent scalar requests in source order.
    // Temporary constant IDs identify the exact owners of comparisons.
    // Only the immutable primitive sort and owned values may escape.
    // The returned span excludes requests whose obligations could
    // become available after an earlier concrete assignment.
    fn observe_run(
        &mut self,
        k: &mut Kernel,
        b: &Binding,
        prior: &[Id],
        propose: impl FnOnce(
            &mut Kernel,
            Candidates<'_>,
            Vec<(Id, Vec<ScalarTest>)>,
            Vec<(usize, ScalarTest)>,
        ) -> Result<(), String>,
    ) -> Result<usize, String> {
        let input = self;
        let mut limits = Vec::new();
        let mut earlier = Vec::new();
        let mut slots = HashMap::new();
        let scope = input.scope.clone();
        let before = input.objects.len();
        let mut install = |input: &mut Parser, k: &mut Kernel, b: &Binding| -> Result<(), String> {
            let id = k.declare(&b.name, b.ty, None)?;
            input.register(k, &b.name, b.ty, id, b.line)?;
            input.check_heads(k)?;
            slots.insert(id, limits.len());
            limits.push((b.ty, Vec::new()));
            Ok(())
        };
        install(input, k, b)?;
        let mut blocked = None;
        while !input.peek().is_empty() {
            k.tick()?;
            let mut failed = None;
            match input.observed_start(k, Some(&mut failed)) {
                Ok(Declaration::Checked(_)) => (),
                Ok(Declaration::Await(next)) if next.scalar() => {
                    if install(input, k, &next).is_err() {
                        k.check_budget()?;
                        return Ok(1);
                    }
                }
                Ok(Declaration::Await(next)) => {
                    let Request::Synthesize { ty, .. } = next.request else {
                        return Ok(limits.len());
                    };
                    let observed = scalar_facts::Demands::next(k, &slots, ty)?;
                    observed.collect(k, input.candidates(), &mut limits)?;
                    blocked = Some(limits.len());
                    break;
                }
                Err(_) => {
                    k.check_budget()?;
                    let Some((term, ty)) = failed else {
                        return Ok(1);
                    };
                    let observation = ScalarTest::blocked(k, term, ty, &slots, prior);
                    k.check_budget()?;
                    let Some((id, limit)) = observation else {
                        return Ok(1);
                    };
                    let Some(&slot) = slots.get(&id) else {
                        return Ok(1);
                    };
                    limits[slot].1.push(limit);
                    // Another trial may cross this assertion only after
                    // assigning its subject in the real continuation.
                    blocked = Some(
                        1 + match limit {
                            ScalarTest::LessThan(j) | ScalarTest::Apart(j) => slot.max(j),
                            _ => slot,
                        },
                    );
                    break;
                }
            }
        }
        if blocked.is_none() {
            // A projection can require a concrete definition.
            // An unavailable view here cannot reject existing
            // candidates or authorize an answer.
            let lowered = cursor::finalize(input, k, |input, k| {
                input.finish_program(k)?;
                let mut observed = scalar_facts::Demands::default();
                for q in &input.program.queries {
                    k.tick()?;
                    if let Some((id, limit)) =
                        ScalarTest::reached(k, q, &slots, prior, &mut earlier)
                    {
                        if let Some(&slot) = slots.get(&id) {
                            limits[slot].1.push(limit);
                        }
                    } else {
                        observed.query(k, &slots, q)?;
                    }
                }
                observed.collect(k, input.candidates(), &mut limits)?;
                Ok(None::<()>)
            });
            if lowered.is_err() {
                k.check_budget()?;
                return Ok(1);
            }
        }
        let covered = blocked.unwrap_or(limits.len());
        if !earlier.is_empty() || limits.iter().any(|(_, tests)| !tests.is_empty()) {
            // The inventory ends before the neutral declaration;
            // later facts cannot masquerade as old proposals.
            let source = Candidates {
                objects: &input.objects[..before],
                scope: &scope,
            };
            propose(k, source, limits, earlier)?;
        }
        Ok(covered)
    }
}

impl Synthesis<'_> {
    pub fn trial_scalars(
        &mut self,
        left: &mut usize,
        retain: bool,
        propose: impl FnOnce(
            &mut Kernel,
            Candidates<'_>,
            Vec<(Id, Vec<ScalarTest>)>,
            Vec<(usize, ScalarTest)>,
        ) -> Result<(), String>,
    ) -> Result<usize, String> {
        let Some(b) = self.first.as_ref() else {
            return Ok(1);
        };
        if !b.scalar() {
            return Ok(1);
        }
        let input = &mut *self.input;
        let start = *left;

        let mut covered = 1;
        let checked = self.kernel.trying(left, |k| {
            covered = input.observe_run(k, b, &[], propose)?;
            Ok(None::<()>)
        });
        // Every outcome, including a rejection or an interrupted
        // lowering, restores both the cursor and the signature.
        self.prefix.restore(input, self.kernel);
        if retain {
            self.kernel.charge(start - *left)
        }
        if *left != 0 {
            self.kernel.check_budget()?;
            checked?;
        }
        Ok(covered)
    }
}

impl Synthesis<'_> {
    pub fn name(&self) -> &str {
        self.first.as_ref().map_or("query", |first| &first.name)
    }
    pub fn proof_header(&self) -> String {
        if self.publication.is_some() {
            evidence::HEADER.into()
        } else if let Some(first) = &self.first {
            format!("{} = ", first.name)
        } else {
            "%check ".into()
        }
    }
    pub fn check_budget(&self) -> Result<(), String> {
        self.kernel.check_budget()
    }
    pub fn remaining(&self) -> usize {
        self.kernel.remaining_steps()
    }
    // Entries without queries only need the derived program for an
    // explicit diagnostic. Lowering pending source rows already ran.
    pub fn project(self) -> Result<(), String> {
        self.input.finish_program(self.kernel)
    }

    // Only the first suspended binding starts at a fixed declaration
    // boundary on every retry. Later fills have branch-specific inputs.
    pub fn enable_resume(&mut self) {
        self.proposal_owner = Some(std::sync::Arc::new(()));
    }

    pub fn has_tail(&self) -> bool {
        // A query-only checkpoint has no filling whose continuation could fail.
        self.first.is_some()
            && (!self.input.peek().is_empty() || !self.input.pending_search.is_empty())
    }

    // A failed path spends its fuel but leaves no declarations, raw term
    // IDs, reports, or evidence behind. A census rolls back successes too.
    pub fn follow(
        &mut self,
        left: &mut usize,
        retain: bool,
        step: impl FnMut(&mut Kernel, Obligation<'_>) -> Result<Option<String>, String>,
    ) -> Result<Option<Attempt>, String> {
        self.follow_inner(left, retain, None, step)
    }

    /// Run generated claims against this receiver, with its own
    /// checked bindings and lexical scope. No trial state is retained.
    pub fn receive(
        &mut self,
        left: &mut usize,
        reserve: usize,
        claims: &str,
        mut step: impl FnMut(&mut Kernel, Pending<'_>, Request) -> Result<Option<String>, String>,
    ) -> Result<Option<Attempt>, String> {
        self.follow_inner(left, false, Some((reserve, claims)), |k, goal| match goal {
            Obligation::Fill(pending, request) => step(k, pending, request),
            Obligation::Queries(..) => unreachable!(),
        })
    }

    fn follow_inner(
        &mut self,
        left: &mut usize,
        retain: bool,
        recipient: Option<(usize, &str)>,
        mut step: impl FnMut(&mut Kernel, Obligation<'_>) -> Result<Option<String>, String>,
    ) -> Result<Option<Attempt>, String> {
        let input = &mut *self.input;
        let mut answer = None;
        let start = *left;
        let selection = self.publication.as_deref().map(Publication::mark);
        let result = self.kernel.trying(left, |k| {
            if let Some((reserve, _)) = recipient {
                k.reserve_steps(reserve);
            }
            let mut next;
            let mut owner = self.proposal_owner.clone();
            let mut pending = self.first.as_ref();
            // Declaration atoms are appended in order. Keep only their
            // identities, never reduced values from a rewound pool.
            let mut prior = Vec::new();
            while let Some(b) = pending {
                let text = k
                    .in_proposal(owner.take(), |k| {
                        step(
                            k,
                            Obligation::Fill(
                                Pending {
                                    input,
                                    binding: b,
                                    prior: &prior,
                                },
                                b.request,
                            ),
                        )
                    })
                    .map_err(|e| input.failure(b.line, e))?;
                let Some(text) = text else { return Ok(None) };
                let (term, text) = input
                    .accept(k, b, text)
                    .map_err(|e| input.failure(b.line, e))?;
                // A %find name is installed only after a checked
                // counterexample. Every success must install that name.
                let msg = match input.finish(k, b, term, &text) {
                    Ok(msg) => msg,
                    Err(CheckError::Source(reason)) => {
                        answer = Some(Attempt::Malformed(input.failure(b.line, reason)));
                        return Ok(None);
                    }
                    Err(e) => return Err(input.failure(b.line, e.into())),
                };
                if self.verbose {
                    input.reports.push((b.line, msg));
                } else if let Some(record) = self.record.as_deref_mut() {
                    record.fills.push_back(text);
                    record.checked(input, k, msg);
                }
                let binding = match input.advance(
                    k,
                    self.verbose,
                    self.publication.as_deref_mut(),
                    self.record.as_deref_mut(),
                ) {
                    Ok(Some(binding)) => binding,
                    Ok(None) => break,
                    Err(CheckError::Source(reason)) => {
                        answer = Some(Attempt::Malformed(reason));
                        return Ok(None);
                    }
                    Err(CheckError::Mismatch(reason)) => {
                        answer = Some(Attempt::Rejected(reason));
                        return Ok(None);
                    }
                    Err(CheckError::Other(reason)) => return Err(reason),
                };
                if b.scalar() {
                    k.tick()?;
                    prior.push(k.lookup(&b.name)?);
                }
                next = binding;
                pending = Some(&next);
            }
            cursor::finalize(input, k, |input, k| {
                if let Some(publication) = &mut self.publication {
                    answer = Some(Attempt::Accepted(publication.finish(input, k)?));
                    return Ok(retain.then_some(()));
                }
                let mut text = input.certificates.clone();
                if let Some((_, claims)) = recipient {
                    if self.queries {
                        // Check number, order, statements and proofs
                        // exactly as for a supplied text certificate.
                        input.check_certificate(k, claims, false)?;
                    } else {
                        input.lower_search(k)?;
                        let mut proof = Parser::new(claims)?;
                        proof.scope = input.scope.clone();
                        proof.run(k, false)?;
                    }
                    text.push_str(claims);
                } else if self.queries {
                    input.finish_program(k)?;
                    let Some(queries) =
                        step(k, Obligation::Queries(&mut input.program, &input.objects))?
                    else {
                        return Ok(None);
                    };
                    text.push_str(&queries);
                } else {
                    input.lower_search(k)?;
                }
                answer = Some(Attempt::Accepted(text));
                Ok(retain.then_some(()))
            })
        });
        if !matches!(result, Ok(Some(()))) {
            if let (Some(publication), Some(mark)) = (&mut self.publication, selection) {
                publication.restore(mark);
            }
            if let Some(record) = self.record.as_deref_mut() {
                record.reject();
            }
            self.prefix.restore(input, self.kernel);
            if retain {
                self.kernel.charge(start - *left);
            }
        }
        if *left == 0 {
            return Ok(None);
        }
        self.kernel.check_budget()?;
        result?;
        Ok(answer)
    }
}

// Only a complete path can install checked editor rows. When every
// path fails, retain just the spellings needed to diagnose the longest
// checked prefix at its original source locations.
#[derive(Default)]
struct Recording {
    first: usize,
    rows: Vec<Checked>,
    fills: VecDeque<String>,
    longest: usize,
    recovery: VecDeque<String>,
}

impl Recording {
    fn checked(&mut self, p: &Parser, k: &Kernel, report: String) {
        let first = self.rows.last().map_or(self.first, |row| row.end);
        self.rows.push(Checked::capture(p, k, first, report));
    }

    fn reject(&mut self) {
        if self.rows.len() > self.longest {
            self.longest = self.rows.len();
            std::mem::swap(&mut self.fills, &mut self.recovery);
        }
        self.rows.clear();
        self.fills.clear();
    }
}

impl Prefix {
    pub(super) fn check_suffix(
        &mut self,
        input: &mut Parser,
        search: &mut super::EditorSearch<'_>,
    ) -> Result<Option<String>, String> {
        let first = input.at;
        let k = &mut self.kernel;
        let report = match input.start(k)? {
            Declaration::Checked(report) => report,
            Declaration::Await(b) => {
                if self.recovery.is_none() && !matches!(b.request, Request::Contrapose(_)) {
                    self.choice = Some(self.cursor);
                    let mut record = Recording {
                        first,
                        ..Recording::default()
                    };
                    let result = search(Synthesis {
                        proposal_owner: None,
                        prefix: cursor::Checkpoint::capture(input, k),
                        input,
                        kernel: k,
                        first: Some(b.clone()),
                        verbose: false,
                        queries: false,
                        publication: None,
                        record: Some(&mut record),
                    });
                    k.check_budget()?;
                    match result {
                        Ok(()) if record.rows.is_empty() => {
                            return Err("expected a completed editor path".into());
                        }
                        Ok(()) => {
                            self.declarations.append(&mut record.rows);
                            input.at = first;
                            return Ok(None);
                        }
                        Err(error) if record.recovery.is_empty() => return Err(error),
                        Err(_) => self.recovery = Some(std::mem::take(&mut record.recovery)),
                    }
                }
                let (term, text) = match self.recovery.as_mut().and_then(VecDeque::pop_front) {
                    Some(text) => input.accept(k, &b, text)?,
                    None => input.discover(k, &b, None)?,
                };
                input.finish(k, &b, term, &text)?
            }
        };
        input.lower_search(k)?;
        Ok(Some(report))
    }
}

fn at(line: usize, e: String) -> String {
    format!("replay at line {line}: {e}")
}

impl Parser {
    fn check_certificate(
        &mut self,
        k: &mut Kernel,
        text: &str,
        compile: bool,
    ) -> Result<CertificateResult, String> {
        let mut proof = Certificate::new(text, &self.scope, compile)?;
        proof.entry(k, self)?;
        proof.finish(text)
    }
    fn next_binding(&mut self, k: &mut Kernel) -> Result<Option<Binding>, String> {
        while !self.peek().is_empty() {
            let line = self.tokens[self.at].line;
            if let Declaration::Await(b) = self.start(k).map_err(|e| at(line, e))? {
                return Ok(Some(b));
            }
        }
        self.lower_search(k)?;
        Ok(None)
    }
    fn supply(
        &mut self,
        k: &mut Kernel,
        proof: &mut Certificate,
        b: &Binding,
    ) -> Result<(), GraphError> {
        let term = proof
            .assignment(k, &b.name, b.ty, b.request)
            .map_err(|e| match e {
                GraphError::Limit(e) => GraphError::Limit(at(b.line, e)),
                GraphError::Other(e) => GraphError::Other(at(b.line, e)),
            })?;
        self.finish(k, b, term, "replayed")
            .map_err(|e| at(b.line, e.into()))?;
        Ok(())
    }
}

struct CertificateResult {
    total: usize,
    graph: Option<String>,
}

impl<'a> Certificate<'a> {
    fn new(text: &'a str, scope: &Scope, compile: bool) -> Result<Self, String> {
        let body = text.strip_prefix(evidence::HEADER);
        Ok(Self {
            input: if let Some(body) = body {
                Input::Explicit(evidence::Reader::new(body, scope))
            } else {
                let mut p = Parser::new(text)?;
                p.scope = scope.clone();
                Input::Text(Box::new(p))
            },
            graph: (compile || body.is_some()).then(|| evidence::Graph::new(scope)),
            total: 0,
        })
    }

    fn answers(&mut self, k: &mut Kernel, queries: &[Query]) -> Result<(), GraphError> {
        for q in queries {
            if q.all {
                return Err("an answer cannot establish exhaustive enumeration".into());
            }
            self.query(k, q)?;
        }
        Ok(())
    }

    fn entry(&mut self, k: &mut Kernel, input: &mut Parser) -> Result<(), GraphError> {
        while let Some(b) = input.next_binding(k)? {
            input.supply(k, self, &b)?;
        }
        self.answers(k, &input.program.queries)
    }

    fn finish(self, text: &str) -> Result<CertificateResult, String> {
        if let Input::Text(p) = &self.input {
            if !p.peek().is_empty() {
                return Err("extra certificate material".into());
            }
        }
        if self.total == 0 {
            return Err("no proof obligations".into());
        }
        let graph = self.graph.map(|g| g.text);
        if matches!(self.input, Input::Explicit(_)) && graph.as_deref() != Some(text) {
            return Err("noncanonical or mismatched LF evidence graph".into());
        }
        Ok(CertificateResult {
            total: self.total,
            graph,
        })
    }
}

impl Modules {
    /// Check all imports and the evidence-independent prefix of the entry.
    pub fn statement(&self, source: &str, budget: usize) -> Result<CheckedStatement, String> {
        self.checked(budget)?.statement(source)
    }
}

impl CheckedImports<'_> {
    /// Bind this import revision to exactly one entry chosen by the caller.
    pub fn statement(self, source: &str) -> Result<CheckedStatement, String> {
        let (mut input, mut kernel) = self.enter(source)?;
        let scope = input.scope.clone();
        let requests = match input.next_binding(&mut kernel)? {
            Some(b) => Requests::Bind(b, Box::new(Tail::capture(input))),
            None => Requests::Answers(input.program.queries),
        };
        Ok(CheckedStatement {
            kernel,
            scope,
            requests,
        })
    }

    // A schedule depends on declarations. Queries need no answers unless
    // evidence is supplied, in which case replay checks the entire entry.
    pub(crate) fn projection(
        self,
        source: &str,
        evidence: Option<&str>,
    ) -> Result<(Parser, Kernel), String> {
        let (mut input, mut k) = self.enter(source)?;
        if let Some(text) = evidence {
            input.check_certificate(&mut k, text, false)?;
        } else if let Some(b) = input.next_binding(&mut k)? {
            return Err(at(
                b.line,
                format!("{} requires --evidence CERTIFICATE", b.name),
            ));
        }
        Ok((input, k))
    }

    // The one-shot path consumes its cursor in place, including for
    // multiple dependent bindings. No snapshots or arena copies are needed.
    fn check(
        self,
        source: &str,
        certificate: &str,
        compile: bool,
    ) -> Result<CertificateResult, String> {
        let (mut input, mut k) = self.enter(source)?;
        input.check_certificate(&mut k, certificate, compile)
    }
    pub fn replay(self, source: &str, certificate: &str) -> Result<usize, String> {
        Ok(self.check(source, certificate, false)?.total)
    }
    pub fn compile_proof(self, source: &str, certificate: &str) -> Result<String, String> {
        Ok(self.check(source, certificate, true)?.graph.unwrap())
    }
}

impl CheckedStatement {
    pub const GRAPH_HEADER: &'static str = evidence::HEADER;

    // Each pass starts with exactly the allowance left by the checked
    // source prefix. check_with rewinds the verifier on every outcome.
    // Return the actual work so rejection can be charged before retry.
    pub fn export_graph(&mut self, mut data: String) -> Result<(Attempt, usize), String> {
        let mut spent = 0usize;
        for compile in [true, false] {
            self.kernel.check_budget()?;
            let cap = self.kernel.remaining_steps();
            let mut left = cap;
            let result = self.check_with(&data, compile, &mut left);
            spent = spent.saturating_add(cap - left);
            self.kernel.check_budget()?;
            match result {
                Err(GraphError::Limit(reason)) => return Ok((Attempt::Rejected(reason), spent)),
                Err(GraphError::Other(reason)) => return Err(reason),
                Ok(result) if compile => data = result.graph.ok_or("missing compiled graph")?,
                Ok(_) => (),
            }
        }
        Ok((Attempt::Accepted(data), spent))
    }

    fn check(&mut self, certificate: &str, compile: bool) -> Result<CertificateResult, String> {
        let mut left = self.kernel.remaining_steps();
        self.check_with(certificate, compile, &mut left)
            .map_err(String::from)
    }

    pub(super) fn check_publication(
        &mut self,
        graph: &str,
        producer: &mut Kernel,
    ) -> Result<(), String> {
        let start = producer.available_steps();
        let mut left = start;
        let result = self.check_with(graph, false, &mut left);
        producer.charge(start - left);
        producer.check_budget()?;
        result
            .map(|_| ())
            .map_err(|_| "public implementations do not match supplied signature".into())
    }

    fn check_with(
        &mut self,
        certificate: &str,
        compile: bool,
        left: &mut usize,
    ) -> Result<CertificateResult, GraphError> {
        let mut proof = Certificate::new(certificate, &self.scope, compile)?;
        let read = self.kernel.isolated(left, |k| match &self.requests {
            Requests::Answers(qs) => proof.answers(k, qs),
            Requests::Bind(b, t) => {
                let mut input = t.resume(&self.scope);
                input.supply(k, &mut proof, b)?;
                proof.entry(k, &mut input)
            }
        });
        // A failed read at the verifier cap has no allowance left to
        // establish a verdict. Never reclassify a canonicality failure
        // after a successful read, even if it used the final tick.
        match read {
            Err(GraphError::Other(reason)) if *left == 0 => return Err(GraphError::Limit(reason)),
            other => other?,
        }
        proof.finish(certificate).map_err(GraphError::from)
    }
    /// Check a text certificate or canonical NO-LF-1 graph.
    pub fn replay(&mut self, certificate: &str) -> Result<usize, String> {
        Ok(self.check(certificate, false)?.total)
    }
    /// Check and encode evidence against this exact statement.
    pub fn compile_proof(&mut self, certificate: &str) -> Result<String, String> {
        Ok(self.check(certificate, true)?.graph.unwrap())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf_parse::{compile_proof, replay};

    fn revision(source: &str, value: &str) -> Modules {
        Modules::resolve("main", source, |name| {
            Ok(match name {
                "base" => format!("hidden = {value}"),
                "lib" => "%import base\nresult = base::hidden".into(),
                "spare" => "extra : nat".into(),
                _ => unreachable!(),
            })
        })
        .unwrap()
    }

    #[test]
    fn entry_and_transitive_scope_belong_to_the_verifier() {
        let source = "%import lib\n%import spare\n%synth use : nat";
        let mut statement = revision(source, "7").statement(source, 10_000).unwrap();
        let text = "use = lib::result";
        let graph = statement.compile_proof(text).unwrap();
        let reordered = "%import spare\n%import lib\nextra = 2\n%synth use : nat";
        let mut other = revision(reordered, "7")
            .statement(reordered, 10_000)
            .unwrap();
        assert_eq!(other.compile_proof(text).unwrap(), graph);
        let mut revised = revision(source, "add 3 4")
            .statement(source, 10_000)
            .unwrap();
        assert_eq!(revised.replay(text), Ok(1));
        assert!(revised.replay(&graph).is_err());
        let direct = "%import lib\n%import spare\n%import base\n%synth use : nat";
        let hidden = "use = base::hidden";
        let direct_graph = revision(direct, "7")
            .statement(direct, 10_000)
            .unwrap()
            .compile_proof(hidden)
            .unwrap();
        for input in [
            hidden,
            &direct_graph,
            "other = lib::result",
            "use = use",
            "use = ?",
        ] {
            assert!(statement.replay(input).is_err());
            assert_eq!(statement.compile_proof(&graph).unwrap(), graph);
        }
        let invalid = "%import lib\nbad : void = 0\n%synth use : nat";
        assert!(revision(invalid, "7").statement(invalid, 10_000).is_err());
    }

    #[test]
    fn independent_attempts_resume_the_dependent_suffix() {
        let source = "p : {0 n : nat} -> type\n%query p {1}\n\
            %synth x : nat\n%use lists\na : p {x}\n\
            %find bad through 3 : not ((i : nat) -> lt i 2)\n\
            %synth y : p {x}";
        let modules = Modules::default();
        let good = "x = 1\nbad = counter 3 decide\ny = a\n%check y : p {1}";
        let graph = compile_proof(&modules, source, good, 10_000).unwrap();
        let mut statement = modules.statement(source, 10_000).unwrap();
        let wrong = [
            good.replace("x = 1", "x = 2"),
            good.replace("counter 3", "counter 4"),
            good.replace("y = a", "y = y"),
            good.replace("{1}", "{2}"),
            graph.replace("find bad 3", "find bad 4"),
        ];
        for bad in &wrong {
            let cold = replay(&modules, source, bad, 10_000);
            assert!(cold.is_err(), "accepted {bad}");
            assert_eq!(statement.replay(bad), cold);
            assert_eq!(statement.replay(&graph), Ok(4));
            assert_eq!(statement.compile_proof(good).unwrap(), graph);
        }
    }

    #[test]
    fn exhausted_suffix_cannot_poison_the_next_attempt() {
        let source = "%synth first : nat\n%synth second : nat";
        let mut entry = Modules::default().statement(source, 512).unwrap();
        let text = "first = 1\nsecond = 257";
        let graph = entry.compile_proof(text).unwrap();
        // Charge the large literal *after* installing the first binding.
        let large = graph.replace("num 257", &format!("num {}", "2".repeat(1024)));
        let error = entry.replay(&large).unwrap_err();
        assert!(
            error.contains("line 2") && error.contains("budget"),
            "{error}"
        );
        assert_eq!(entry.replay(text), Ok(2));
        assert_eq!(entry.replay(&graph), Ok(2));
    }

    #[test]
    fn graph_retries_pay_rejected_work_and_reset_the_verifier() -> Result<(), String> {
        let source = "a : type\nx : a\nf : a -> a\n%synth pick : a";
        let large = format!("pick = {}x{}", "f (".repeat(64), ")".repeat(64));
        let small = "pick = x";
        let modules = Modules::default();
        let mut entry = modules.statement(source, 100_000)?;
        let cap = entry.kernel.remaining_steps();
        let mut first = cap;
        let graph = entry.check_with(&large, true, &mut first)?.graph.unwrap();
        let mut second = cap;
        entry.check_with(&graph, false, &mut second)?;
        let compile_cost = cap - first;
        let replay_cost = cap - second;
        let (accepted, spent) = entry.export_graph(large.clone())?;
        assert!(matches!(accepted, Attempt::Accepted(g) if g == graph));
        assert_eq!(spent, compile_cost + replay_cost);
        // Leave too little allowance for the costlier pass. Earlier
        // successful checking cannot make the later trial cheaper.
        let short = compile_cost.max(replay_cost) - 1;
        entry.kernel.charge(cap - short);
        let expected = compile_proof(&modules, source, small, 100_000)?;
        for _ in 0..2 {
            let (attempt, paid) = entry.export_graph(large.clone())?;
            assert!(matches!(attempt, Attempt::Rejected(_)));
            assert_eq!(
                paid,
                short
                    + if compile_cost <= short {
                        compile_cost
                    } else {
                        0
                    }
            );
            assert!(entry.export_graph("pick = missing".into()).is_err());
            let (next, _) = entry.export_graph(small.into())?;
            assert!(matches!(next, Attempt::Accepted(g) if g == expected));
            assert_eq!(entry.kernel.remaining_steps(), short);
        }
        Ok(())
    }

    #[test]
    fn scalar_probe_restores_the_original_cursor() -> Result<(), String> {
        use crate::lf_parse::{Discovery, ScalarTest};
        let text = "p : nat -> type\nseen : p 3\n%synth n : nat\n\
                    late : p 37\n%check late : p n\nnot_reached : missing";
        let mut k = Kernel::new(50_000);
        let mut p = Parser::new(text)?.with_discovery(Discovery {
            produce: |_, _, _| unreachable!(),
            lower: |_, _, _, _, _, _| (),
        });
        let mut walk = p.synthesis(&mut k, false)?.unwrap();
        let start = walk.remaining();
        let at = walk.input.at;
        let prior = walk.input.objects.clone();
        for budget in [1, start, start] {
            let mut left = budget;
            let mut visited = false;
            walk.trial_scalars(&mut left, false, |k, src, tests, _| {
                visited = true;
                assert_eq!(src.objects, prior);
                assert!(k.definition(k.lookup("n")?).is_none());
                assert!(k.declared("late"));
                assert!(!k.declared("not_reached"));
                let [(crate::lf::NAT, tests)] = tests.as_slice() else {
                    panic!("expected one natural slot")
                };
                let [ScalarTest::Equal(word)] = tests.as_slice() else {
                    panic!("expected one direct equation")
                };
                assert_eq!(k.pool().show(*word), "37");
                Ok(())
            })?;
            assert_eq!(visited, budget == start);
            assert!(left < budget);
            assert_eq!(walk.remaining(), start);
            assert_eq!(walk.input.at, at);
            assert_eq!(walk.input.objects, prior);
            assert!(!walk.kernel.declared("n"));
            assert!(!walk.kernel.declared("late"));
        }
        Ok(())
    }

    #[test]
    fn later_probe_checks_the_actual_prefix() -> Result<(), String> {
        use crate::lf_parse::Discovery;
        let text = "%synth n : nat\n%synth m : nat\n%check decide : lt 36 n\n\
                    %check decide : lt 39 m\nnot_reached : missing";
        let mut k = Kernel::new(50_000);
        let mut p = Parser::new(text)?.with_discovery(Discovery {
            produce: |_, _, _| unreachable!(),
            lower: |_, _, _, _, _, _| (),
        });
        let mut walk = p.synthesis(&mut k, false)?.unwrap();
        let mut left = walk.remaining();
        let span = walk.trial_scalars(&mut left, false, |_, _, tests, _| {
            assert!(matches!(tests[0].1.as_slice(), [ScalarTest::Above(_)]));
            assert!(tests[1].1.is_empty());
            Ok(())
        })?;
        assert_eq!(span, 1);
        for (first, limited) in [("37", false), ("36", false), ("37", true), ("37", false)] {
            left = walk.remaining();
            let mut visited = false;
            let mut seen = false;
            walk.follow(&mut left, false, |k, goal| {
                let Obligation::Fill(mut p, _) = goal else {
                    unreachable!()
                };
                if !k.declared("n") {
                    return Ok(Some(first.into()));
                }
                visited = true;
                let prior = k.lookup("n")?;
                let body = k.definition(prior).unwrap();
                if limited {
                    k.charge(k.available_steps() - 1);
                }
                let result = p.trial_scalars(k, |k, src, tests, _| {
                    assert_eq!(src.objects.last(), Some(&prior));
                    let [ScalarTest::Above(word)] = tests[0].1.as_slice() else {
                        panic!()
                    };
                    assert_eq!(k.pool().show(*word), "39");
                    assert!(!k.declared("not_reached"));
                    seen = true;
                    Ok(())
                });
                assert_eq!(result.is_err(), limited);
                assert_eq!(k.definition(prior), Some(body));
                assert!(!k.declared("m"));
                assert_eq!(p.candidates().objects.last(), Some(&prior));
                Ok(None)
            })?;
            assert!(visited);
            assert_eq!(seen, first == "37" && !limited);
            assert!(!walk.kernel.declared("n"));
            assert!(!walk.kernel.declared("m"));
        }
        Ok(())
    }

    #[test]
    fn query_trials_preserve_the_cold_fuel_boundary() {
        let source = "p : nat -> type\na : p 3\n%query p (X+1)";
        let modules = Modules::default();
        let text = "%check a : p 3\n%inputs 2";
        let graph = compile_proof(&modules, source, text, 10_000).unwrap();
        for cert in [text, &graph] {
            let mut lo = 0;
            let mut hi = 10_000;
            while lo + 1 < hi {
                let budget = lo + (hi - lo) / 2;
                let cold = replay(&modules, source, cert, budget);
                match modules.statement(source, budget) {
                    Ok(mut statement) => {
                        assert!(statement.replay("%check a : p 4\n%inputs 3").is_err());
                        for _ in 0..2 {
                            assert_eq!(statement.replay(cert), cold);
                        }
                    }
                    Err(e) => assert_eq!(cold, Err(e)),
                }
                if cold.is_ok() {
                    hi = budget;
                } else {
                    lo = budget;
                }
            }
            assert!(hi < 10_000);
        }
    }
}

#[cfg(all(test, feature = "bench"))]
#[path = "../../tests/bench/bench_statement.rs"]
mod bench_statement;
