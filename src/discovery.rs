//! Search and editor commands of the full frontend. This module is
//! absent from the standalone LF verifier.
use crate::cli::Output;
use crate::decoder::{Completion, Decoder, Mode, Walk};
use crate::lf::{Kernel, Node};
use crate::lf_parse::{
    Attempt, Candidates, Discovery, Modules, Obligation, Parser, Request, Signature,
};
use crate::number::{Pool, Word};
use crate::synth::Depth;
mod hints;
pub(crate) mod queries;

pub enum Export {
    Linear(Option<String>),
    Search,
    Trace,
    Term,
    Witness(String),
}

pub struct HoleEdits {
    pub terms: Vec<(usize, String)>,
    pub end: usize,
}

// Propose exactly one fill on the caller's address. The following
// declaration or query sees the remainder of that same address.
fn fill(
    k: &mut Kernel,
    source: Candidates<'_>,
    request: Request,
    hint: (
        Option<crate::synth::Root<'_>>,
        Option<&mut crate::synth::Cache>,
        Option<&mut crate::solver::Offers>,
    ),
    depth: Depth,
    d: &mut Decoder,
    p: &mut Pool,
) -> Result<Option<String>, String> {
    match request {
        Request::Synthesize { ty, written } => {
            crate::synth::path(k, source, (ty, written), depth, d, p, hint)
        }
        Request::Contrapose(f) => {
            let term = refutation::derive(k, f)?;
            crate::synth::display(k, term).map(Some)
        }
        Request::Find { body, bound } => {
            // Try a counterexample as soon as it is found. Its sibling
            // continues scanning, including when later declarations fail.
            for i in 0..=bound {
                k.tick()?;
                let n = k.push(Node::Num(Word::small(i)));
                let instance = k.subst(body, n)?;
                let target = k.push(Node::Not(instance));
                let normal = k.whnf(target)?;
                if !k.decide(normal)? {
                    continue;
                }
                if i < bound {
                    match d.lf_uniform(k, 2, p) {
                        Some(0) => (),
                        Some(_) => continue,
                        None => return Ok(None),
                    }
                }
                let proof = k.push(Node::Decide);
                let term = k.push(Node::Counter(n, proof));
                return Ok(Some(k.render(term, 8)));
            }
            Ok(None)
        }
    }
}

// An editor preview ends at its declaration. All linked holes therefore
// share a draw, and only the fully checked edit can end the search.
fn preview<T>(
    k: &mut Kernel,
    mut path: impl FnMut(&mut Kernel, &mut Decoder, &mut Pool) -> Result<Option<T>, String>,
) -> Result<Option<T>, String> {
    let mut solution = None;
    let mut failure = None;
    crate::decoder::explore(
        &Walk::ordinary(),
        &mut Pool::new(),
        k.remaining_steps(),
        false,
        None,
        |d, p, left| {
            // Preview uses the ordinary scheduler without a depth option.
            d.progressive = true;
            let start = *left;
            let mut proposal = None;
            let mut rejected = None;
            let result = k.trial(left, |k| {
                match path(k, d, p) {
                    Ok(Some(value)) => {
                        proposal = Some(value);
                        return Ok("solved\n".to_string());
                    }
                    Ok(None) => (),
                    Err(error) => {
                        rejected = Some(error);
                    }
                }
                Ok("no_answer\n".to_string())
            });
            k.charge(start - *left);
            k.check_budget()?;
            if d.available(*left) == 0 {
                return Ok("budget_exhausted\n".into());
            }
            if d.deferred {
                return Ok("no_answer\n".into());
            }
            if failure.is_none() {
                failure = rejected;
            }
            solution = proposal;
            result
        },
    )?;
    match (solution, failure) {
        (None, Some(error)) => Err(error),
        (solution, _) => Ok(solution),
    }
}

pub fn parser(src: &str) -> Result<Parser, String> {
    Ok(Parser::new(src)?.with_discovery(Discovery {
        produce: |k, source, request| {
            preview(k, |k, d, p| {
                fill(
                    k,
                    source,
                    request,
                    (None, None, None),
                    Depth::default(),
                    d,
                    p,
                )
            })?
            .ok_or_else(|| "unresolved: no inhabitant found within the synthesis bound".into())
        },
        lower: crate::jit::lower,
    }))
}

// Static consumers inspect the checked signature. Queries must lower
// successfully, but their answers are outside this operation.
pub fn run(
    input: &mut Parser,
    k: &mut Kernel,
    verbose: bool,
    depth: Option<Depth>,
) -> Result<(), String> {
    let budget = k.remaining_steps();
    discover(input, k, None, false, verbose, depth, budget)?;
    Ok(())
}

struct Evaluation<'a> {
    // Public first-answer discovery may prioritize a live continuation.
    // Publication and receiver checks keep their own search policy.
    advise: bool,
    receiver: Option<Receiver<'a>>,
    output: &'a Output,
    graph: Option<&'a mut dyn FnMut() -> Result<crate::lf_parse::CheckedStatement, String>>,
}

pub fn entry<'a>(
    input: &mut Parser,
    k: &mut Kernel,
    output: &'a Output,
    jit: bool,
    graph: Option<&'a mut dyn FnMut() -> Result<crate::lf_parse::CheckedStatement, String>>,
    depth: Option<Depth>,
    budget: usize,
) -> Result<Option<String>, String> {
    let verbose = matches!(output, Output::Normal);
    if matches!(output, Output::Anf | Output::JitProof) {
        run(input, k, verbose, depth)?;
        return Ok(None);
    }
    discover(
        input,
        k,
        Some(Evaluation {
            advise: matches!(output, Output::Normal | Output::Proof(_) | Output::Witness),
            output,
            graph,
            receiver: None,
        }),
        jit,
        verbose,
        depth,
        budget,
    )
}

// One address spans every obligation. A failed declaration, dependent
// request or requested query rejects only the interval read so far.
fn discover(
    input: &mut Parser,
    k: &mut Kernel,
    task: Option<Evaluation<'_>>,
    jit: bool,
    verbose: bool,
    depth: Option<Depth>,
    budget: usize,
) -> Result<Option<String>, String> {
    let answers_for = task.as_ref().map(|t| t.output);
    let queries = input.has_queries();
    let all_queries = answers_for.is_some() && input.has_all_queries();
    // A ranked census has a single public key. An explicit depth
    // still requires a real synthesis request in the source.
    let request = if depth.is_none()
        && matches!(answers_for,
            Some(Output::Decode { walk, .. }) if !matches!(walk.mode, Mode::Ordinary | Mode::Answers)
        ) {
        input.query_walk(k)?
    } else {
        input.synthesis(k, verbose)?
    };
    let Some(request) = request else {
        if depth.is_some() {
            return Err("--synth-depth requires a %synth request".into());
        }
        if matches!(answers_for, Some(Output::Decode { walk, .. }) if !matches!(walk.mode, Mode::Ordinary))
            && !queries
        {
            return Err("bit search expects one query or a %synth request".into());
        }
        return Ok(None);
    };
    let budget = match answers_for {
        Some(Output::Decode { walk, .. }) if !matches!(walk.mode, Mode::Ordinary) => {
            Budget::Search(budget)
        }
        Some(_) if queries => Budget::Search(budget),
        _ => Budget::Shared(budget),
    };
    drive(
        request,
        task,
        jit,
        depth,
        budget,
        !queries && answers_for.is_none(),
        all_queries,
    )
}

// Editor entries record checked marks and lower the source rows without
// executing queries or projecting a program for a downstream consumer.
pub fn editor(request: crate::lf_parse::Synthesis<'_>) -> Result<(), String> {
    let budget = Budget::Shared(request.remaining());
    drive(request, None, false, None, budget, false, false).map(|_| ())
}

pub fn publish(
    mut input: Parser,
    mut k: Kernel,
    verifier: &Modules,
    signature: &str,
) -> Result<String, String> {
    let Some(request) = input.publication(&mut k, verifier, signature)? else {
        let (_, _, certificates) = input.into_program();
        return Ok(certificates);
    };
    let budget = request.remaining();
    let graph = Output::Proof(crate::cli::ProofFormat::Graph);
    drive(
        request,
        Some(Evaluation {
            advise: false,
            output: &graph,
            receiver: None,
            graph: None,
        }),
        false,
        None,
        Budget::Shared(budget),
        false,
        false,
    )?
    .ok_or_else(|| "missing publication graph".into())
}

// Only the first declaration prefix is stable across attempts. Each
// side of a certification has its own checked prefix and owned values.
struct ScalarOffers {
    first: crate::solver::OfferRun,
    covered: usize,
}

impl ScalarOffers {
    fn prepare(
        request: &mut crate::lf_parse::Synthesis<'_>,
        budget: &mut usize,
        retain: bool,
    ) -> Result<Self, String> {
        let mut first = crate::solver::OfferRun::default();
        let covered = if request.has_tail() {
            request.trial_scalars(budget, retain, |k, source, tests, earlier| {
                first = crate::solver::OfferRun::prepare(k, source, tests, earlier, false)?;
                Ok(())
            })?
        } else {
            usize::MAX
        };
        Ok(Self { first, covered })
    }

    fn cursor(&mut self) -> ScalarCursor<'_> {
        ScalarCursor {
            first: &mut self.first,
            next: self.covered,
            later: None,
            start: 0,
        }
    }
}

struct ScalarCursor<'a> {
    first: &'a mut crate::solver::OfferRun,
    next: usize,
    later: Option<crate::solver::OfferRun>,
    start: usize,
}

impl ScalarCursor<'_> {
    // Reach later comparisons only in this trial's checked signature.
    // Resolve each offer against the lexical inventory at its own fill.
    fn advance(
        &mut self,
        k: &mut Kernel,
        pending: &mut crate::lf_parse::Pending<'_>,
        slot: usize,
    ) -> Result<(&mut crate::solver::OfferRun, usize), String> {
        if slot == self.next {
            let mut run = crate::solver::OfferRun::default();
            let span = pending.trial_scalars(k, |k, source, tests, earlier| {
                run = crate::solver::OfferRun::prepare(k, source, tests, earlier, true)?;
                Ok(())
            })?;
            self.later = Some(run);
            self.start = slot;
            self.next += span;
        }
        Ok((self.later.as_mut().unwrap_or(self.first), slot - self.start))
    }
}

enum Budget {
    Shared(usize),
    Search(usize),
}

fn drive(
    mut request: crate::lf_parse::Synthesis<'_>,
    mut task: Option<Evaluation<'_>>,
    jit: bool,
    depth: Option<Depth>,
    budget: Budget,
    project: bool,
    all_queries: bool,
) -> Result<Option<String>, String> {
    let advise = !all_queries && task.as_ref().is_some_and(|t| t.advise);
    let answers_for = task.as_ref().map(|t| t.output);
    let mut verifier = task.as_mut().and_then(|task| task.receiver.take());
    let mut graph = task
        .and_then(|task| task.graph)
        .map(|build| build())
        .transpose()?;
    let output = answers_for.unwrap_or(&Output::Normal);
    let (walk, proof) = match output {
        Output::Decode { walk, proof } => (walk, proof.is_some()),
        _ => (
            &Walk::ordinary(),
            matches!(output, Output::Proof(_) | Output::Certify(_)),
        ),
    };
    let ordinary = matches!(walk.mode, Mode::Ordinary);
    let all = !proof && all_queries;
    let mut census =
        matches!(walk.mode, Mode::Answers).then(|| crate::decoder::Mixed::new(proof, walk.log));
    // Combined CLI search starts at a separately checked prefix.
    // Debit the walk for every continuation, including failed trials.
    // Return only owned answers so that no trial can change the prefix
    // or transfer the search balance back to the LF checker.
    let (mut budget, retain) = match budget {
        Budget::Shared(n) => (request.remaining().min(n), !all && graph.is_none()),
        Budget::Search(n) => (n, false),
    };
    let header = if graph.is_some() {
        crate::lf_parse::CheckedStatement::GRAPH_HEADER.to_owned()
    } else {
        request.proof_header()
    };
    let tail = request.has_tail();
    let literal_budget = budget;
    let mut offers = if census.is_none() {
        ScalarOffers::prepare(&mut request, &mut budget, retain)?
    } else {
        ScalarOffers {
            first: crate::solver::OfferRun::default(),
            covered: usize::MAX,
        }
    };
    let mut hints = hints::Hints::default();
    let advise = ordinary && tail && advise;
    let mut rejected = None;
    let mut export_error = None;
    let mut mismatch = None;
    let mut accepted = false;
    let mut requested = false;
    let mut answers = None;
    let mut queried = false;
    let mut supplied = false;
    let mut cache = crate::synth::Cache::default();
    if ordinary && !all {
        request.enable_resume();
    }
    let mut incomplete = false;
    let bounded = !proof && matches!(walk.mode, Mode::Tree(_));
    let (result, completion) = crate::decoder::explore(
        walk,
        &mut Pool::new(),
        budget,
        census.is_some() || all || bounded,
        (census.is_none() && (proof || ordinary && !all)).then_some(header.as_str()),
        |d, p, left| {
            d.combined = true;
            if all && matches!(walk.mode, Mode::Ordinary | Mode::Draw | Mode::Luby(_)) {
                d.bound_literals(literal_budget);
            }
            let mut reply = None;
            let mut source_error = None;
            let mut key = None;
            let mut bound = None;
            let mut enabled = advise;
            // One cursor owns this append-only declaration prefix.
            // Scalar probes restore it before the next candidates call.
            let mut catalog = crate::relational::Catalog::default();
            let mut slot = 0;
            let mut scalars = offers.cursor();
            let attempt = request.follow(left, retain, |k, goal| match goal {
                Obligation::Fill(mut pending, request) => {
                    let (current, index) = scalars.advance(k, &mut pending, slot)?;
                    let source = pending.candidates();
                    let synthesis = matches!(request, Request::Synthesize { .. });
                    requested |= synthesis;
                    d.progressive = synthesis && ordinary && !all && depth.is_none();
                    enabled = enabled
                        && synthesis
                        && !k.has_classes()
                        && hints.contiguous(slot, source.objects.len());
                    let hint = enabled
                        .then(|| hints.hint(k, budget, source, slot))
                        .flatten();
                    let root = advise.then_some(crate::synth::Root {
                        preferred: hint,
                        catalog: &mut catalog,
                    });
                    let continuation =
                        (ordinary && !all && slot == 0 && synthesis && !k.has_classes())
                            .then_some(&mut cache);
                    let mut local = None;
                    let extra = current.at(k, source, request, index, &mut local)?;
                    let proposal = fill(
                        k,
                        source,
                        request,
                        (root, continuation, extra),
                        depth.unwrap_or_default(),
                        d,
                        p,
                    )?;
                    if enabled
                        && proposal.is_none()
                        && !d.deferred
                        && d.pending == 0
                        && !d.incomplete
                    {
                        if let Request::Synthesize { ty, .. } = request {
                            hints.miss(k, budget, source, hints::Demand::Fill(ty), slot, d);
                        }
                    }
                    slot += 1;
                    supplied |= proposal.is_some();
                    Ok(proposal)
                }
                Obligation::Queries(program, objects) => {
                    if answers_for.is_none() {
                        return Ok(Some(String::new()));
                    }
                    crate::prepare_queries(k, program, jit, false)?;
                    queried = true;
                    if let Some(table) = &mut census {
                        table.check(k, program)?;
                        bound = table.bound(k, program, objects)?;
                    }
                    let result = match queries::path(k, program, objects, d, p, output, None)? {
                        queries::Path::Answer(text) => Some(text),
                        queries::Path::Malformed(reason) => {
                            source_error = Some(reason);
                            return Ok(None);
                        }
                        queries::Path::Miss(n) => {
                            if enabled
                                && !d.deferred
                                && d.pending == 0
                                && !d.incomplete
                                && hints.contiguous(slot, objects.len())
                            {
                                let source = Candidates {
                                    objects,
                                    scope: &program.scope,
                                };
                                let reached = hints::Demand::Queries(&program.queries[..n]);
                                hints.miss(k, budget, source, reached, slot, d);
                            }
                            None
                        }
                    };
                    if let (Some(table), Some(claim)) = (&census, &result) {
                        key = Some(table.key(k, &program.queries[0], claim)?);
                    }
                    if let (Output::Certify(_), Some(claims)) = (output, &result) {
                        let receiver =
                            verifier.as_mut().ok_or("missing certification signature")?;
                        match receiver.verify(k, claims, d, p)? {
                            Some(Attempt::Accepted(text)) => reply = Some(text),
                            Some(Attempt::Rejected(reason)) => return Err(reason),
                            Some(Attempt::Malformed(reason)) => {
                                source_error = Some(reason);
                                return Ok(None);
                            }
                            None => return Ok(None),
                        }
                    } else if ordinary && !matches!(output, Output::Proof(_)) {
                        reply = result.clone();
                    }
                    Ok(result)
                }
            });
            if let Some(reason) = source_error {
                return Err(reason);
            }
            if attempt.is_err() {
                request.check_budget()?;
            }
            if d.available(*left) == 0 {
                return Ok("budget_exhausted\n".into());
            }
            if d.deferred {
                // The scheduler still owns this interval. Do not
                // publish a diagnostic from a suspended attempt.
                return Ok("no_answer\n".into());
            }
            // A successful continuation can still leave an earlier query
            // incomplete. Only finished probes own a coverage result.
            if d.pending == 0 && (d.incomplete || d.uncovered && (ordinary || census.is_some())) {
                if census.is_some() {
                    return Err("unresolved branch in answer enumeration".into());
                }
                incomplete = true;
            }
            // A first answer may come from another interval. An
            // enumeration cannot silently omit an unprintable answer.
            let attempt = if let Some(reason) = d.rejected.take() {
                if bounded {
                    d.unresolved();
                    Ok(None)
                } else {
                    if all || census.is_some() {
                        return Err(reason);
                    }
                    export_error.get_or_insert_with(|| reason.clone());
                    Err(reason)
                }
            } else {
                attempt
            };
            // The complete source must accept the graph before this
            // interval can end the walk. Rejected candidates have
            // already rewound, including any earlier bindings.
            let attempt = match (&mut graph, attempt) {
                (Some(checker), Ok(Some(Attempt::Accepted(text)))) => {
                    let (result, cost) = checker.export_graph(text)?;
                    request.check_budget()?;
                    if let Attempt::Rejected(reason) = &result {
                        export_error.get_or_insert_with(|| reason.clone());
                        d.charge_rejection(left, cost);
                    }
                    Ok(Some(result))
                }
                (_, result) => result,
            };
            let attempt = match attempt {
                Ok(Some(Attempt::Malformed(reason))) => return Err(reason),
                Ok(Some(Attempt::Rejected(reason))) if census.is_some() => {
                    rejected.get_or_insert(reason);
                    Ok(None)
                }
                // A checked counterexample rejects this address. An
                // open scalar search cannot reject the whole problem.
                Ok(Some(Attempt::Rejected(reason))) if ordinary => {
                    mismatch.get_or_insert(reason);
                    Ok(None)
                }
                Ok(Some(Attempt::Rejected(reason))) | Err(reason) => Err(reason),
                Ok(Some(Attempt::Accepted(text))) => Ok(Some(text)),
                Ok(None) => Ok(None),
            };
            // Pending addresses and watchdog yields still belong to the
            // scheduler. Charge a completed interval only after follow
            // has accepted the entire declaration and query sequence.
            if let Some(table) = &mut census {
                if d.pending != 0 {
                    return Ok("no_answer\n".into());
                }
                let text = attempt?;
                let row = match (&text, key) {
                    (Some(text), Some(key)) => Some((key, text.as_str())),
                    (None, None) => None,
                    _ => return Err("incomplete checked answer".into()),
                };
                table.record(d, row, bound)?;
                // Even trace output must not publish an unselected proof.
                return Ok(if text.is_some() {
                    "checked\n"
                } else {
                    "no_answer\n"
                }
                .into());
            }
            match attempt {
                Ok(Some(text)) => {
                    d.answered = true;
                    accepted = true;
                    if let Some(reply) = reply {
                        answers.get_or_insert_with(String::new).push_str(&reply);
                    }
                    Ok(text)
                }
                _ if d.pending != 0 => Ok("no_answer\n".into()),
                _ if d.incomplete => {
                    incomplete = true;
                    Ok(if ordinary {
                        "no_answer\n"
                    } else {
                        "unresolved\n"
                    }
                    .into())
                }
                Err(reason) => {
                    let first = rejected.get_or_insert(reason);
                    if matches!(walk.mode, Mode::Address(_)) {
                        return Ok(format!("rejected: {first}\n"));
                    }
                    Ok("no_answer\n".into())
                }
                Ok(None) => Ok("no_answer\n".into()),
            }
        },
    )?;
    incomplete |= completion == Completion::Open;
    // A census reaches the query after all declarations, even when it
    // produces no keys. It does not set the first-answer flag.
    if depth.is_some() && !requested && (accepted || census.is_some() && queried) {
        return Err("--synth-depth requires a %synth request".into());
    }
    if let Some(table) = census {
        if completion == Completion::Cutoff || !result.is_empty() {
            return Err(result.trim().into());
        }
        // A rejected declaration can precede the query itself. Without
        // any checked query signature there is no answer set to sample.
        if !queried {
            return Err(rejected.unwrap_or_else(|| {
                format!("no candidate reached the query after {}", request.name())
            }));
        }
        return match table.draw(walk.seed)? {
            Some(answer) => Ok(Some(answer)),
            None if proof => Err("no_answer".into()),
            None => Ok(Some("no_answer\n".into())),
        };
    }
    if !accepted {
        if completion == Completion::Cutoff {
            if ordinary {
                return Err("LF step budget exhausted".into());
            }
            if proof {
                return Err(result.trim().into());
            }
        } else if let Some(reason) = export_error.filter(|_| !matches!(walk.mode, Mode::Address(_)))
        {
            return Err(reason);
        } else if ordinary {
            if let Some(reason) = rejected {
                return Err(reason);
            }
            if !incomplete {
                if let Some(reason) = mismatch {
                    return Err(reason);
                }
            }
            if queried && proof {
                return Err("unresolved: no ground certificate found".into());
            }
            return Err(format!(
                "unresolved: no inhabitant found within the synthesis bound for {}",
                request.name()
            ));
        } else if completion == Completion::Empty && (tail && !supplied || rejected.is_some()) {
            return Err(rejected.unwrap_or_else(|| {
                format!(
                    "no candidate reached the declarations after {}",
                    request.name()
                )
            }));
        } else if matches!(walk.mode, Mode::Address(_)) && rejected.is_some() || proof {
            return Err(result.trim().into());
        }
    }
    if project {
        request.project()?;
    }
    if ordinary && all && (completion == Completion::Cutoff || incomplete) {
        answers
            .get_or_insert_with(String::new)
            .push_str(if completion == Completion::Cutoff {
                "budget_exhausted\n"
            } else {
                "unresolved\n"
            });
    }
    Ok(if ordinary && !matches!(output, Output::Proof(_)) {
        answers
    } else {
        Some(result)
    })
}

pub fn suggestions(
    src: &str,
    first: usize,
    hole: usize,
    modules: &Modules,
    stop: &crate::lf::Interrupt,
    previews: Option<&mut crate::lf_parse::Previews<'_>>,
) -> Result<Option<HoleEdits>, String> {
    let mut parser = parser(src)?;
    if let Some(cursor) = previews {
        if let Some(result) = cursor.at(first, &mut parser, |p, k| {
            p.at = first;
            suggest(k, p, first, hole)
        }) {
            return result;
        }
    }
    let mut k = Kernel::new(1_000_000);
    k.set_interrupt(stop);
    modules.prepare(&mut parser, &mut k)?;
    suggest(&mut k, &mut parser, first, hole)
}

fn suggest(
    k: &mut Kernel,
    parser: &mut Parser,
    first: usize,
    hole: usize,
) -> Result<Option<HoleEdits>, String> {
    let Some(input) = parser.incomplete(first, hole, k)? else {
        return Ok(None);
    };
    let markers = &input.markers;
    let path = |k: &mut Kernel,
                d: &mut crate::decoder::Decoder,
                p: &mut Pool|
     -> Result<Option<HoleEdits>, String> {
        let mut slots: Vec<_> = markers.iter().map(|&(_, m)| (m, None)).collect();
        let mut terms = Vec::new();
        // Source and proposed applications share one raw term arena.
        // Reconstruct the brace marks afresh for each trial.
        let mut written = input.written.clone();
        for (i, &(token, m)) in markers.iter().enumerate() {
            let goal = crate::elab::inspect(k, &input, m, &slots, &written)?;
            let draw = (&mut *d, &mut *p);
            let Some(solution) = crate::synth::fill(
                k,
                input.candidates,
                goal,
                draw,
                i + 1 < markers.len(),
                &mut written,
            )?
            else {
                return Ok(None);
            };
            slots[i].1 = Some(solution.term);
            terms.push((token, solution.text));
        }
        crate::elab::filled(k, &input, &slots, &written)?;
        Ok(Some(HoleEdits {
            terms,
            end: input.end,
        }))
    };
    preview(k, path)
}

pub fn short_problem(input: &mut Parser, k: &mut Kernel, mode: Export) -> Result<String, String> {
    let (name, a) = input.synthesis_goal(k, Signature::Opaque)?;
    if let Export::Linear(path) = mode {
        if !input.objects().is_empty() {
            return Err("linear uniqueness requires a constant-free signature".to_string());
        }
        // Qualified witnesses remain available to LF replay even if the
        // import was not opened and contributed no discovery objects.
        for name in input.scope.values() {
            k.tick()?;
            if !crate::linear::fresh_atom(k, k.lookup(name)?) {
                return Err(
                    "linear uniqueness imports must contain only fresh atomic sorts".into(),
                );
            }
        }
        let input = if let Some(path) = path {
            Some(
                std::fs::read_to_string(path)
                    .map_err(|_| "cannot read linear certificate".to_string())?,
            )
        } else {
            None
        };
        return crate::linear::run(k, a, &name, input.as_deref());
    }
    let term = matches!(mode, Export::Term | Export::Witness(_));
    let public = crate::synth::statement(k, input.objects(), &name, a, term)?;
    match mode {
        Export::Linear(_) => unreachable!(),
        Export::Trace => crate::synth::short_trace(k, input.candidates(), a),
        Export::Search => Ok(public),
        Export::Term => Ok(public.replacen("NO-SEARCH-1", "NO-TERM-1", 1)),
        Export::Witness(path) => {
            let s =
                std::fs::read_to_string(&path).map_err(|_| "cannot read witness".to_string())?;
            let term = input.witness(k, &name, a, &s)?;
            crate::synth::instructions(k, input.objects(), a, term)
        }
    }
}

// Only claim text may cross from the producer into the recipient.
// Its checked declaration prefix persists across attempts.
pub struct Verifier {
    kernel: Kernel,
    source: Parser,
}

struct OpenReceiver<'a> {
    cursor: crate::lf_parse::Synthesis<'a>,
    offers: ScalarOffers,
}

enum Receiver<'a> {
    Fixed(&'a mut Verifier),
    Open(Box<OpenReceiver<'a>>),
}

impl Receiver<'_> {
    fn verify(
        &mut self,
        k: &mut Kernel,
        claims: &str,
        d: &mut Decoder,
        p: &mut Pool,
    ) -> Result<Option<Attempt>, String> {
        match self {
            Self::Fixed(verifier) => {
                let start = k.available_steps();
                let mut left = start;
                let checked = verifier.check(claims, &mut left);
                k.charge(start - left);
                checked?;
                Ok(Some(Attempt::Accepted(claims.to_owned())))
            }
            Self::Open(receiver) => {
                let OpenReceiver { cursor, offers } = receiver.as_mut();
                let mut scalars = offers.cursor();
                let mut slot = 0;
                // Transfer the gross balance. A receiver choice can change
                // the watchdog reserve, including on a rejected trial.
                let start = k.remaining_steps();
                let mut left = start;
                let result = cursor.receive(
                    &mut left,
                    start - k.available_steps(),
                    claims,
                    |k, mut pending, request| {
                        let (current, index) = scalars.advance(k, &mut pending, slot)?;
                        let source = pending.candidates();
                        let mut local = None;
                        let extra = current.at(k, source, request, index, &mut local)?;
                        slot += 1;
                        d.progressive = matches!(request, Request::Synthesize { .. });
                        fill(
                            k,
                            source,
                            request,
                            (None, None, extra),
                            Depth::default(),
                            d,
                            p,
                        )
                    },
                );
                d.restore_slice(k);
                k.charge(start - left);
                result
            }
        }
    }
}

impl Verifier {
    pub fn load(path: &str, fuel: usize) -> Result<Self, String> {
        let signature = Modules::read_source(path)?;
        Self::new(&Modules::load(path, &signature)?, &signature, fuel)
    }

    fn new(modules: &Modules, signature: &str, fuel: usize) -> Result<Self, String> {
        let mut kernel = Kernel::new(fuel);
        let mut source = parser(signature)?;
        modules.prepare(&mut source, &mut kernel)?;
        Ok(Self { kernel, source })
    }

    pub fn discover(
        &mut self,
        input: &mut Parser,
        k: &mut Kernel,
        output: &Output,
        jit: bool,
        budget: usize,
    ) -> Result<Option<String>, String> {
        let receiver = self.source.certification(&mut self.kernel)?;
        let producer = if receiver.is_some() {
            input.certification(k)?
        } else {
            input.synthesis(k, false)?
        };
        let Some(producer) = producer else {
            // No bindings or receiver queries link the proposals. The
            // ordinary query solver can check each candidate directly.
            return Ok(None);
        };
        let (receiver, budget) = match receiver {
            Some(mut cursor) => {
                let mut budget = budget.min(cursor.remaining()).min(producer.remaining());
                let offers = ScalarOffers::prepare(&mut cursor, &mut budget, false)?;
                (
                    Receiver::Open(Box::new(OpenReceiver { cursor, offers })),
                    budget,
                )
            }
            None => (Receiver::Fixed(self), budget),
        };
        let task = Evaluation {
            advise: false,
            output,
            graph: None,
            receiver: Some(receiver),
        };
        let budget = Budget::Shared(budget);
        drive(producer, Some(task), jit, None, budget, false, false)
    }

    fn check(&mut self, claims: &str, left: &mut usize) -> Result<(), String> {
        let mut proof = Parser::new(claims)?;
        proof.scope = self.source.scope.clone();
        self.kernel.trial(left, |k| {
            proof.run(k, false)?;
            Ok(String::new())
        })?;
        if *left == 0 {
            return Err("LF step budget exhausted".into());
        }
        Ok(())
    }

    // Query-only proposals share one recipient allowance. A failed
    // check rolls back all temporary terms but never refunds its steps.
    pub fn review(&mut self, claim: String) -> Result<Attempt, String> {
        let start = self.kernel.remaining_steps();
        let mut left = start;
        let result = self.check(&claim, &mut left);
        self.kernel.charge(start - left);
        self.kernel.check_budget()?;
        Ok(match result {
            Ok(()) => Attempt::Accepted(claim),
            Err(reason) => Attempt::Rejected(reason),
        })
    }
}

#[test]
fn combined_walk_leaves_the_prepared_prefix_intact() -> Result<(), String> {
    let src = "a : type\nx : a\ny : a\n%synth pick : a\np : a -> type\nyes : p y\n%query p pick";
    let fuel = 10_000;
    let mut prefix = Kernel::new(fuel);
    let mut input = parser(src)?;
    let balance = input.synthesis(&mut prefix, false)?.unwrap().remaining();
    for steps in [1, crate::DEFAULT_STEPS] {
        let mut kernel = Kernel::new(fuel);
        let found = entry(
            &mut parser(src)?,
            &mut kernel,
            &Output::Normal,
            true,
            None,
            None,
            steps,
        );
        if steps == 1 {
            assert!(found.unwrap_err().contains("budget exhausted"));
        } else {
            assert_eq!(found?.as_deref(), Some("p pick\n"));
        }
        assert_eq!(kernel.remaining_steps(), balance);
        assert!(kernel.declared("y"));
        assert!(!kernel.declared("pick"));
    }
    Ok(())
}

#[test]
fn certificate_trials_share_only_the_signature_and_the_budget() -> Result<(), String> {
    let fixed = |fuel| -> Result<_, String> {
        let mut verifier = Verifier::new(&Modules::default(), "a : type", fuel)?;
        assert!(verifier
            .source
            .certification(&mut verifier.kernel)?
            .is_none());
        Ok(verifier)
    };
    let mut verifier = fixed(10_000)?;
    let start = verifier.kernel.remaining_steps();
    let bad = "temporary : a\n%check 1 : a\n";
    let result = verifier.review(bad.into())?;
    assert!(matches!(result, Attempt::Rejected(_)));
    assert!(!verifier.kernel.declared("temporary"));
    let remaining = verifier.kernel.remaining_steps();
    assert!(remaining < start);
    let mut short = fixed(10_000)?;
    let cost = start - remaining;
    short.kernel.charge(remaining - cost);
    assert!(matches!(short.review(bad.into())?, Attempt::Rejected(_)));
    let err = short.review(bad.into()).unwrap_err();
    assert!(err.contains("budget exhausted"));
    assert!(!short.kernel.declared("temporary"));
    let stop = crate::lf::Interrupt::default();
    verifier.kernel.set_interrupt(&stop);
    stop.cancel();
    let err = verifier.review("%check 1 : nat\n".into()).unwrap_err();
    assert!(err.contains("cancelled"));
    Ok(())
}

// Structural refutation is only a proposal. The checker validates it
// against the original map under the original parameters and fresh inputs.
mod refutation {
    use crate::lf::{Id, Kernel, Node::*};
    use crate::lf_parse::Contraposition;

    // A forward subterm lives under Γ, x. Backward evidence lives under
    // Γ, [erased x], n, followed by one fresh binder per additive split.
    #[derive(Clone, Copy)]
    struct Scope {
        dependent: bool,
        extra: usize,
    }

    impl Scope {
        fn outer(self, k: &mut Kernel, t: Id) -> Result<Id, String> {
            if self.dependent {
                Ok(t)
            } else {
                k.strengthen(t)?
                    .ok_or_else(|| "refutation captures the linear input".into())
            }
        }
    }

    fn lambda(k: &mut Kernel, f: Id) -> Result<(usize, Id), String> {
        let v = k.whnf(f)?;
        if let Lam(name, b) = k.node(v) {
            return Ok((name, b));
        }
        Err("expected a closed transparent function for contraposition".to_string())
    }

    fn pull(k: &mut Kernel, t: Id, n: Id, scope: Scope) -> Result<Id, String> {
        let v = k.whnf(t)?;
        match k.node(v) {
            Var(0) => Ok(n),
            Proj(l, x) => {
                let w = k.push(Inj(l, n));
                pull(k, x, w, scope)
            }
            Inj(l, x) => {
                let w = k.push(Proj(l, n));
                pull(k, x, w, scope)
            }
            Pair(x, y) => {
                let arg = k.push(Var(0));
                let arm = Scope {
                    extra: scope.extra + 1,
                    ..scope
                };
                let a = pull(k, x, arg, arm)?;
                let b = pull(k, y, arg, arm)?;
                let left = k.lambda("leftEvidence".into(), a);
                let right = k.lambda("rightEvidence".into(), b);
                Ok(k.push(Cases(n, left, right)))
            }
            Cases(s, l, r) => {
                // Each handler has its own linear input. There is no
                // erased copy of that input in the backward context.
                let mut handler = |h| {
                    let f = scope.outer(k, h)?;
                    let (_, t) = lambda(k, f)?;
                    pull(
                        k,
                        t,
                        n,
                        Scope {
                            dependent: false,
                            ..scope
                        },
                    )
                };
                let a = handler(l)?;
                let b = handler(r)?;
                let pair = k.push(Pair(a, b));
                pull(k, s, pair, scope)
            }
            App(f, x) => {
                let x = scope.outer(k, x)?;
                let x = k.weaken(x, scope.extra)?;
                let w = k.push(Counter(x, n));
                pull(k, f, w, scope)
            }
            _ => Err("no structural refutation map for this term".to_string()),
        }
    }

    pub(super) fn derive(k: &mut Kernel, goal: Contraposition) -> Result<Id, String> {
        let mut f = goal.forward;
        let mut names = Vec::new();
        for _ in 0..goal.parameters {
            let (name, t) = lambda(k, f)?;
            names.push(name);
            f = t;
        }
        let (input, t) = lambda(k, f)?;
        if goal.dependent {
            names.push(input);
        }
        let n = k.push(Var(0));
        let scope = Scope {
            dependent: goal.dependent,
            extra: 1,
        };
        let evidence = pull(k, t, n, scope)?;
        let mut term = k.lambda("negative".into(), evidence);
        for name in names.into_iter().rev() {
            term = k.push(Lam(name, term));
        }
        Ok(term)
    }
}

#[test]
fn publication_retries_the_whole_entry() -> Result<(), String> {
    let base = "a : type\nx : a\ny : a\np : a -> type\npy : p y\n";
    let signature = format!("{base}%synth pick : a\n%synth next : p pick");
    let publish = |source: &str, signature: &str| {
        self::publish(
            parser(source)?,
            Kernel::new(100_000),
            &Modules::default(),
            signature,
        )
    };
    // The preferred x cannot support either form of the second binding.
    for next in ["next : p pick = py", "%synth next : p pick"] {
        let source = format!("{base}public %synth pick : a\n%synth hidden : void\npublic {next}");
        let graph = publish(&source, &signature)?;
        assert!(!graph.contains("hidden"));
        assert_eq!(
            crate::lf_parse::replay(&Modules::default(), &signature, &graph, 100_000)?,
            2
        );
    }
    // The producer accepts x, but only y resolves in the recipient.
    let source = "a : type\nx : a\ny : a\npublic %synth pick : a";
    let signature = "a : type\ny : a\n%synth pick : a";
    let graph = publish(source, signature)?;
    assert_eq!(
        crate::lf_parse::replay(&Modules::default(), signature, &graph, 100_000)?,
        1
    );
    assert!(publish("a : type\n%synth y : a\npublic %synth pick : a", signature).is_err());
    assert!(publish(source, "a : type\n%synth pick : a").is_err());
    Ok(())
}

#[test]
fn preview_charges_executed_steps_and_retries_parked_work() -> Result<(), String> {
    let fuel = crate::DEFAULT_STEPS;
    let effort = fuel / 16;
    for alternatives in [1, 2] {
        let mut k = Kernel::new(fuel);
        let mut paid = 0;
        let answer = preview(&mut k, |k, d, p| {
            let child = d.lf_uniform(k, alternatives, p).unwrap();
            // Only the expensive child succeeds. A singleton has no
            // sibling to yield to, so it should execute exactly once.
            for _ in 0..if child == 0 { effort } else { 1 } {
                k.tick()?;
                paid += 1;
            }
            Ok((child == 0).then_some(child))
        })?;
        assert_eq!(answer, Some(0));
        assert_eq!(k.remaining_steps(), fuel - paid);
        if alternatives == 1 {
            assert_eq!(paid, effort);
        } else {
            assert!(paid > effort);
        }
    }
    Ok(())
}

#[test]
fn preview_charges_height_retries_and_honors_cancellation() -> Result<(), String> {
    let fuel = crate::DEFAULT_STEPS;
    for cancel in [false, true] {
        let mut k = Kernel::new(fuel);
        let stop = crate::lf::Interrupt::default();
        k.set_interrupt(&stop);
        let mut spent = 0;
        let result = preview(&mut k, |k, d, p| {
            d.lf_uniform(k, 2, p).unwrap();
            k.tick()?;
            spent += 1;
            if d.defer(0) {
                if cancel {
                    stop.cancel();
                }
                return Ok(None);
            }
            Ok(Some(()))
        });
        if cancel {
            assert!(result.unwrap_err().contains("cancelled"));
        } else {
            assert_eq!(result?, Some(()));
            assert!(spent > 1);
            assert_eq!(k.remaining_steps(), fuel - spent);
        }
    }
    Ok(())
}

#[test]
fn reached_families_follow_each_checked_prefix() -> Result<(), String> {
    // A later higher-order peer changes b, then an alias changes a.
    // The successful lookup for b may stop before reaching that alias.
    let text = "a : type\nx : a\nb : type\nseed : b\n%synth early : b\n\
        higher : (a -o a) -o b\n%synth middle : b\n\
        alias : type = a\nlate : alias\n%synth final : a";
    let mut input = parser(text)?;
    let mut kernel = Kernel::new(crate::DEFAULT_STEPS);
    let mut request = input.synthesis(&mut kernel, false)?.unwrap();
    let mut left = request.remaining();
    for middle in ["seed", "higher (x => x)"] {
        let mut catalog = crate::relational::Catalog::default();
        let mut visits = 0;
        request.follow(&mut left, false, |k, goal| {
            let Obligation::Fill(pending, Request::Synthesize { ty, .. }) = goal else {
                panic!()
            };
            let source = pending.candidates();
            let expected = crate::relational::eligible(k, source, ty)?;
            assert_eq!(expected, visits > 0);
            let normalized = k.whnf(ty)?;
            let family = k.rigid_head(normalized).unwrap();
            assert_eq!(catalog.eligible(k, source, family)?, expected);
            visits += 1;
            Ok(match visits {
                1 => Some("seed".into()),
                2 => Some(middle.into()),
                _ => None,
            })
        })?;
        assert_eq!(visits, 3);
    }
    Ok(())
}
