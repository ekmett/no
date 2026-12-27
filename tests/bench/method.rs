//! Trace the first data step in the actual weak-head evaluator. Rebuild
//! its enclosing eliminations and check that precise term in Lean.
use super::*;
use crate::lf_parse::{events, Modules, Parser, Scope};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

const BUDGET: usize = 100_000;

// The observed step belongs to the input. A negative candidate can
// change the result, but cannot choose what is measured.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage<'a> {
    Root,
    Under,
    Replay,
    Demand,
    Reached { call: &'a str, wrong: &'a str },
    Neutral,
    Opaque,
    Beta,
    Resume,
    Stalled,
    Prefix(usize),
    Pending,
    Partial,
}

impl Stage<'_> {
    fn tag(self) -> &'static str {
        match self {
            Self::Root => "root",
            Self::Under => "under",
            Self::Replay => "replay",
            Self::Demand => "demand",
            Self::Reached { .. } => "reached",
            Self::Neutral => "neutral",
            Self::Opaque => "opaque",
            Self::Beta | Self::Prefix(_) | Self::Pending => "beta",
            Self::Partial => "partial",
            Self::Resume => "resume",
            Self::Stalled => "stalled",
        }
    }
}

enum Alternative<'a> {
    Handler(&'a str),
    StopEarly(&'a str),
    EagerChild(usize),
    Witness(&'a str),
    ChildIndex(&'a str),
    Sibling,
    MissingField,
    Unchanged,
    Normal,
}

#[derive(Default)]
struct Batch {
    data: String,
    groups: usize,
    comparisons: usize,
    blocked: usize,
}

impl Batch {
    fn push(&mut self, tag: &str, n: usize, source: &str, graph: &str, rows: &str) {
        assert_eq!(matches!(tag, "blocked" | "named-stuck"), n == 0);
        self.groups += 1;
        self.comparisons += n;
        self.blocked += usize::from(n == 0);
        write!(self.data, "{tag} {n}\n\n{source}\n\n{graph}\n{rows}\n").unwrap();
    }

    fn finish(self) -> String {
        assert!(self.comparisons > 0 && self.blocked > 0);
        format!(
            "{} {} {}\n\n{}",
            self.groups, self.comparisons, self.blocked, self.data
        )
    }
}

fn graph(k: &mut Kernel, ty: Id, t: Id) -> Result<String, String> {
    let mut g = evidence::Graph::new(&Scope::default());
    let goal = g.root(k, ty)?;
    let value = g.root(k, t)?;
    writeln!(g.text, "bind use {goal} {value}").unwrap();
    Ok(g.text)
}

fn judgment(k: &mut Kernel, text: &str) -> Result<(Id, Id), String> {
    evidence::Reader::new(
        text.strip_prefix(evidence::HEADER).unwrap(),
        &Scope::default(),
    )
    .judgment(k)
    .map_err(String::from)
}

// Record the actual weak-head stack on the way out of the first data
// step. Leading pair selections have already returned by then. An open
// elimination that still awaits the step remains in its context.
#[derive(Clone, Copy)]
pub(in crate::lf) enum Frame {
    Binder(usize),
    Apply(Id),
    Project(bool),
    Cases(Id, Id),
    Subject(Id, Id),
}

impl Frame {
    fn plug(self, k: &mut Kernel, t: Id) -> Id {
        let node = match self {
            Self::Binder(name) => Lam(name, t),
            Self::Apply(x) => App(t, x),
            Self::Project(side) => Proj(side, t),
            Self::Cases(l, r) => Cases(t, l, r),
            Self::Subject(prefix, handlers) => App(k.push(App(prefix, t)), handlers),
        };
        k.push(node)
    }
}

#[derive(Clone)]
pub(in crate::lf) struct Observation {
    prefix: Id,
    value: Id,
    handlers: Id,
    result: Id,
    frames: Vec<Frame>,
}

#[derive(Clone)]
pub(in crate::lf) struct Motion {
    kind: &'static str,
    head: Id,
    args: Vec<Id>,
    returned: usize,
}

impl Kernel {
    pub(super) fn record_case(&mut self, prefix: Id, value: Id, handlers: Id, result: Id) {
        self.observed_case.get_or_insert_with(|| Observation {
            prefix,
            value,
            handlers,
            result,
            frames: Vec::new(),
        });
    }

    // Arm the observer at the exact first dispatch. It can continue
    // when a suspended projection receives this method's result, up
    // to the first waiting case.
    pub(in crate::lf) fn observed_here(&self, t: Id) -> bool {
        self.observed_motion.is_some()
            && self
                .observed_case
                .as_ref()
                .is_some_and(|site| site.result == t && site.frames.is_empty())
    }

    pub(in crate::lf) fn observed_projection(&self) -> bool {
        self.observed_motion.is_some()
            && self
                .observed_case
                .as_ref()
                .is_some_and(|site| site.waiting().is_none())
    }

    pub(in crate::lf) fn record_motion(
        &mut self,
        kind: &'static str,
        head: Id,
        calls: impl Iterator<Item = Id>,
    ) {
        let args = calls
            .map(|id| {
                let App(_, x) = self.node(id) else {
                    unreachable!()
                };
                x
            })
            .collect();
        let returned = self.observed_case.as_ref().unwrap().frames.len();
        self.observed_motion.as_mut().unwrap().push(Motion {
            kind,
            head,
            args,
            returned,
        });
    }

    pub(in crate::lf) fn retain_frame(&mut self, pending: bool, frame: Frame) {
        if pending {
            if let Some(first) = &mut self.observed_case {
                first.frames.push(frame);
            }
        }
    }
}

// The method is always present. Only an actual selection can have a
// subsequent substitution. Keep the two observations distinct.
enum Progress {
    Fired,
    Chosen(Id),
    Substituted {
        arm: Id,
        result: Id,
        resumed: Option<Id>,
    },
}

struct Candidate {
    method: Id,
    progress: Progress,
}

impl Progress {
    fn write(&self, k: &mut Kernel, ty: Id, data: &mut String, method: &str) -> Result<(), String> {
        writeln!(data, "{method}").unwrap();
        let mut emit = |t| -> Result<(), String> {
            writeln!(data, "{}", graph(k, ty, t)?).unwrap();
            Ok(())
        };

        match *self {
            Progress::Fired => (),
            Progress::Chosen(arm) => emit(arm)?,
            Progress::Substituted {
                arm,
                result,
                resumed,
            } => {
                emit(arm)?;
                emit(result)?;
                if let Some(reached) = resumed {
                    emit(reached)?;
                }
            }
        }
        Ok(())
    }
}

struct Trace {
    site: Observation,
    head: Id,
    reached: Id,
    step: Candidate,
}

fn apply(k: &mut Kernel, head: Id, args: &[Id]) -> Id {
    args.iter().fold(head, |f, &x| k.push(App(f, x)))
}

impl Observation {
    fn plug(&self, k: &mut Kernel, t: Id) -> Id {
        self.frames.iter().fold(t, |x, frame| frame.plug(k, x))
    }

    fn waiting(&self) -> Option<(Id, Id)> {
        self.frames.iter().find_map(|frame| match *frame {
            Frame::Subject(f, h) => Some((f, h)),
            _ => None,
        })
    }

    fn candidate(&self, k: &mut Kernel, stage: Stage) -> Result<Candidate, String> {
        Ok(Candidate {
            method: self.plug(k, self.result),
            progress: self.follow(k, stage)?,
        })
    }

    // Recursive hypotheses follow the constructor fields. Reduce one
    // prematurely, then replay the same selected site and caller frames.
    fn early_child(&self, k: &mut Kernel, stage: Stage, which: usize) -> Result<Candidate, String> {
        let (method, mut args) = spine(k, self.result);
        let fields = spine(k, self.value).1.len();
        let child = args[fields..]
            .get_mut(which)
            .ok_or("missing induction hypothesis")?;
        assert_eq!(spine(k, *child).0, spine(k, self.prefix).0);
        let reduced = k.whnf(*child)?;
        assert_ne!(*child, reduced);
        assert!(k.equal(*child, reduced)?);
        *child = reduced;
        let altered = Self {
            result: apply(k, method, &args),
            ..self.clone()
        };
        altered.candidate(k, stage)
    }

    // Work from the same raw method every time, even for a premature
    // prefix. Nothing in the caller's frames supplies a method field.
    fn follow(&self, k: &mut Kernel, stage: Stage) -> Result<Progress, String> {
        if matches!(
            stage,
            Stage::Root | Stage::Under | Stage::Replay | Stage::Demand | Stage::Reached { .. }
        ) {
            return Ok(Progress::Fired);
        }
        let (method, args) = spine(k, self.result);
        assert!(matches!(k.node(method), Proj(..)));
        k.observed_case = None;
        let arm = k.whnf(method)?;
        assert!(k.observed_case.is_none());
        if stage == Stage::Neutral {
            assert_eq!(arm, method);
            return Ok(Progress::Fired);
        }
        assert!(matches!(k.node(arm), Lam(..)));
        let selected = apply(k, arm, &args);
        let chosen = self.plug(k, selected);
        if stage == Stage::Opaque {
            return Ok(Progress::Chosen(chosen));
        }
        let n = match stage {
            Stage::Prefix(n) => n,
            _ => args.len(),
        };
        // A lambda supplied by a substituted field cannot contribute
        // to the prefix visible in the original arm.
        assert!(0 < n && n <= args.len());
        let (front, rest) = args.split_at(n);
        let mut body = arm;
        for _ in front {
            let Lam(_, next) = k.node(body) else {
                assert!(stage == Stage::Partial);
                return Ok(Progress::Chosen(chosen));
            };
            body = next;
        }
        assert!(stage != Stage::Partial);
        if stage == Stage::Pending {
            assert!(self.frames.iter().any(|f| matches!(f, Frame::Apply(_))));
        }
        if matches!(stage, Stage::Resume | Stage::Stalled) {
            // Stop immediately after the last visible binder. A function
            // field can now be the redex demanded by an enclosing case.
            let (&last, prior) = front.split_last().unwrap();
            let prefix = apply(k, arm, prior);
            let partial = k.whnf(prefix)?;
            let Lam(_, tail) = k.node(partial) else {
                return Err("expected the last method binder".into());
            };
            let body = k.subst(tail, last)?;
            let App(focus, _) = k.node(body) else {
                return Err("expected a newly supplied redex".into());
            };
            assert!(matches!(k.node(focus), Lam(..)));
            assert!(k.observed_case.is_none());
            let result = self.plug(k, body);
            let next = trace_step(k, result, Stage::Demand)?;
            assert_eq!(self.waiting(), Some((next.site.prefix, next.site.handlers)));
            return Ok(Progress::Substituted {
                arm: chosen,
                result,
                resumed: Some(next.reached),
            });
        }
        let call = apply(k, arm, front);
        let beta = k.whnf(call)?;
        assert!(k.observed_case.is_none());
        if matches!(stage, Stage::Prefix(_)) {
            if matches!(k.node(body), Lam(..)) {
                assert!(matches!(k.node(beta), Lam(..)));
            } else {
                assert_eq!(spine(k, body).0, spine(k, beta).0);
            }
        }
        let result = apply(k, beta, rest);
        Ok(Progress::Substituted {
            arm: chosen,
            result: self.plug(k, result),
            resumed: None,
        })
    }
}

impl Trace {
    // Keep even the selected projection identical. The kernel may issue
    // fresh addresses when we reinstall the same constructor operands.
    fn shorter(&self, k: &mut Kernel, ty: Id, stage: Stage) -> Result<Id, String> {
        let (Stage::Prefix(n), Progress::Substituted { arm: chosen, .. }) =
            (stage, &self.step.progress)
        else {
            return Err("expected a substituted prefix".into());
        };
        assert!(n > 1);
        let Progress::Substituted { arm, result, .. } =
            self.site.follow(k, Stage::Prefix(n - 1))?
        else {
            return Err("missing shortened substitution".into());
        };
        assert_eq!(graph(k, ty, *chosen)?, graph(k, ty, arm)?);
        Ok(result)
    }
}

// Open the lexical prefix once, then let the evaluator choose the
// first contraction. A neutral projection can discard its progress,
// so retain the head result independently of the recorded frames.
fn trace_head(k: &mut Kernel, mut t: Id) -> Result<(Id, Option<Observation>), String> {
    let mut binders = Vec::new();
    while let Lam(name, body) = k.node(t) {
        binders.push(name);
        t = body;
    }
    k.observed_case = None;
    let mut head = k.whnf(t)?;
    let mut site = k.observed_case.take();
    for name in binders.into_iter().rev() {
        head = k.push(Lam(name, head));
        if let Some(step) = &mut site {
            step.frames.push(Frame::Binder(name));
        }
    }
    Ok((head, site))
}

fn trace_step(k: &mut Kernel, t: Id, stage: Stage) -> Result<Trace, String> {
    let (head, site) = trace_head(k, t)?;
    let site = site.ok_or("no demanded case")?;
    let applied = k.push(App(site.prefix, site.value));
    let call = k.push(App(applied, site.handlers));
    let reached = site.plug(k, call);
    let step = site.candidate(k, stage)?;
    Ok(Trace {
        site,
        head,
        reached,
        step,
    })
}

// The test algebra reconstructs its constructor with the final
// recursive call as its last field. Change only that call in the raw
// contraction, leaving the unreduced handler projection in place.
fn change_child(k: &mut Kernel, raw: Id, answer: Id) -> Result<Id, String> {
    match (k.node(raw), k.node(answer)) {
        (Lam(n, x), Lam(_, y)) => {
            let body = change_child(k, x, y)?;
            Ok(k.push(Lam(n, body)))
        }
        (App(method, x), App(_, y)) => {
            assert!(k.syntax_equal(x, y)?);
            Ok(k.push(App(method, y)))
        }
        _ => Err("expected a final induction hypothesis".into()),
    }
}

fn probe(
    input: &mut Batch,
    signature: &str,
    target: &str,
    lhs: &str,
    expected: &str,
    stage: Stage,
    alternatives: &[Alternative<'_>],
) -> Result<(), String> {
    let modules = Modules::default();
    let source = format!("{signature}\n%synth use : {target}");
    let mut claim = modules.statement(&source, BUDGET)?;
    let before = claim.compile_proof(&format!("use = {lhs}"))?;
    let rows = events::run(&modules, &source, &before, None, BUDGET)?;
    input.push(stage.tag(), alternatives.len(), &source, &before, &rows);

    let mut k = Kernel::new(BUDGET);
    let mut parser = Parser::new(signature)?;
    parser.run(&mut k, false)?;
    let (ty, original) = judgment(&mut k, &before)?;
    k.check_closed(original, ty, true)?;
    let trace = trace_step(&mut k, original, stage)?;
    let raw = trace.step.method;
    let observed = graph(&mut k, ty, trace.reached)?;
    let after = graph(&mut k, ty, raw)?;
    match stage {
        Stage::Reached { call, wrong } => {
            assert_eq!(observed, claim.compile_proof(&format!("use = {call}"))?);
            let wrong = claim.compile_proof(&format!("use = {wrong}"))?;
            assert_eq!(claim.replay(&observed)?, 1);
            assert_eq!(claim.replay(&wrong)?, 1);
            assert_ne!(before, observed);
            assert_ne!(observed, wrong);
            write!(input.data, "{observed}\n{wrong}\n").unwrap();
        }
        Stage::Replay => {
            let output = events::run(&modules, &source, &after, None, BUDGET)?;
            writeln!(input.data, "{output}").unwrap();
        }
        Stage::Root | Stage::Under => (),
        _ => assert_eq!(before, observed),
    }
    trace
        .step
        .progress
        .write(&mut k, ty, &mut input.data, &after)?;
    let answer = parser.witness(&mut k, "use", ty, &format!("use = {expected}"))?;
    let normal = k.normal(original, ty, true)?.term;
    assert!(k.equal(original, answer)? && k.syntax_equal(raw, answer)?);
    assert!(k.syntax_equal(normal, answer)?);
    if let Progress::Substituted {
        result, resumed, ..
    } = trace.step.progress
    {
        let emitted = graph(&mut k, ty, result)?;
        if let Some(reached) = resumed {
            // A newly exposed lambda needs the input annotation. Once
            // the constructor is visible, the reached call replays alone.
            assert!(claim.replay(&emitted).is_err());
            let call = graph(&mut k, ty, reached)?;
            assert_ne!(call, emitted);
            assert_eq!(claim.replay(&call)?, 1);
            assert!(k.equal(reached, answer)?);
        }
        if stage == Stage::Beta {
            assert_eq!(emitted, graph(&mut k, ty, answer)?);
            assert_eq!(claim.replay(&emitted)?, 1);
        } else {
            assert_ne!(emitted, graph(&mut k, ty, answer)?);
            assert!(k.equal(result, answer)?);
        }
    }
    let inline = stage != Stage::Root
        && alternatives
            .iter()
            .any(|a| matches!(a, Alternative::Normal));
    if inline {
        // Projection can lose the annotations of an inline pair.
        assert!(claim.replay(&after).is_err());
    } else if alternatives
        .iter()
        .any(|a| matches!(a, Alternative::Witness(_)))
    {
        assert_eq!(after, graph(&mut k, ty, answer)?);
        assert_eq!(claim.replay(&after)?, 1);
    }
    if !inline
        && !trace.site.frames.is_empty()
        && matches!(stage, Stage::Demand | Stage::Reached { .. })
    {
        // These outputs support the Rust annotator too. Independent
        // output links belong to the ordinary replay comparison.
        events::run(&modules, &source, &after, None, BUDGET)?;
    }
    for alternative in alternatives {
        let mut progress = Progress::Fired;
        let other = match alternative {
            Alternative::Witness(body) => {
                let term = parser.witness(&mut k, "use", ty, &format!("use = {body}"))?;
                let candidate = graph(&mut k, ty, term)?;
                assert_eq!(claim.replay(&candidate)?, 1);
                term
            }
            Alternative::Handler(sibling) | Alternative::StopEarly(sibling) => {
                let other = claim.compile_proof(&format!("use = {sibling}"))?;
                let (alt_ty, alt) = judgment(&mut k, &other)?;
                k.check_closed(alt, alt_ty, true)?;
                let wrong = trace_step(&mut k, alt, stage)?;
                assert_eq!(other, graph(&mut k, alt_ty, wrong.reached)?);
                progress = wrong.step.progress;
                if let Alternative::StopEarly(_) = alternative {
                    let Progress::Substituted { result, .. } = &mut progress else {
                        return Err("missing sibling substitution".into());
                    };
                    *result = trace.shorter(&mut k, ty, stage)?;
                    assert!(k.equal(*result, answer)?);
                } else if let Progress::Substituted { result, .. } = &mut progress {
                    if stage == Stage::Beta {
                        assert_eq!(claim.replay(&graph(&mut k, alt_ty, *result)?)?, 1);
                    } else if stage == Stage::Pending {
                        // Contracting a caller's application is premature.
                        assert_eq!(claim.replay(&graph(&mut k, ty, normal)?)?, 1);
                        *result = normal;
                    } else {
                        assert!(k.equal(*result, alt)?);
                    }
                }
                wrong.step.method
            }
            Alternative::EagerChild(which) => {
                let early = trace.site.early_child(&mut k, stage, *which)?;
                progress = early.progress;
                early.method
            }
            Alternative::Sibling => {
                // Here the subject and handler are the very same DAG
                // node. Alter only the undemanded occurrence instead.
                let (App(f, h), App(g, retained)) = (k.node(original), k.node(raw)) else {
                    return Err("expected handler applications".into());
                };
                let (App(_, s), App(_, value)) = (k.node(f), k.node(g)) else {
                    return Err("expected subject applications".into());
                };
                assert_eq!(s, h);
                assert_eq!(retained, h);
                let wrong = k.push(App(f, value));
                let candidate = graph(&mut k, ty, wrong)?;
                assert_eq!(claim.replay(&candidate)?, 1);
                wrong
            }
            Alternative::ChildIndex(body) => {
                let checked = parser.witness(&mut k, "use", ty, &format!("use = {body}"))?;
                assert_eq!(claim.replay(&graph(&mut k, ty, checked)?)?, 1);
                let changed = change_child(&mut k, raw, checked)?;
                assert!(k.equal(raw, changed)? && k.syntax_equal(changed, checked)?);
                changed
            }
            Alternative::Unchanged => {
                // This neutral projection returns the original root
                // even though its demanded child took a case step.
                let weak = graph(&mut k, ty, trace.head)?;
                assert_eq!(weak, before);
                trace.head
            }
            Alternative::MissingField => {
                let App(prefix, _) = k.node(raw) else {
                    return Err("expected a final field".into());
                };
                let short = graph(&mut k, ty, prefix)?;
                assert!(claim.replay(&short).is_err());
                prefix
            }
            // A projected inline pair can lose an annotation. Even its
            // correct normal form must fail as a one-step output.
            Alternative::Normal => {
                let reduced = graph(&mut k, ty, normal)?;
                assert_eq!(claim.replay(&reduced)?, 1);
                normal
            }
        };
        let other = graph(&mut k, ty, other)?;
        assert_ne!(after, other);
        assert_eq!(
            std::mem::discriminant(&progress),
            std::mem::discriminant(&trace.step.progress)
        );
        progress.write(&mut k, ty, &mut input.data, &other)?;
    }
    Ok(())
}

// A neutral subject blocks its handler. A missing handler leaves even
// a reducible subject untouched. Each term itself has a checked graph.
fn blocked_subjects(input: &mut Batch, token: &str) -> Result<(), String> {
    let signature = format!("{token}\nh : token & token\ng : nat & nat\nopaque : token");
    blocked(
        input,
        &signature,
        &[
            (
                "(nat & nat) -o nat",
                "token_case {nat} (token_case {token} here h)",
                None,
            ),
            (
                "nat",
                "token_case {nat} opaque <token_case {nat} here g, 0>",
                None,
            ),
            (
                "nat",
                "token_case {nat} (fst <opaque, token_case {token} here h>) g",
                None,
            ),
            (
                "(nat & nat) -o nat",
                "fst <token_case {nat} (token_case {token} here h), token_case {nat} here>",
                Some("token_case {nat} (token_case {token} here h)"),
            ),
            (
                "nat",
                "fst <token_case {nat} opaque, token_case {nat} here> g",
                Some("token_case {nat} opaque g"),
            ),
        ],
    )?;
    let wrapped = format!(
        "{token}\n\
        h : token & token\n\
        %data wrapped : type where
          pack : token -o wrapped\n\
        wrap : token -o wrapped\n\
        consume : token -o nat"
    );
    blocked(
        input,
        &wrapped,
        &[
            // The chosen function is opaque. A reducible operand cannot
            // stand in for the constructor on the discarded side.
            (
                "nat",
                "wrapped_case {nat} (fst <wrap, pack> (token_case {token} here h)) consume",
                None,
            ),
            // With no handler, the constructor projection stays suspended.
            (
                "(token -o nat) -o nat",
                "wrapped_case {nat} (snd <wrap, pack> here)",
                None,
            ),
        ],
    )
}

fn blocked(
    input: &mut Batch,
    signature: &str,
    cases: &[(&str, &str, Option<&str>)],
) -> Result<(), String> {
    let modules = Modules::default();
    let mut k = Kernel::new(BUDGET);
    Parser::new(signature)?.run(&mut k, false)?;
    for &(target, term, reduced) in cases {
        let source = format!("{signature}\n%synth use : {target}");
        let mut claim = modules.statement(&source, BUDGET)?;
        let before = claim.compile_proof(&format!("use = {term}"))?;
        let rows = events::run(&modules, &source, &before, None, BUDGET)?;
        let (ty, value) = judgment(&mut k, &before)?;
        k.observed_case = None;
        let weak = k.whnf(value)?;
        assert!(k.observed_case.is_none());
        if let Some(result) = reduced {
            let expected = claim.compile_proof(&format!("use = {result}"))?;
            assert_eq!(graph(&mut k, ty, weak)?, expected);
        } else {
            assert_eq!(weak, value);
        }
        input.push("blocked", 0, &source, &before, &rows);
    }
    Ok(())
}

// Conversion may compute through an erased subject or a nested induction
// in an index. The projected event language permits neither operation.
fn check_induction_boundary(token: &str) -> Result<(), String> {
    let modules = Modules::default();
    let signature = format!(
        "{token}\n\
        %data path : nat -> type where
          start : path 0\n\
        p : nat -> type\n\
        z : p 0\n\
        o : p 1"
    );
    let source = format!("{signature}\n%synth use : p 0");
    let mut claim = modules.statement(&source, BUDGET)?;
    let mut k = Kernel::new(BUDGET);
    Parser::new(&signature)?.run(&mut k, false)?;
    let z = k.lookup("z")?;
    for term in [
        "token_ind (b => p (token_case {nat} b <0,1>)) here <z,o>",
        "path_ind (i b => p i) {token_ind (b => nat) here <0,1>} start z",
    ] {
        let before = claim.compile_proof(&format!("use = {term}"))?;
        assert_eq!(claim.replay(&before)?, 1);
        let (_, value) = judgment(&mut k, &before)?;
        assert_eq!(trace_step(&mut k, value, Stage::Demand)?.head, z);
        assert!(events::run(&modules, &source, &before, None, BUDGET).is_err());
    }
    Ok(())
}

fn constructor_paths(input: &mut Batch) -> Result<(), String> {
    use Alternative::{Normal, Witness};
    // The same Core projection occurs twice. Only the constructor
    // selected inside the scrutinee should lose its pair.
    let pick = "(fst <left, right>)";
    let h = format!("(build {pick})");
    probe(
        input,
        "a : type\n\
        %data box : type where
          left : a -o box
          right : a -o box\n\
        build : (a -o box) -> ((a -o box) & (a -o box))",
        "a -o box",
        &format!("x => box_case {{box}} ({pick} x) {h}"),
        &format!("x => fst {h} x"),
        Stage::Reached {
            call: &format!("x => box_case {{box}} (left x) {h}"),
            wrong: &format!("x => box_case {{box}} ({pick} x) (build left)"),
        },
        &[Witness("x => fst (build left) x")],
    )?;
    // A partial constructor can hide the grade of its type argument.
    // Both identities fit, and each consumes the same recursive child.
    let linear = "branch n (nat -o nat) (u => u)";
    let reusable = "branch n (nat -> nat) (u => u)";
    let fold = "tree_ind (i t => tree i)";
    let algebra = "<leaf, i a field child rec => branch i a field rec>";
    let call = |head: &str| format!("n x => {fold} {{add n 1}} ({head} x) {algebra}");
    let result = |head: &str| format!("n x => {head} ({fold} {{n}} x {algebra})");
    probe(
        input,
        "%data tree : nat -> type where
          leaf : tree 0
          branch : (0 i : nat, 0 a : type) -> a -o tree i -o tree (add i 1)",
        "(0 n : nat) -> tree n -o tree (add n 1)",
        &call(&format!("fst <{linear}, {reusable}>")),
        &result(linear),
        Stage::Reached {
            call: &call(linear),
            wrong: &call(reusable),
        },
        &[Normal, Witness(&result(reusable))],
    )
}

fn projection_paths(input: &mut Batch, token: &str, open: &str) -> Result<(), String> {
    use Alternative::Witness;
    // The subject selection exposes a case and leaves a pending outer
    // method. Choosing the other element still yields a typed call.
    let token_globals = format!("{token}\nh : token & token\ng : nat & nat");
    probe(
        input,
        &token_globals,
        "nat",
        "token_case {nat} (fst <token_case {token} here h, there>) g",
        "token_case {nat} (fst h) g",
        Stage::Reached {
            call: "token_case {nat} (token_case {token} here h) g",
            wrong: "token_case {nat} there g",
        },
        &[Witness("token_case {nat} (snd h) g")],
    )?;
    // These projections have selected a partial operator. The final
    // handler comes from the application outside both pairs.
    probe(
        input,
        &token_globals,
        "nat",
        "fst (snd <here, <token_case {nat} here, token_case {nat} there>>) g",
        "fst g",
        Stage::Reached {
            call: "token_case {nat} here g",
            wrong: "token_case {nat} there g",
        },
        &[Witness("snd g")],
    )?;
    // A completed partial call may itself have to demand its subject.
    // Rebuild its selected prefix, leaving the later handler intact.
    probe(
        input,
        &token_globals,
        "nat",
        "fst <token_case {nat} (token_case {token} here h), token_case {nat} there> g",
        "token_case {nat} (fst h) g",
        Stage::Reached {
            call: "token_case {nat} (token_case {token} here h) g",
            wrong: "token_case {nat} (token_case {token} there h) g",
        },
        &[Witness("token_case {nat} (snd h) g")],
    )?;
    // Selection consumes h exactly once on either side. The trailing
    // linear argument is still pending when the chosen method fires.
    probe(
        input,
        token,
        "((nat -o nat) & (nat -o nat)) -o nat -o nat",
        "h x => snd <token_case {nat -o nat} here h, token_case {nat -o nat} there h> x",
        "h x => snd h x",
        Stage::Reached {
            call: "h x => token_case {nat -o nat} there h x",
            wrong: "h x => token_case {nat -o nat} here h x",
        },
        &[Witness("h x => fst h x")],
    )?;
    // Only the first of two occurrences of one shared projection is
    // forced. The sibling in the handler remains literally untouched.
    let pick = "(fst <stamp_case {stamp} press ink, press>)";
    probe(
        input,
        "%data stamp : type where\n  press : stamp\nink : stamp",
        "stamp",
        &format!("stamp_case {{stamp}} {pick} {pick}"),
        &format!("stamp_case {{stamp}} ink {pick}"),
        Stage::Reached {
            call: &format!("stamp_case {{stamp}} (stamp_case {{stamp}} press ink) {pick}"),
            wrong: &format!("stamp_case {{stamp}} {pick} (stamp_case {{stamp}} press ink)"),
        },
        &[Witness(&format!("stamp_case {{stamp}} {pick} ink"))],
    )?;
    // The inner step is demanded through a selected operator. Both
    // prefixes have the same residual type, but only one was selected.
    probe(
        input,
        &token_globals,
        "nat",
        "fst <token_case {nat}, token_caseDep (b => nat)> (token_case {token} here h) g",
        "token_case {nat} (fst h) g",
        Stage::Reached {
            call: "token_case {nat} (token_case {token} here h) g",
            wrong: "token_caseDep (b => nat) (token_case {token} here h) g",
        },
        &[Witness("token_caseDep (b => nat) (fst h) g")],
    )?;
    // A projected induction operator is completed by a reusable algebra.
    // Both alternatives consume the same linear pair at the same index.
    let arm = "(0 i : nat) -> nat -o nat -o nat";
    let op = "parcel_ind (i b => nat) {add n (add 1 1)}";
    probe(
        input,
        &format!("{open}\nh : ({arm}) & ({arm})"),
        "(0 n : nat) -> nat -o nat -o nat",
        &format!("n x y => snd <{op} (send n x y), {op} (save n y x)> h"),
        "n x y => snd h n y x",
        Stage::Reached {
            call: &format!("n x y => {op} (save n y x) h"),
            wrong: &format!("n x y => {op} (save n x y) h"),
        },
        &[Witness("n x y => snd h n x y")],
    )?;
    Ok(())
}

// A natural field can be erased or linear. The written index has an
// extra arithmetic redex, while the field itself remains a variable.
// Changing the field also exchanges the captured operand, so each
// alternative is still well typed even at the linear grade.
fn natural_handlers(input: &mut Batch) -> Result<(), String> {
    use Alternative::Handler;
    use Stage::Beta;
    for q in [0, 1] {
        let signature = format!(
            "a : type\n\
            l : ({q} i j : nat) -> a -o a\n\
            r : ({q} i j : nat) -> a -o a\n\
            %data box : nat -> type where
              left : ({q} i : nat) -> box (add i 2)
              right : ({q} i : nat) -> box (add i 2)"
        );
        let call = |ctor: &str, field: &str, captured: &str| {
            format!(
                "n m x => box_case {{a}} {{add {field} (add 1 1)}} ({ctor} {field})
                  <i => l i {captured} x, i => r i {captured} x>"
            )
        };
        probe(
            input,
            &signature,
            &format!("({q} n m : nat) -> a -o a"),
            &call("left", "n", "m"),
            "n m x => l n m x",
            Beta,
            &[
                Handler(&call("right", "n", "m")),
                Handler(&call("left", "m", "n")),
            ],
        )?;
        if q == 1 {
            // The method owns the natural argument. Applying the
            // caller's final field would be a further, premature beta.
            let waiting = |ctor: &str| {
                format!(
                    "n m x => box_case {{a -o a}} {{add n (add 1 1)}} ({ctor} n)
                      <i y => l i m y, i y => r i m y> x"
                )
            };
            probe(
                input,
                &signature,
                "(1 n m : nat) -> a -o a",
                &waiting("left"),
                "n m x => l n m x",
                Stage::Pending,
                &[Handler(&waiting("right"))],
            )?;
        }
    }
    // The field is itself an erased computation. Its use in the
    // motive closes a subterm after substitution, even under another
    // binder. The first alternative computes too soon, the second
    // changes only the grade in an erased type argument.
    for nested in [false, true] {
        let family = |i: &str| {
            if nested {
                format!("(0 t : nat) -> p (add {i} t)")
            } else {
                format!("p {i}")
            }
        };
        let result = family("(add i 2)");
        let signature = format!(
            "a : type\n\
            p : nat -> type\n\
            l : (0 s : type, 0 i : nat) -> a -o {result}\n\
            r : (0 s : type, 0 i : nat) -> a -o {result}\n\
            %data box : nat -> type where
              left : (0 i : nat) -> box (add i 2)
              right : (0 i : nat) -> box (add i 2)"
        );
        let call = |field: &str, arrow: &str| {
            format!(
                "x => box_caseDep (j b => {}) {{4}} (left {field})
                  <i => l ({arrow}) i x, i => r (a -o a) i x>",
                family("j")
            )
        };
        let other = if nested {
            call("(add 1 1)", "a -> a")
        } else {
            call("2", "a -o a")
        };
        probe(
            input,
            &signature,
            &format!("a -o {}", family("4")),
            &call("(add 1 1)", "a -o a"),
            "x => l (a -o a) (add 1 1) x",
            Beta,
            &[Handler(&other)],
        )?;
    }
    // An opaque natural-valued field can be passed to a constant
    // codomain. It is an ordinary application, with no index readback.
    let opaque = |ctor: &str| {
        format!("n x => box_case {{a}} {{0}} ({ctor} (op n)) <i => l i x, i => r i x>")
    };
    probe(
        input,
        "a : type\n\
        op : nat -o nat\n\
        l : (1 i : nat) -> a -o a\n\
        r : (1 i : nat) -> a -o a\n\
        %data box : nat -> type where
          left : (1 i : nat) -> box 0
          right : (1 i : nat) -> box 0",
        "nat -o a -o a",
        &opaque("left"),
        "n x => l (op n) x",
        Stage::Opaque,
        &[Handler(&opaque("right"))],
    )?;
    Ok(())
}

fn prefix_handlers(input: &mut Batch) -> Result<(), String> {
    use Alternative::{Handler, StopEarly};
    use Stage::Prefix;

    // A direct natural arrow supplies a live index even though the
    // constructor's result is independent of its value.
    let simple = |ctor: &str| {
        format!("n x => box_case {{a}} {{0}} ({ctor} n x) <i u => l i u, i u => r i u>")
    };
    probe(
        input,
        "a : type\n\
        l : nat -o a -o a\n\
        r : nat -o a -o a\n\
        %data box : nat -> type where
          left : nat -o a -o box 0
          right : nat -o a -o box 0",
        "nat -o a -o a",
        &simple("left"),
        "n x => l n x",
        Stage::Beta,
        &[Handler(&simple("right"))],
    )?;

    // Both indices, the erased arrow and both linear fields run.
    // Changing only the arrow grade still checks. The caller waits.
    let mixed = |arrow: &str, fields: &str| {
        format!(
            "n m x y w => packet_case {{a -o a}} {{add n (add 1 1)}} {{m}}
              (send n m ({arrow}) {fields})
              <i j t u v z => join i j t u v z, blank> w"
        )
    };
    probe(
        input,
        "a : type\n\
        blank : a -o a\n\
        join : (1 i : nat, 0 j : nat, 0 t : type) -> a -o a -o a -o a\n\
        %data packet : nat -> nat -> type where
          send : (1 i : nat, 0 j : nat, 0 t : type) -> a -o a -o packet (add i 2) j
          empty : packet 0 0",
        "(1 n : nat, 0 m : nat) -> a -o a -o a -o a",
        &mixed("nat -o nat", "x y"),
        "n m x y w => join n m (nat -o nat) x y w",
        Prefix(5),
        &[
            Handler(&mixed("nat -o nat", "y x")),
            Handler(&mixed("nat -> nat", "x y")),
        ],
    )?;

    // The first computation closes x's domain at p 4. Substitute
    // through all three grades and the last literal, leaving w pending.
    let triple = |fields: &str| {
        format!(
            "n m x w => pack_case {{a -o a}} {{add 2 n}}
              (put (add 1 1) n m {fields})
              <i j k y z t => join i j k y z t, blank> w"
        )
    };
    probe(
        input,
        "a : type\n\
        p : nat -> type\n\
        blank : a -o a\n\
        join : (0 i : nat, 1 j : nat, k : nat, 1 x : p (add i 2), 0 l : nat) -> a -o a\n\
        %data pack : nat -> type where
          put : (0 i : nat, 1 j : nat, k : nat, 1 x : p (add i 2), 0 l : nat) -> pack (add i j)
          empty : pack 0",
        "(1 n : nat, m : nat) -> p 4 -o a -o a",
        &triple("x 9"),
        "n m x w => join (add 1 1) n m x 9 w",
        Stage::Prefix(5),
        &[StopEarly(&triple("x 8"))],
    )?;

    // Both fields are arithmetic, but the selected arm exposes just
    // one lambda. The untouched second argument still contains its sum.
    let short =
        |ctor: &str| format!("n => box_case {{a}} {{n}} ({ctor} n (add 1 1)) <i => l i, i => r i>");
    probe(
        input,
        "a : type\n\
        l : (0 i j : nat) -> a\n\
        r : (0 i j : nat) -> a\n\
        %data box : nat -> type where
          left : (0 i j : nat) -> box i
          right : (0 i j : nat) -> box i",
        "(0 n : nat) -> a",
        &short("left"),
        "n => l n 2",
        Prefix(1),
        &[Handler(&short("right"))],
    )?;

    // A nullary case motive still takes its erased subject. The field
    // after the bare type can be an index, an object, or an opaque
    // natural call that must remain pending after type substitution.
    for (ty, field, stage) in [
        ("nat", "x", Stage::Beta),
        ("a", "x", Stage::Beta),
        ("nat", "(op x)", Prefix(1)),
    ] {
        let typed = |ctor: &str| {
            format!(
                "x => box_caseDep (b => nat) ({ctor} {ty} {field}) <t y => l t y, t y => r t y>"
            )
        };
        probe(
            input,
            "a : type\n\
            op : nat -o nat\n\
            l : (0 t : type) -> t -o nat\n\
            r : (0 t : type) -> t -o nat\n\
            %data box : type where
              left : (0 t : type) -> t -o box
              right : (0 t : type) -> t -o box",
            &format!("{ty} -o nat"),
            &typed("left"),
            &format!("x => l {ty} {field}"),
            stage,
            &[Handler(&typed("right"))],
        )?;
    }

    // The family argument specializes the next field to either an
    // object or a natural. An opaque natural call stays pending, and
    // the final argument always belongs to the caller.
    for (ty, field, stage) in [
        ("a", "x", Stage::Pending),
        ("nat", "x", Stage::Pending),
        ("nat", "(op x)", Prefix(1)),
    ] {
        let family = |ctor: &str| {
            format!(
                "x z => box_case {{a -o a}} {{0}} ({ctor} (i => {ty}) {field})
                 <p y w => l (j => p j) y w, p y w => r (j => p j) y w> z"
            )
        };
        probe(
            input,
            "a : type\n\
            op : nat -o nat\n\
            l : (0 p : nat -> type) -> p 0 -o a -o a\n\
            r : (0 p : nat -> type) -> p 0 -o a -o a\n\
            %data box : nat -> type where
              left : (0 p : nat -> type) -> p 0 -o box 0
              right : (0 p : nat -> type) -> p 0 -o box 0",
            &format!("{ty} -o a -o a"),
            &family("left"),
            &format!("x z => l (i => {ty}) {field} z"),
            stage,
            &[Handler(&family("right"))],
        )?;
    }

    // The diagonal makes swapping or repeating formals type correct.
    // The raw method still captures the original order, outer motive
    // and index beneath the remaining type and object binders.
    let diagonal = |indices: &str| {
        format!(
            "m n x z => box_case {{(0 t : type) -> a -o a}} {{n}}
                (put (i j k => m {indices}) n x)
                <p v y t w => l (i j k => p i j k) v y t w, blank> a z"
        )
    };
    probe(
        input,
        "a : type\n\
        blank : (0 t : type) -> a -o a\n\
        l : (0 p : nat -> nat -> nat -> type, 0 v : nat, 1 y : p v v v,
          0 t : type) -> a -o a\n\
        %data box : nat -> type where
          put : (0 p : nat -> nat -> nat -> type, 0 v : nat) -> p v v v -o box v
          skip : box 0",
        "(0 m : nat -> nat -> nat -> nat -> type, 0 n : nat) -> m n n n n -o a -o a",
        &diagonal("i j n k"),
        "m n x z => l (i j k => m i j n k) n x a z",
        Prefix(3),
        &[
            Handler(&diagonal("j i n k")),
            StopEarly(&diagonal("i i n k")),
        ],
    )?;

    // The supplied type captures both an outer index and a motive.
    // Substitution shifts it under two erased binders and a linear one.
    let introduced = "0 u : type, 0 k : nat -> type";
    let result = format!("({introduced}) -> a -o a");
    let lifted = |ctor: &str| {
        format!(
            "p n x => box_case {{{result}}} {{n}} ({ctor} n (p n) x)
               <i t v u k y => l i t v u (j => k j) y,
                i t v u k y => r i t v u (j => k j) y>"
        )
    };
    probe(
        input,
        &format!(
            "a : type\n\
            l : (0 i : nat, 0 t : type, 1 v : t, {introduced}) -> a -o a\n\
            r : (0 i : nat, 0 t : type, 1 v : t, {introduced}) -> a -o a\n\
            %data box : nat -> type where
              left : (0 i : nat, 0 t : type) -> t -o box i
              right : (0 i : nat, 0 t : type) -> t -o box i"
        ),
        &format!("(0 p : nat -> type, 0 n : nat, 1 x : p n, {introduced}) -> a -o a"),
        &lifted("left"),
        "p n x u k y => l n (p n) x u (j => k j) y",
        Stage::Beta,
        &[Handler(&lifted("right"))],
    )?;

    Ok(())
}

fn object_handlers(input: &mut Batch) -> Result<(), String> {
    use Alternative::Handler;
    // Substituting x past a captured v and one binder of each role
    // exchanges two adjacent raw variables. Only a reusable field can
    // be supplied twice to the same linear function.
    let result = "(0 i : nat, 0 t : type, 0 p : nat -> type) -> a -o a";
    for (q, field, expected) in [("1 ", "z", "x"), ("", "(l z z)", "(l x x)")] {
        let call = |args: &str| {
            format!(
                "x v => box_case {{{result}}} {{0}} (put x)
                   <z i t p y => l (l {args}) y, i t p y => l v y>"
            )
        };
        probe(
            input,
            &format!(
                "a : type\n\
                l : a -o a -o a\n\
                %data box : nat -> type where
                  put : ({q}z : a) -> box 0
                  skip : box 0"
            ),
            &format!("({q}x : a) -> a -o {result}"),
            &call(&format!("{field} v")),
            &format!("x v i t p y => l (l {expected} v) y"),
            Stage::Beta,
            &[Handler(&call(&format!("v {field}")))],
        )?;
    }

    // The pair and lambda both capture linear arguments. Substituting
    // them must preserve the lambda's own binder through the final type.
    let pack = |args: &str| {
        format!(
            "x y => box_case {{a}} {{0}} (put <x,x> (z => merge {args}) nat)
                 <p f t => finish t p f, empty>"
        )
    };
    probe(
        input,
        "a : type\n\
        merge : a -o a -o a\n\
        empty : a\n\
        finish : (0 t : type) -> (a & a) -o (a -o a) -o a\n\
        %data box : nat -> type where
          put : (a & a) -o (a -o a) -o (0 t : type) -> box 0
          skip : box 0",
        "a -o a -o a",
        &pack("y z"),
        "x y => finish nat <x,x> (z => merge y z)",
        Stage::Beta,
        &[Handler(&pack("z y"))],
    )?;

    // The same application has two projections. Its object component
    // can feed a further ordinary application. Its opaque
    // natural component cannot stand for an arithmetic index.
    for (ty, field, stage) in [
        ("a", "(snd (f n)) base", Stage::Pending),
        ("nat", "fst (f n)", Stage::Opaque),
    ] {
        let call = |ctor: &str| {
            format!(
                "f n x => box_case {{a -o a}} {{0}} ({ctor} ({field}))
                   <v z => l v z, v z => r v z> x"
            )
        };
        probe(
            input,
            &format!(
                "a : type\n\
                base : a\n\
                l : {ty} -o a -o a\n\
                r : {ty} -o a -o a\n\
                %data box : nat -> type where
                  left : {ty} -o box 0
                  right : {ty} -o box 0"
            ),
            "((1 i : nat) -> nat & (a -o a)) -o nat -o a -o a",
            &call("left"),
            &format!("f n x => l ({field}) x"),
            stage,
            &[Handler(&call("right"))],
        )?;
    }

    // Instantiation can expose either an object type or nat. No
    // arithmetic reading exists for a neutral result at nat.
    // Change only the supplied field in the alternative.
    let mut specialize = |decl: &str, domain: &str, ty: &str, field: &str, stage| {
        let call =
            |value: &str| format!("x => box_case {{a}} {{0}} (put ({value})) <u => l u, empty>");
        probe(
            input,
            &format!(
                "a : type\n\
                {decl}\n\
                l : {ty} -o a\n\
                change : {ty} -o {ty}\n\
                empty : a\n\
                %data box : nat -> type where
                  put : {ty} -o box 0
                  skip : box 0"
            ),
            &format!("{domain} -o a"),
            &call(field),
            &format!("x => l ({field})"),
            stage,
            &[Handler(&call(&format!("change ({field})")))],
        )
    };
    let id = "id : (0 t : type) -> t -o t";
    specialize(
        "pack : (0 t : type) -> t -o a",
        "a",
        "a",
        "pack a x",
        Stage::Beta,
    )?;
    for (ty, stage) in [("a", Stage::Beta), ("nat", Stage::Opaque)] {
        specialize(id, ty, ty, &format!("id {ty} x"), stage)?;
        specialize(
            &format!("{id}\nf : a -o {ty}"),
            "a",
            ty,
            &format!("id (a -o {ty}) f x"),
            stage,
        )?;
        // The type argument can itself contain another type binder.
        specialize(
            id,
            ty,
            ty,
            &format!("id ((0 u : type) -> u -o u) id {ty} x"),
            stage,
        )?;
        // The quantified type itself may take a motive instead.
        let poly = "(0 p : nat -> type) -> p 0 -o p 0";
        specialize(
            &format!("{id}\npoly : {poly}"),
            ty,
            ty,
            &format!("id ({poly}) poly (i => {ty}) x"),
            stage,
        )?;
        for (decl, value) in [
            (
                "pick : (0 t : type, 1 x : a) -> t & a",
                format!("pick {ty} x"),
            ),
            (
                "pick : (0 p : nat -> type, 1 x : a) -> p 0 & a",
                format!("pick (i => {ty}) x"),
            ),
        ] {
            specialize(decl, "a", ty, &format!("fst ({value})"), stage)?;
            if ty == "nat" {
                specialize(decl, "a", "a", &format!("snd ({value})"), Stage::Beta)?;
            }
        }
    }

    // Read t past the next type binder and a motive. The projections
    // must still refer to distinct supplied arguments.
    let nested = "pick : (0 t : type, 0 p : nat -> type, 0 u : type) -> u -o (t & p 0)";
    specialize(
        nested,
        "nat",
        "a",
        "fst (pick a (i => nat) nat x)",
        Stage::Beta,
    )?;
    specialize(
        nested,
        "nat",
        "nat",
        "snd (pick a (i => nat) nat x)",
        Stage::Opaque,
    )?;

    // Only the right branch supplies a result shape for cases.
    // The second field reuses the left identity lambda on its own.
    let branch = |ctor: &str| {
        format!(
            "x => box_case {{a}} {{0}} ({ctor} (cases x (z => z) go) (z => z))
                   <u f => l u f, v f => r v f>"
        )
    };
    probe(
        input,
        "a : type\n\
        go : a -o a\n\
        l : a -o (a -o a) -o a\n\
        r : a -o (a -o a) -o a\n\
        %data box : nat -> type where
          left : a -o (a -o a) -o box 0
          right : a -o (a -o a) -o box 0",
        "(a + a) -o a",
        &branch("left"),
        "x => l (cases x (z => z) go) (z => z)",
        Stage::Beta,
        &[Handler(&branch("right"))],
    )?;
    Ok(())
}

// Two definitions share a body. The caller reaches the last definition
// first, and it refers twice to an earlier one. One graph covers all uses.
fn definition_chain(input: &mut Batch) -> Result<(), String> {
    let modules = Modules::default();
    let data = "%data packet : nat -> type where
          seed : packet 0
          send : (0 i : nat) -> packet i -o packet i";
    let ty = "(0 i : nat) -> packet i -o packet i";
    let first = format!("step : {ty} = i x => send i x");
    let second = format!("second : {ty} = i x => send i x");
    let last = format!("twice : {ty} = i x => step i (step i x)");
    let goal = "%synth use : packet 0 & packet 0";
    let source = format!("{data}\n{first}\n{second}\n{last}\n{goal}");
    let other = source.replace("step i (step i x)", "step i x");
    let call = "use = <twice 0 seed, second 0 seed>";
    let compile = |src: &str, proof: &str| -> Result<String, String> {
        let mut claim = modules.statement(src, BUDGET)?;
        let dag = claim.compile_proof(proof)?;
        assert_eq!(claim.replay(&dag)?, 1);
        Ok(dag)
    };
    let dag = compile(&source, call)?;
    let changed = compile(&other, call)?;
    // Both versions of twice check in their prefix. Neither is reached.
    let short = "use = <step 0 seed, second 0 seed>";
    let omitted = compile(&source, short)?;
    assert_eq!(compile(&other, short)?, omitted);
    let opaque = compile(&source.replace(&second, &format!("second : {ty}")), call)?;
    let forward = format!("{data}\n{last}\n{first}\n{second}\n{goal}");
    assert!(modules.statement(&forward, BUDGET).is_err());
    let assumed = format!("{data}\nbad : (0 a : type) -> a\n{first}\n{second}\n{last}\n{goal}");
    assert_eq!(compile(&assumed, call)?, dag);

    // Braces follow both global and locally bound functions. Visibility
    // is lost in the raw application, so cross the same graph with a
    // different source. An inferred parameter would add its own lambda.
    let hidden = "{0 i : nat} -> packet i -o packet i";
    let global = format!("{data}\nmap : {hidden} = i x => x\nsample : packet 0 = map {{0}} seed\n%synth use : packet 0");
    let local = format!("{data}\nrun : ({hidden}) -o packet 0 = f => f {{0}} seed\n%synth use : ({hidden}) -o packet 0");
    let global_dag = compile(&global, "use = sample")?;
    let local_dag = compile(&local, "use = run")?;
    let bare = global.replace("map {0}", "map 0");
    let naked = local.replace("f {0}", "f 0");
    let inferred = global.replace(hidden, "packet I -o packet I");
    for bad in [&bare, &naked, &inferred] {
        assert!(modules.statement(bad, BUDGET).is_err());
    }

    // Change the binder in both the source and its graph. The term
    // still has the right result but leaves its linear argument unused.
    let drop = format!("{data}\ndrop : packet 0 -> packet 0 = x => seed\n%synth use : packet 0");
    let drop_dag = compile(&drop, "use = drop seed")?;
    let seed = compile(&drop, "use = seed")?;
    let linear = drop.replace("packet 0 ->", "packet 0 -o");
    assert!(modules.statement(&linear, BUDGET).is_err());
    let ty_id: usize = drop_dag
        .lines()
        .find_map(|line| line.strip_prefix("def drop "))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap();
    let ty_row = drop_dag.lines().nth(ty_id + 1).unwrap();
    assert!(ty_row.starts_with("arrow w "));
    let unpaid = drop_dag.replace(ty_row, &ty_row.replace("arrow w ", "arrow 1 "));
    let right = [
        (&other, &changed),
        (&source, &omitted),
        (&other, &omitted),
        (&global, &global_dag),
        (&local, &local_dag),
        (&drop, &drop_dag),
        (&drop, &seed),
    ];
    let wrong = [
        (&source, &changed),
        (&other, &dag),
        (&source, &opaque),
        (&forward, &dag),
        (&assumed, &dag),
        (&bare, &global_dag),
        (&naked, &local_dag),
        (&inferred, &global_dag),
        (&linear, &unpaid),
        (&linear, &seed),
    ];
    input.push(
        "definitions",
        wrong.len(),
        &source,
        &dag,
        &format!("{}\n", right.len()),
    );
    for (src, graph) in right.into_iter().chain(wrong) {
        writeln!(input.data, "{src}\n\n{graph}").unwrap();
    }
    Ok(())
}

// All three bodies replay in the opaque context. The source binds one
// of them. An extra postulate lets a caller reach the empty type, and
// must exclude that otherwise valid linked example from closed mode.
fn closed_definition(input: &mut Batch) -> Result<(), String> {
    let modules = Modules::default();
    let ty = "(0 i : nat) -> packet i -o packet i";
    let empty = "(0 a : type) -> a";
    let postulate = format!("explode : packet 0 -o ({empty})\n");
    for (tag, rejected, extra, target, call) in [
        ("defined", 2, "", "packet 0", "use = make 0 seed"),
        (
            "postulate",
            3,
            postulate.as_str(),
            empty,
            "use = explode (make 0 seed)",
        ),
    ] {
        let prefix = format!(
            "%data packet : nat -> type where
              seed : packet 0
              send : (0 i : nat) -> packet i -o packet i\n\
            {extra}make : {ty}"
        );
        let goal = format!("%synth use : {target}");
        let shadow = format!("{prefix}\n{goal}");
        let mut caller = modules.statement(&shadow, BUDGET)?;
        let dag = caller.compile_proof(call)?;
        let rows = events::run(&modules, &shadow, &dag, None, BUDGET)?;
        input.push(tag, rejected, &shadow, &dag, &rows);

        let real = format!("{prefix} = i x => send i x\n{goal}");
        let mut claim = modules.statement(&real, BUDGET)?;
        let raw = claim.compile_proof(call)?;
        assert_eq!(claim.replay(&raw)?, 1);
        let source = format!("{prefix}\n%synth certify : {ty}");
        write!(input.data, "{real}\n\n{raw}\n{source}\n\n").unwrap();
        let mut body = modules.statement(&source, BUDGET)?;
        for rhs in ["i x => send i x", "i x => x", "make"] {
            let graph = body.compile_proof(&format!("certify = {rhs}"))?;
            assert_eq!(body.replay(&graph)?, 1);
            let rows = events::run(&modules, &source, &graph, None, BUDGET)?;
            write!(input.data, "{graph}\n{rows}\n").unwrap();
        }
    }
    Ok(())
}

// A transparent declaration is real LF input. Check that graph in
// Rust, and separately link the opaque caller and its closed definition.
fn definition_cases(input: &mut Batch) -> Result<(), String> {
    let prefix = "a : type\n\
        %data packet : nat -> type where
          send : (0 i : nat) -> a -o a -o packet i
          save : (0 i : nat) -> a -o a -o packet i\n\
        l : (0 i : nat) -> a -o a -o a\n\
        r : (0 i : nat) -> a -o a -o a";
    definition_calls(input, prefix, false)?;
    let nested = format!(
        "{prefix}\n\
        %data pick : nat -> type where
          begin : (0 i : nat) -> a -o a -o pick i
          second : (0 i : nat) -> a -o a -o pick i"
    );
    definition_calls(input, &nested, true)?;
    weak_cases(input, prefix)
}

fn definition_calls(input: &mut Batch, prefix: &str, selected: bool) -> Result<(), String> {
    struct Checked {
        source: String,
        dag: String,
        body: String,
        rows: String,
        projected: Option<(String, String)>,
        reached: String,
    }

    let modules = Modules::default();
    let ty = "(0 i : nat) -> a -o a -o packet i";
    let opaque = format!("{prefix}\nmake : {ty}");
    let closed = format!("{opaque}\n%synth certify : {ty}");
    let mut certificate = modules.statement(&closed, BUDGET)?;
    let mut checked_body = |value: &str| -> Result<_, String> {
        let body = certificate.compile_proof(&format!("certify = {value}"))?;
        assert_eq!(certificate.replay(&body)?, 1);
        let rows = events::run(&modules, &closed, &body, None, BUDGET)?;
        Ok((body, rows))
    };
    // This proof checks against the opaque declaration but uses it.
    let (circular, circular_rows) = checked_body("make")?;
    let pick = "pick_caseDep (j b => packet j) {i} (begin i x y) <make,save>";
    let repeat = "packet_caseDep (j b => packet j) {i} (save i x y) <make,make>";
    for (
        retained,
        (binders, answer),
        direct,
        nested,
        handlers,
        (value, expected),
        (changed, swapped),
        wrong_handlers,
    ) in [
        (
            false,
            ("i x y", "a"),
            "packet_case {a}",
            ("packet_case {a}", pick),
            "<l,r>",
            ("i x y => send i y x", "send i y x"),
            ("i x y => send i x y", "send i x y"),
            "<r,l>",
        ),
        // An alias takes no beta step. Its caller still selects the
        // projected motive, and the sibling projection remains suspended.
        (
            false,
            ("i x y", "a"),
            "packet_caseDep (j b => a)",
            ("packet_caseDep (j b => a)", pick),
            "(fst <<l,r>,<r,l>>)",
            ("send", "send i x y"),
            ("save", "save i x y"),
            "<l,r>",
        ),
        // One occurrence is demanded. The unselected handler must
        // retain the same definition, even if its row moves.
        (
            true,
            ("i x y w", "a -o packet i"),
            "packet_case {packet i}",
            // Both operators share one projection. Even identical
            // arms must leave the observed choice of side intact.
            ("packet_caseDep (j b => packet i)", repeat),
            // The extra linear w is captured only by the waiting handlers.
            "<j p q => send i (l j w p) q,j p q => make i (l j w p) q>",
            ("i x y => send i y x", "send i y x"),
            ("i x y => send i x y", "send i x y"),
            "<j p q => send i (l j w p) q,j p q => send i q (l j w p)>",
        ),
    ] {
        let goal = format!("%synth use : (0 i : nat) -> a -o a -o {answer}");
        let caller = format!("{opaque}\n{goal}");
        let (operator, subject) = if selected {
            nested
        } else {
            (direct, "make i x y")
        };
        let call = |subject: &str, arms: &str| {
            format!("use = {binders} => {operator} {{i}} ({subject}) {arms}")
        };
        let expression = call(subject, handlers);
        let mut shadow = modules.statement(&caller, BUDGET)?;
        let dag = shadow.compile_proof(&expression)?;
        assert_eq!(shadow.replay(&dag)?, 1);
        let rows = events::run(&modules, &caller, &dag, None, BUDGET)?;

        let mut expose = |definition: &str, target: &str| -> Result<Checked, String> {
            let signature = format!("{prefix}\nmake : {ty} = {definition}");
            let source = format!("{signature}\n{goal}");
            let mut claim = modules.statement(&source, BUDGET)?;
            let original = claim.compile_proof(&expression)?;
            assert_eq!(claim.replay(&original)?, 1);
            assert!(claim.replay(&dag).is_err());
            assert!(events::run(&modules, &source, &original, None, BUDGET).is_err());

            let mut k = Kernel::new(BUDGET);
            Parser::new(&signature)?.run(&mut k, false)?;
            let (goal, term) = judgment(&mut k, &original)?;
            k.check_closed(term, goal, true)?;
            let first = trace_step(&mut k, term, Stage::Demand)?;
            let (projected, live) = if selected {
                // Only the inner case has fired. Its projection still
                // carries both handlers and the exact caller frames.
                assert_eq!(original, graph(&mut k, goal, first.reached)?);
                let method = graph(&mut k, goal, first.step.method)?;
                let (head, args) = spine(&k, first.site.result);
                let Proj(side, pair) = k.node(head) else {
                    return Err("expected a projected handler".into());
                };
                let other = k.push(Proj(!side, pair));
                let sibling = apply(&mut k, other, &args);
                let wrong = first.site.plug(&mut k, sibling);
                let alternate = graph(&mut k, goal, wrong)?;
                assert_ne!(method, alternate);
                let next = trace_step(&mut k, first.step.method, Stage::Demand)?;
                assert_eq!(
                    first.site.waiting(),
                    Some((next.site.prefix, next.site.handlers))
                );
                (Some((method, alternate)), next)
            } else {
                (None, first)
            };
            let reached = graph(&mut k, goal, live.reached)?;
            assert_eq!(reached, claim.compile_proof(&call(target, handlers))?);
            assert_eq!(claim.replay(&reached)?, 1);
            assert_ne!(reached, graph(&mut k, goal, live.step.method)?);
            let (body, rows) = checked_body(definition)?;
            Ok(Checked {
                source,
                dag: original,
                projected,
                body,
                rows,
                reached,
            })
        };
        let real = expose(value, expected)?;
        let other = expose(changed, swapped)?;
        let mut claim = modules.statement(&real.source, BUDGET)?;
        assert!(claim.replay(&other.dag).is_err());
        let sibling = claim.compile_proof(&call(expected, wrong_handlers))?;
        assert_eq!(claim.replay(&sibling)?, 1);
        assert_ne!(real.reached, other.reached);
        assert_ne!(real.reached, sibling);
        let (tag, n) = match (selected, retained) {
            (false, false) => ("delta", 2),
            (false, true) => ("retained", 4),
            (true, false) => ("handler", 3),
            (true, true) => ("handler-retained", 5),
        };
        input.push(tag, n, &caller, &dag, &rows);
        writeln!(input.data, "{closed}\n").unwrap();
        for observation in [&real, &other] {
            write!(
                input.data,
                "{}\n{}\n{}\n\n{}\n",
                observation.body, observation.rows, observation.source, observation.dag
            )
            .unwrap();
            if let Some((method, _)) = &observation.projected {
                writeln!(input.data, "{method}").unwrap();
            }
            writeln!(input.data, "{}", observation.reached).unwrap();
        }
        write!(input.data, "{circular}\n{circular_rows}\n{sibling}\n").unwrap();
        if let Some((_, wrong)) = &real.projected {
            writeln!(input.data, "{wrong}").unwrap();
        }
        if retained {
            // Preserve the result syntax while changing only the binding.
            let after = call(expected, handlers);
            let dropped = shadow.compile_proof(&after)?;
            let mut alternate = modules.statement(&other.source, BUDGET)?;
            let changed_decl = alternate.compile_proof(&after)?;
            assert_eq!(alternate.replay(&changed_decl)?, 1);
            assert_eq!(shadow.replay(&dropped)?, 1);
            assert!(claim.replay(&changed_decl).is_err());
            assert!(claim.replay(&dropped).is_err());
            write!(input.data, "{changed_decl}\n{dropped}\n").unwrap();
        }
    }
    Ok(())
}

struct Leg {
    method: String,
    steps: Vec<(&'static str, String)>,
    reached: String,
}

impl Leg {
    fn write(&self, out: &mut String) {
        writeln!(out, "{}", self.method).unwrap();
        for (label, term) in &self.steps {
            writeln!(out, "{label}\n\n{term}").unwrap();
        }
        writeln!(out, "{}", self.reached).unwrap();
    }
}

// Observe one dispatch and the actual head reductions up to the
// nearest waiting call. A further leg resumes at that precise term.
fn weak_leg(
    k: &mut Kernel,
    goal: Id,
    t: Id,
    raw: &str,
    crossed: bool,
) -> Result<(Leg, Id), String> {
    k.observed_motion = Some(Vec::new());
    let first = trace_step(k, t, Stage::Demand)?;
    let records = k.observed_motion.take().unwrap();
    assert_eq!(raw, graph(k, goal, first.reached)?);
    let method = graph(k, goal, first.step.method)?;
    if crossed {
        let mut frames = first.site.frames.as_slice();
        if let [Frame::Project(_), rest @ ..] = frames {
            frames = rest;
        }
        let [Frame::Apply(inside), Frame::Subject(op, _), Frame::Apply(outside), ..] = frames
        else {
            return Err("expected arguments on either side of the subject".into());
        };
        assert_eq!(spine(k, first.site.prefix).0, spine(k, *op).0);
        assert_ne!(inside, outside);
    }
    let mut steps = Vec::new();
    for action in records {
        let residual = apply(k, action.head, &action.args);
        // Returned frames have already taken effect. The
        // following applications are in the active call stack.
        let whole = first.site.frames[action.returned..]
            .iter()
            .skip_while(|f| matches!(f, Frame::Apply(_)))
            .fold(residual, |x, f| f.plug(k, x));
        steps.push((action.kind, graph(k, goal, whole)?));
    }
    // An independent run starting at the method must reach
    // precisely this constructor and the unchanged outer arms.
    let next = trace_step(k, first.step.method, Stage::Demand)?;
    assert_eq!(
        first.site.waiting(),
        Some((next.site.prefix, next.site.handlers))
    );
    let reached = graph(k, goal, next.reached)?;
    assert_eq!(steps.last().map(|(_, t)| t), Some(&reached));
    Ok((
        Leg {
            method,
            steps,
            reached,
        },
        next.reached,
    ))
}

// The selected arm receives a higher-order field. Its application
// produces a fresh use of the global before the waiting case can fire.
fn weak_cases(input: &mut Batch, prefix: &str) -> Result<(), String> {
    let modules = Modules::default();
    let ty = "(0 n : nat) -> a -o a -o packet n";
    let direct = format!("({ty}) -o");
    let higher = format!("(({ty}) -o ({ty})) ->");
    let mut trials = Vec::new();
    for (domain, field, method) in [
        (&direct, "make", "f"),
        (&direct, "(j u v => make j v u)", "f"),
        // After substituting f, the outer lambda sees an application
        // of the inner lambda, whose result type comes from make.
        (&higher, "(g => fst <g,g>)", "f (f make)"),
    ] {
        let prefix = format!(
            "{prefix}\n\
            %data pack : nat -> type where
              carry : (0 i : nat) -> {domain} a -o a -o pack i
              stop : (0 i : nat) -> a -o a -o pack i\n\
            make : {ty}"
        );
        let goal = "%synth use : (0 i : nat) -> a -o a -o a -o a";
        let call = format!(
            "use = i x y w =>
              packet_caseDep (j b => a) {{i}}
              (pack_caseDep (j b => packet j) {{i}} (carry i {field} x y)
              <n f p q => {method} n p q,save>)
              <j p q => l j w (r j p q), j p q => r j w (l j p q)>"
        );
        trials.push((prefix, goal, call, None));
    }

    // The same operator is used twice. z completes the inner method,
    // u is still pending outside the waiting subject. Both have type a.
    let signature = format!("{prefix}\nmake : {ty}");
    let goal = "%synth use : (0 i : nat) -> a -o a -o a -o a -o a -o a";
    for (pending, result, arm) in [
        ("", "a -o packet j", "make n (l n p q)"),
        (
            "fst ",
            "(a -o packet j) & (a -o packet j)",
            "<make n (l n p q),save n (r n p q)>",
        ),
    ] {
        let nested = |arg: &str, outside: &str| {
            format!(
                "use = i x y z w u =>
                  packet_caseDep (j b => a -o a) {{i}}
                  ({pending}(packet_caseDep (j b => {result}) {{i}} (send i x y)
                  <n p q => {arm}, n p q => {arm}>) {arg})
                  <j p q t => l j w (r j (r j p t) q), j p q t => r j w (l j p (r j q t))> {outside}"
            )
        };
        trials.push((
            signature.clone(),
            goal,
            nested("z", "u"),
            Some(nested("u", "z")),
        ));
    }
    for (prefix, goal, call, crossed) in trials {
        let caller = format!("{prefix}\n{goal}");
        let cert = format!("{prefix}\n%synth certify : {ty}");
        let value = "n p q => send n q p";
        let mut certificate = modules.statement(&cert, BUDGET)?;
        let body = certificate.compile_proof(&format!("certify = {value}"))?;
        assert_eq!(certificate.replay(&body)?, 1);
        let body_rows = events::run(&modules, &cert, &body, None, BUDGET)?;
        let mut shadow = modules.statement(&caller, BUDGET)?;
        let dag = shadow.compile_proof(&call)?;
        assert_eq!(shadow.replay(&dag)?, 1);
        let rows = events::run(&modules, &caller, &dag, None, BUDGET)?;

        let observe = |definition: &str, call: &str| -> Result<(String, String, Leg), String> {
            let signature = format!("{prefix} = {definition}");
            let source = format!("{signature}\n{goal}");
            let mut claim = modules.statement(&source, BUDGET)?;
            let raw = claim.compile_proof(call)?;
            assert_eq!(claim.replay(&raw)?, 1);
            let mut k = Kernel::new(BUDGET);
            Parser::new(&signature)?.run(&mut k, false)?;
            let (goal, t) = judgment(&mut k, &raw)?;
            k.check_closed(t, goal, true)?;
            let (run, _) = weak_leg(&mut k, goal, t, &raw, crossed.is_some())?;
            assert_eq!(claim.replay(&run.reached)?, 1);
            Ok((source, raw, run))
        };
        let (source, raw, run) = observe(value, &call)?;
        let (_, _, other) = observe("n p q => send n p q", &call)?;
        let wrong = match &crossed {
            Some(term) => observe(value, term)?.2.reached,
            None => other.reached,
        };
        let mut original = modules.statement(&source, BUDGET)?;
        assert_eq!(original.replay(&wrong)?, 1);
        assert_ne!(run.reached, wrong);
        input.push("weak", run.steps.len(), &caller, &dag, &rows);
        write!(
            input.data,
            "{cert}\n\n{body}\n{body_rows}\n{source}\n\n{raw}\n"
        )
        .unwrap();
        run.write(&mut input.data);
        write!(input.data, "{}\n{}\n", other.steps[0].1, wrong).unwrap();
    }
    repeated_case(input, &signature, ty)
}

// Two swaps and two identity calls have the same final constructor.
// The intermediate fields and the still-visible definition distinguish them.
fn repeated_case(input: &mut Batch, prefix: &str, ty: &str) -> Result<(), String> {
    let modules = Modules::default();
    let goal = "%synth use : (0 i : nat) -> a -o a -o a -o a";
    let caller = format!("{prefix}\n{goal}");
    let cert = format!("{prefix}\n%synth certify : {ty}");
    let outer = |index: &str, subject: &str| {
        format!(
            "use = i x y w =>
              packet_caseDep (j b => a) {{add i 2}}
              (packet_caseDep (j b => packet j) {{{index}}} ({subject}) <make,save>)
              <j p q => l j w (r j p q), j p q => r j w (l j p q)>"
        )
    };
    let written = "add i (add 1 1)";
    let call = outer(
        written,
        "packet_caseDep (j b => packet j) {add i 2} (save (add i 2) x y) <save,make>",
    );
    let mut opaque = modules.statement(&caller, BUDGET)?;
    let dag = opaque.compile_proof(&call)?;
    assert_eq!(opaque.replay(&dag)?, 1);
    let rows = events::run(&modules, &caller, &dag, None, BUDGET)?;
    // Replacing just the written index by its arithmetic normal form
    // keeps a valid LF input, but loses the exact suspended call.
    let swapped = "send (add i 2) y x";
    let shortened = opaque.compile_proof(&outer("add i 2", swapped))?;
    assert_eq!(opaque.replay(&shortened)?, 1);
    let mut history = String::new();
    let mut last = None;
    let mut transitions = 0;
    writeln!(history, "{cert}\n").unwrap();
    for value in ["n p q => send n q p", "n p q => send n p q"] {
        let signature = format!("{prefix} = {value}");
        let real = format!("{signature}\n{goal}");
        let mut definition = modules.statement(&cert, BUDGET)?;
        let body = definition.compile_proof(&format!("certify = {value}"))?;
        assert_eq!(definition.replay(&body)?, 1);
        let body_rows = events::run(&modules, &cert, &body, None, BUDGET)?;
        let mut claim = modules.statement(&real, BUDGET)?;
        let raw = claim.compile_proof(&call)?;
        assert_eq!(claim.replay(&raw)?, 1);
        let mut k = Kernel::new(BUDGET);
        Parser::new(&signature)?.run(&mut k, false)?;
        let (target, t) = judgment(&mut k, &raw)?;
        k.check_closed(t, target, true)?;
        let (first, middle) = weak_leg(&mut k, target, t, &raw, false)?;
        assert_eq!(claim.replay(&first.reached)?, 1);

        // Export a second view of precisely this occurrence for the
        // original opaque header. The next reduction uses the live kernel.
        let mut erased = k.clone();
        let alias = erased.decls.last_mut().unwrap();
        assert_eq!(&*alias.name, "make");
        assert!(alias.body.take().is_some());
        let shadow = graph(&mut erased, target, middle)?;
        assert_eq!(opaque.replay(&shadow)?, 1);
        let (second, _) = weak_leg(&mut k, target, middle, &first.reached, false)?;
        assert_eq!(claim.replay(&second.reached)?, 1);
        if let Some((boundary, terminal)) = &last {
            assert_ne!(boundary, &shadow);
            assert_eq!(terminal, &second.reached);
        } else {
            assert_eq!(shadow, opaque.compile_proof(&outer(written, swapped))?);
            assert_ne!(shadow, shortened);
        }
        transitions += first.steps.len() + second.steps.len();
        write!(
            history,
            "{body}\n{body_rows}\n{real}\n\n{raw}\n{}\n\n",
            first.steps.len()
        )
        .unwrap();
        first.write(&mut history);
        write!(history, "{shadow}\n{}\n\n", second.steps.len()).unwrap();
        second.write(&mut history);
        last = Some((shadow, second.reached));
    }
    input.push("chain", transitions, &caller, &dag, &rows);
    input.data.push_str(&history);
    writeln!(input.data, "{shortened}").unwrap();
    Ok(())
}

// A true subject-dependent predicate cannot use the projected event
// path. Read the actual dispatch before projecting the named handler.
fn named_cases(input: &mut Batch) -> Result<(), String> {
    let live = "1 x : tree i, y : tree i";
    let erased = "0 x : tree i, 1 y : tree i";
    let hypothesis = "(0 i : nat, 0 x y : tree i, 0 hx : q i x) -> q i y -o";
    for (rule, children, method, hidden) in [
        (
            "caseDep",
            live,
            "(0 i : nat, 1 x : tree i, y : tree i) ->",
            false,
        ),
        (
            "ind",
            live,
            "(0 i : nat, 0 x y : tree i) -> q i x -o q i y ->",
            false,
        ),
        // The original child can be implicit. Its handler still
        // takes it explicitly, before the two hypotheses.
        ("ind", erased, hypothesis, false),
        ("ind", erased, hypothesis, true),
    ] {
        let (ctor, open, closed) = if hidden {
            (
                "{0 x : tree i} -> (1 y : tree i)".to_string(),
                "(fork {i} {x} y)",
                "(fork {0} {yes} no)",
            )
        } else {
            (
                format!("({children})"),
                "(fork {i} x y)",
                "(fork {0} yes no)",
            )
        };
        let signature = format!(
            "a : type\n\
            old : a\n\
            %data tree : nat -> type where
              yes : tree 0
              no : tree 0
              fork : {{0 i : nat}} -> {ctor} -> tree (add i 1)\n\
            q : (0 i : nat, 0 x : tree i) -> type\n\
            atYes : q 0 yes\n\
            atNo : q 0 no\n\
            combine : {method} q (add i 1) {open}"
        );
        let scope = format!("(0 i : nat, {children}) -> ");
        for (binders, scope, index, subject) in [
            ("i x => ", "(0 i : nat, 1 x : tree i) -> ", "i", "x"),
            ("", "", "0", "yes"),
            ("", "", "1", closed),
            ("i x y => ", scope.as_str(), "add i 1", open),
        ] {
            let slot = if index.contains(' ') {
                format!("({index})")
            } else {
                index.to_string()
            };
            let target = format!("{scope}q {slot} {subject}");
            let term = format!(
                "use = {binders}tree_{rule} (j v => q j v) {{{index}}} {subject} <atYes,<atNo,combine>>"
            );
            let kind = if subject == "x" {
                "named-stuck"
            } else {
                "named"
            };
            named_step(input, rule, &signature, &target, &term, kind, None)?;
        }
    }

    // A computed predicate can identify two leaves. Swapping the fields
    // or the hypotheses then preserves typing only for concrete children.
    // The hidden child and its erased hypothesis still occupy distinct slots.
    for blue in [14, 23] {
        let at = |i, x| format!("q (tree_case {{nat}} {{{i}}} {x} <23,<{blue},n a b => 7>>)");
        let hypothesis = format!(
            "(0 i : nat, 0 x y : tree i, 0 hx : {}) -> {} -o",
            at("i", "x"),
            at("i", "y")
        );
        for (rule, method) in [
            ("ind", hypothesis.as_str()),
            ("caseDep", "(0 i : nat, 0 x : tree i, 1 y : tree i) ->"),
        ] {
            let signature = format!(
                "%data tree : nat -> type where
                  yes : tree 0
                  no : tree 0
                  fork : {{0 i : nat}} -> {{0 x : tree i}} -> (1 y : tree i) -> tree (add i 1)\n\
                q : nat -> type\n\
                atYes : q 23\n\
                atNo : q {blue}\n\
                combine : {method} q 7"
            );
            let fork = "{1} (fork {0} {yes} no)";
            let mut check = |target: &str, binders: &str, call: &str, kind: &str| {
                let term = |args: &str| {
                    format!(
                        "use = {binders}tree_{rule} (j v => {}) {args} <atYes,<atNo,combine>>",
                        at("j", "v")
                    )
                };
                let again = (rule == "ind" && kind == "tagged-typed" && call == fork)
                    .then(|| term("{add 0 1} (fork {0} {yes} no)"));
                named_step(
                    input,
                    rule,
                    &signature,
                    target,
                    &term(call),
                    kind,
                    again.as_deref(),
                )
            };
            let leaf = if blue == 23 { "tagged-typed" } else { "tagged" };
            check("q 23", "", "{0} yes", leaf)?;
            if rule == "ind" {
                check("q 7", "", fork, leaf)?;
                check(
                    "(0 i : nat, 0 x : tree i, 1 y : tree i) -> q 7",
                    "i x y => ",
                    "{add i 1} (fork {i} {x} y)",
                    "tagged",
                )?;
            } else if blue != 23 {
                // With no hypotheses, even differently tagged fields
                // can trade places in this closed application.
                check("q 7", "", fork, "tagged-typed")?;
                // On an open branch the same swap fits both domains,
                // but it charges the erased child and drops the live one.
                check(
                    "(0 i : nat, 0 x : tree i, 1 y : tree i) -> q 7",
                    "i x y => ",
                    "{add i 1} (fork {i} {x} y)",
                    "tagged-unpaid",
                )?;
            }
        }
    }
    // The second child's index crosses the first child and still
    // denotes the earlier natural. Move both fields together with their
    // recursive calls to preserve every domain but change the charge.
    named_step(
        input,
        "ind",
        "%data tree : nat -> type where
          leaf : tree 0
          fork : {0 i : nat} -> {0 x : tree (add i 1)} ->
            (1 y : tree (add i 1)) -> tree (add i 2)\n\
        q : nat -> type\n\
        base : q 3\n\
        combine : (0 i : nat, 0 x y : tree (add i 1),
          0 hx : q (tree_case {nat} {add i 1} x <3, n a b => 7>)) ->
          q (tree_case {nat} {add i 1} y <3, n a b => 7>) -o q 7",
        "(0 i : nat, 0 x : tree (add i 1), 1 y : tree (add i 1)) -> q 7",
        "use = i x y => tree_ind (j v => q (tree_case {nat} {j} v <3, n a b => 7>))
          {add i 2} (fork {i} {x} y) <base,combine>",
        "tagged-unpaid",
        None,
    )?;
    Ok(())
}

// A definition can follow one handler and precede another. Both
// bodies have the same type and linear usage. Only the order differs.
fn named_definition(input: &mut Batch) -> Result<(), String> {
    let modules = Modules::default();
    let prefix = "%data tree : type where
          leaf : tree
          left : tree -o tree -o tree
          fork : tree -o tree -o tree
          right : tree -o tree -o tree\n\
        q : nat -> type\n\
        atLeaf : q 0\n\
        first : tree -o tree -o q 7\n\
        turn : tree -o tree -o q 7";
    let suffix = "later : tree -o tree -o q 8";
    let goal = "%synth use : (1 x y : tree) -> q 7";
    let call = "use = x y => tree_caseDep
          (v => q (tree_case {nat} v <0,<a b => 7,<a b => 7,a b => 8>>>))
          (fork x y) <atLeaf,<first,<turn,later>>>";
    let signature = format!("{prefix}\n{suffix}");
    let source = format!("{signature}\n{goal}");
    let mut shadow = modules.statement(&source, BUDGET)?;
    let dag = shadow.compile_proof(call)?;
    assert_eq!(shadow.replay(&dag)?, 1);
    let mut k = Kernel::new(BUDGET);
    Parser::new(&signature)?.run(&mut k, false)?;
    let (ty, t) = judgment(&mut k, &dag)?;
    let trace = trace_step(&mut k, t, Stage::Demand)?;
    let method = graph(&mut k, ty, trace.step.method)?;
    assert_eq!(shadow.replay(&method)?, 1);
    input.push("named-body", 2, &source, &dag, &method);
    // The first pair of binders shadows earlier constructor names.
    for (body, order) in [
        ("leaf right => first right leaf", "y x"),
        ("x y => first x y", "x y"),
    ] {
        let full = format!("{prefix} = {body}\n{suffix}");
        let real = format!("{full}\n{goal}");
        let mut claim = modules.statement(&real, BUDGET)?;
        let before = claim.compile_proof(call)?;
        let expected = claim.compile_proof(&format!("use = x y => first {order}"))?;
        assert_eq!(claim.replay(&before)?, 1);
        assert_eq!(claim.replay(&expected)?, 1);
        assert!(claim.replay(&dag).is_err());
        let mut actual = Kernel::new(BUDGET);
        Parser::new(&full)?.run(&mut actual, false)?;
        let (goal_ty, term) = judgment(&mut actual, &before)?;
        let reached = trace_step(&mut actual, term, Stage::Demand)?;
        assert_eq!(graph(&mut actual, goal_ty, reached.head)?, expected);
        writeln!(input.data, "{real}\n\n{before}\n{expected}").unwrap();
    }
    Ok(())
}

// Two earlier transport declarations have the same type. Neither can
// prove a right node without first supplying a proof for a left node.
fn direct_definition(input: &mut Batch) -> Result<(), String> {
    let modules = Modules::default();
    let header = "%data tree : nat -> type where
          leaf : tree 0
          left : (0 i : nat, 1 x y : tree i) -> tree (add i 1)
          right : (0 i : nat, 1 x y : tree i) -> tree (add i 1)\n\
        p : (0 i : nat, 0 t : tree i) -> type";
    let change = "(0 i : nat, 0 x y : tree i) ->
       p (add i 1) (left i y x) -o p (add i 1) (right i x y)";
    let methods = "base : p 0 leaf\n\
        first : (0 i : nat, 1 x y : tree i) -> p (add i 1) (left i x y)\n\
        second : (0 i : nat, 1 x y : tree i) -> p (add i 1) (right i x y)";
    let goal = "%synth use : (0 i : nat, 1 x y : tree i) -> p (add i 1) (right i x y)";
    let call = "use = i x y => tree_caseDep (j t => p j t)
          {add i 1} (right i x y) <base,<first,second>>";
    let prefix = format!("{header}\nturn : {change}\nother : {change}\n{methods}");
    let source = format!("{prefix}\n{goal}");
    let mut shadow = modules.statement(&source, BUDGET)?;
    let dag = shadow.compile_proof(call)?;
    assert_eq!(shadow.replay(&dag)?, 1);
    let mut k = Kernel::new(BUDGET);
    Parser::new(&prefix)?.run(&mut k, false)?;
    let (ty, t) = judgment(&mut k, &dag)?;
    let trace = trace_step(&mut k, t, Stage::Demand)?;
    let method = graph(&mut k, ty, trace.step.method)?;
    assert_eq!(shadow.replay(&method)?, 1);
    input.push("direct-body", 4, &source, &dag, &method);
    for helper in ["turn", "other"] {
        let rhs = format!("i x y => {helper} i x y (first i y x)");
        let full = format!("{prefix} = {rhs}");
        let real = format!("{full}\n{goal}");
        let mut claim = modules.statement(&real, BUDGET)?;
        let before = claim.compile_proof(call)?;
        let expected = claim.compile_proof(&format!("use = {rhs}"))?;
        assert_eq!(claim.replay(&before)?, 1);
        assert_eq!(claim.replay(&expected)?, 1);
        let mut actual = Kernel::new(BUDGET);
        Parser::new(&full)?.run(&mut actual, false)?;
        let (goal_ty, term) = judgment(&mut actual, &before)?;
        let reached = trace_step(&mut actual, term, Stage::Demand)?;
        assert_eq!(graph(&mut actual, goal_ty, reached.head)?, expected);
        writeln!(input.data, "{real}\n\n{before}\n{expected}").unwrap();
    }
    // The same uses and domains, but the terminal subject is right i y x.
    let wrong = format!("{prefix} = i x y => turn i y x (first i x y)\n{goal}");
    assert!(modules.statement(&wrong, BUDGET).is_err());
    let opposite = format!(
        "{prefix}\n\
        %synth use : (0 i : nat, 1 x y : tree i) ->
          p (add i 1) (right i y x)"
    );
    let mut changed = modules.statement(&opposite, BUDGET)?;
    let swapped = changed.compile_proof("use = i x y => turn i y x (first i x y)")?;
    assert_eq!(changed.replay(&swapped)?, 1);
    assert!(shadow.replay(&swapped).is_err());
    writeln!(input.data, "{swapped}").unwrap();
    let reordered = format!("{header}\nother : {change}\nturn : {change}\n{methods}\n{goal}");
    writeln!(input.data, "{reordered}\n").unwrap();
    direct_chain(input, header, change, methods, goal, call)
}

// The selected method exposes turn, which exposes back. The two
// alternatives for back take the same arguments at the same types.
fn direct_chain(
    input: &mut Batch,
    header: &str,
    change: &str,
    methods: &str,
    goal: &str,
    call: &str,
) -> Result<(), String> {
    let modules = Modules::default();
    let reverse = "(0 i : nat, 0 x y : tree i, z : tree 0) ->
        p (add i 1) (left i x y) -o p (add i 1) (right i y x)";
    let signature = |back: &str, turn: &str, second: &str| {
        format!(
            "{header}\n\
            dup : tree 0 -> tree 0 -> tree 0\n\
            finish : {reverse}\n\
            twin : {reverse}\n\
            back : {reverse}{back}\n\
            turn : {change}{turn}\n\
            {methods}{second}"
        )
    };
    let opaque = signature("", "", "");
    let source = format!("{opaque}\n{goal}");
    let mut shadow = modules.statement(&source, BUDGET)?;
    let dag = shadow.compile_proof(call)?;
    let mut k = Kernel::new(BUDGET);
    Parser::new(&opaque)?.run(&mut k, false)?;
    let (ty, t) = judgment(&mut k, &dag)?;
    let trace = trace_step(&mut k, t, Stage::Demand)?;
    let method = graph(&mut k, ty, trace.step.method)?;
    assert_eq!(shadow.replay(&method)?, 1);
    input.push("direct-follow", 5, &source, &dag, &method);

    let body = " = i x y => turn i x y (first i y x)";
    let duplicate = |arg: &str| {
        let mut t = arg.to_owned();
        for _ in 0..7 {
            t = format!("(dup {t} {t})");
        }
        t
    };
    let seed = duplicate("leaf");
    let helper = format!(" = i x y h => back i y x {seed} h");
    let mut observe = |back: &str, turn: &str, target: &str| -> Result<(), String> {
        let full = signature(back, turn, body);
        let real = format!("{full}\n{goal}");
        let mut claim = modules.statement(&real, BUDGET)?;
        let before = claim.compile_proof(call)?;
        let expected = claim.compile_proof(&format!("use = i x y => {target} (first i y x)"))?;
        for proof in [&before, &expected] {
            assert_eq!(claim.replay(proof)?, 1);
        }
        let mut actual = Kernel::new(BUDGET);
        Parser::new(&full)?.run(&mut actual, false)?;
        let (ty, term) = judgment(&mut actual, &before)?;
        let reached = trace_step(&mut actual, term, Stage::Demand)?;
        assert_eq!(graph(&mut actual, ty, reached.head)?, expected);
        writeln!(input.data, "{real}\n\n{before}\n{expected}").unwrap();
        Ok(())
    };
    observe("", "", "turn i x y")?;
    observe("", &helper, &format!("back i y x {seed}"))?;
    observe(
        " = i x y z h => finish i x y z h",
        &helper,
        &format!("finish i y x {seed}"),
    )?;
    observe(
        " = i x y z h => twin i x y z h",
        &helper,
        &format!("twin i y x {seed}"),
    )?;

    // Each declaration alone is small and well typed. Substitution
    // duplicates the unrestricted argument at every leaf.
    let expansion = format!(" = i x y z h => finish i x y {} h", duplicate("z"));
    let large = format!("{}\n{goal}", signature(&expansion, &helper, body));
    modules.statement(&large, BUDGET)?;
    writeln!(input.data, "{large}\n").unwrap();
    Ok(())
}

// Specialize the same dependent transport to a closed tree and to
// two open recursive calls. Only the erased index is arithmetic.
fn direct_applications(input: &mut Batch) -> Result<(), String> {
    let modules = Modules::default();
    let header = "%data tree : nat -> type where
          yes : tree 0
          no : tree 0
          left : (0 i : nat, 1 x y : tree i) -> tree (add i 1)
          right : (0 i : nat, 1 x y : tree i) -> tree (add i 1)\n\
        p : (0 i : nat, 0 t : tree i) -> type";
    let change = "(0 i : nat, 0 x y : tree i) ->
       p (add i 1) (left i y x) -o p (add i 1) (right i x y)";
    let methods = "<a,<b,<first,second>>>";
    let ind = |x: &str| format!("(tree_ind (j t => p j t) {{i}} {x} {methods})");
    let recursive = format!(
        "i x y => turn i x y (first i y x {} {})",
        ind("y"),
        ind("x")
    );
    for (rule, fields, body, goal, args, expected) in [
        (
            "caseDep",
            "(0 i : nat, 1 x y : tree i) ->",
            "i x y => turn i x y (first i y x)",
            "p 1 (right (add 0 0) yes no)",
            "tree_caseDep (j t => p j t) {1} (right (add 0 0) yes no)",
            "turn (add 0 0) yes no (first (add 0 0) no yes)",
        ),
        (
            "ind",
            "(0 i : nat, 0 x y : tree i) -> p i x -o p i y -o",
            "i x y hx hy => turn i x y (first i y x hy hx)",
            "(0 i : nat, 1 x y : tree i) -> p (add i 1) (right i x y)",
            "i x y => tree_ind (j t => p j t) {add i 1} (right i x y)",
            recursive.as_str(),
        ),
    ] {
        let prefix = format!(
            "{header}\n\
            turn : {change}\n\
            other : {change}\n\
            a : p 0 yes\n\
            b : p 0 no\n\
            first : {fields} p (add i 1) (left i x y)\n\
            second : {fields} p (add i 1) (right i x y)"
        );
        let call = format!("use = {args} {methods}");
        let source = format!("{prefix}\n%synth use : {goal}");
        let mut shadow = modules.statement(&source, BUDGET)?;
        let dag = shadow.compile_proof(&call)?;
        let mut k = Kernel::new(BUDGET);
        Parser::new(&prefix)?.run(&mut k, false)?;
        let (ty, t) = judgment(&mut k, &dag)?;
        let trace = trace_step(&mut k, t, Stage::Demand)?;
        let method = graph(&mut k, ty, trace.step.method)?;
        assert_eq!(shadow.replay(&method)?, 1);

        let signature = format!("{prefix} = {body}");
        let real = format!("{signature}\n%synth use : {goal}");
        let mut claim = modules.statement(&real, BUDGET)?;
        let raw = claim.compile_proof(&call)?;
        let result = claim.compile_proof(&format!("use = {expected}"))?;
        let wrong = claim.compile_proof(&format!("use = {}", expected.replace("turn", "other")))?;
        for proof in [&raw, &result, &wrong] {
            assert_eq!(claim.replay(proof)?, 1);
        }
        let mut actual = Kernel::new(BUDGET);
        Parser::new(&signature)?.run(&mut actual, false)?;
        let (ty, term) = judgment(&mut actual, &raw)?;
        let step = trace_step(&mut actual, term, Stage::Demand)?;
        assert_eq!(graph(&mut actual, ty, step.head)?, result);
        let altered = if rule == "caseDep" {
            // The same natural index by computation, with a different
            // erased operand. The actual substitution retains its syntax.
            let changed = claim.compile_proof("use = turn 0 yes no (first 0 no yes)")?;
            assert_eq!(claim.replay(&changed)?, 1);
            changed
        } else {
            // The recursive calls still refer to the definition. A
            // graph from the opaque header omits its required body edge.
            let opaque = shadow.compile_proof(&format!("use = {expected}"))?;
            assert_eq!(shadow.replay(&opaque)?, 1);
            assert!(claim.replay(&opaque).is_err());
            opaque
        };
        assert_ne!(altered, result);
        input.push("direct-apply", 2, &source, &dag, &method);
        writeln!(
            input.data,
            "{rule}\n\n{real}\n\n{raw}\n{result}\n{wrong}\n{altered}"
        )
        .unwrap();
    }
    Ok(())
}

fn named_step(
    input: &mut Batch,
    rule: &str,
    signature: &str,
    target: &str,
    term: &str,
    kind: &str,
    again: Option<&str>,
) -> Result<(), String> {
    let modules = Modules::default();
    let mode = format!("{rule}\n");
    let source = format!("{signature}\n%synth use : {target}");
    let mut claim = modules.statement(&source, BUDGET)?;
    let dag = claim.compile_proof(term)?;
    assert_eq!(claim.replay(&dag)?, 1);
    let mut k = Kernel::new(BUDGET);
    Parser::new(signature)?.run(&mut k, false)?;
    let (goal, original) = judgment(&mut k, &dag)?;
    k.check_closed(original, goal, true)?;
    if kind == "named-stuck" {
        let (head, site) = trace_head(&mut k, original)?;
        assert!(site.is_none());
        assert_eq!(graph(&mut k, goal, head)?, dag);
        input.push(kind, 0, &source, &dag, &mode);
        return Ok(());
    }
    let live = trace_step(&mut k, original, Stage::Demand)?;
    assert_eq!(graph(&mut k, goal, live.reached)?, dag);
    let method = graph(&mut k, goal, live.step.method)?;
    let selected = graph(&mut k, goal, live.head)?;
    assert_eq!(claim.replay(&method)?, 1);
    assert_eq!(claim.replay(&selected)?, 1);
    assert_ne!(method, selected);
    let mut wrong = vec![selected];
    let (op, args) = spine(&k, live.site.result);
    if args.is_empty() {
        let right = k.push(Proj(false, live.site.handlers));
        let second = k.push(Proj(true, right));
        let swapped = live.site.plug(&mut k, second);
        wrong.push(graph(&mut k, goal, swapped)?);
    } else if kind == "tagged-unpaid" {
        let mut fields = args.clone();
        fields.swap(1, 2);
        if rule == "ind" {
            fields.swap(3, 4);
        }
        for arm in [op, k.whnf(op)?] {
            let changed = apply(&mut k, arm, &fields);
            let altered = live.site.plug(&mut k, changed);
            wrong.push(graph(&mut k, goal, altered)?);
        }
    } else {
        let mut change = |edit: fn(&mut [Id])| {
            let mut fields = args.clone();
            edit(&mut fields);
            let other = apply(&mut k, op, &fields);
            let changed = live.site.plug(&mut k, other);
            graph(&mut k, goal, changed)
        };
        wrong.push(change(|a| a.swap(1, 2))?);
        if rule == "ind" {
            wrong.push(change(|a| a.swap(3, 4))?);
            if matches!(kind, "tagged" | "tagged-typed") {
                // Only the erased hypothesis changes. The second child
                // still occurs in exactly one live recursive call.
                wrong.push(change(|a| a[3] = a[4])?);
            }
        }
    }
    // Vary the erased caller index while holding both later observations
    // byte-identical. A third endpoint uses the correct selected method
    // on exchanged concrete children, which also passes LF replay.
    if let Some(other) = again {
        let alternate = claim.compile_proof(other)?;
        assert_ne!(alternate, dag);
        assert_eq!(claim.replay(&alternate)?, 1);
        let (goal, t) = judgment(&mut k, &alternate)?;
        let repeated = trace_step(&mut k, t, Stage::Demand)?;
        assert_eq!(graph(&mut k, goal, repeated.reached)?, alternate);
        assert_eq!(graph(&mut k, goal, repeated.step.method)?, method);
        assert_eq!(graph(&mut k, goal, repeated.head)?, wrong[0]);
        let (arm, mut fields) = spine(&k, repeated.head);
        fields.swap(1, 2);
        let changed = apply(&mut k, arm, &fields);
        wrong.push(graph(&mut k, goal, changed)?);
        input.push("tagged-repeat", wrong.len(), &source, &dag, &mode);
        writeln!(input.data, "{alternate}").unwrap();
    } else {
        input.push(kind, wrong.len(), &source, &dag, &mode);
    }
    for altered in &wrong[1..] {
        if kind == "tagged-typed" {
            assert_eq!(claim.replay(altered)?, 1);
        } else {
            assert!(claim.replay(altered).is_err());
        }
    }
    writeln!(input.data, "{method}").unwrap();
    for changed in wrong {
        assert_ne!(changed, method);
        writeln!(input.data, "{changed}").unwrap();
    }
    Ok(())
}

// The selected method substitutes a higher-order field. Only when the
// enclosing case demands that function's result is a constructor visible.
fn resume_cases(input: &mut Batch) -> Result<(), String> {
    use Alternative::Handler;
    let signature = "a : type\n\
        l : a -o a\n\
        r : a -o a\n\
        %data box : type where
          left : a -o box
          right : a -o box\n\
        %data call : type where
          invoke : (a -o box) -o a -o call
          other : (a -o box) -o a -o call";
    let inner = |ctor: &str, side: &str| {
        format!(
            "(call_caseDep (q => box) ({ctor} (u => {side} u) x)
        <f y => f y, f y => f (r y)>)"
        )
    };
    let outer =
        |ctor: &str, side: &str| format!("x => box_case {{a}} {} <l, r>", inner(ctor, side));
    probe(
        input,
        signature,
        "a -o a",
        &outer("invoke", "left"),
        "x => l x",
        Stage::Resume,
        &[
            Handler(&outer("invoke", "right")),
            Handler(&outer("other", "left")),
            Handler(&format!(
                "x => box_case {{a}} {} <r,l>",
                inner("invoke", "left")
            )),
        ],
    )?;

    // The supplied lambda captures an older linear argument. Exchanging
    // that capture with the explicit field preserves the type and grades.
    let open = |captured: &str, field: &str| {
        format!(
            "x w => box_case {{a}} (call_caseDep (q => box)
         (invoke (u => left (join {captured} u)) {field}) <f y => f y, f y => f (r y)>) <l,r>"
        )
    };
    probe(
        input,
        &format!("{signature}\njoin : a -o a -o a"),
        "a -o a -o a",
        &open("x", "w"),
        "x w => l (join x w)",
        Stage::Resume,
        &[Handler(&open("w", "x"))],
    )?;

    // The projection blocks on a neutral result. The reached subject still
    // changes, but the caller's pending side remains attached verbatim.
    let projected = |proj: &str| {
        format!(
            "x => {proj} (box_case {{a & a}} {} h)",
            inner("invoke", "left")
        )
    };
    probe(
        input,
        &format!("{signature}\nh : (a -o (a & a)) & (a -o (a & a))"),
        "a -o a",
        &projected("fst"),
        "x => fst (fst h x)",
        Stage::Resume,
        &[Handler(&projected("snd"))],
    )?;

    // The input field supplies a visible argument. After dispatch the
    // same variable may be passed directly or under an opaque operation.
    // The latter lacks explicit natural syntax but still runs in LF.
    for (stage, domain, param, argument, result) in [
        (Stage::Resume, "nat -o ", "1 x : nat", "y", "x"),
        (Stage::Stalled, "nat -o ", "1 x : nat", "(op y)", "(op x)"),
        (
            Stage::Resume,
            "(0 i : nat) -> ",
            "0 x : nat",
            "(add y 1)",
            "(add x 1)",
        ),
        (Stage::Resume, "(0 t : type) -> ", "0 x : type", "y", "x"),
    ] {
        let call = |side: &str| {
            format!(
                "x => box_case {{a}} (call_caseDep (q => box)
             (invoke (u => {side} u) x) <f y => f {argument}, blank>) <l,r>"
            )
        };
        probe(
            input,
            &format!(
                "a : type\n\
                op : nat -o nat\n\
                l : {domain}a\n\
                r : {domain}a\n\
                %data box : type where
                  left : {domain}box
                  right : {domain}box\n\
                blank : box\n\
                %data call : type where
                  invoke : ({domain}box) -o {domain}call
                  skip : call"
            ),
            &format!("({param}) -> a"),
            &call("left"),
            &format!("x => l {result}"),
            stage,
            &[Handler(&call("right"))],
        )?;
    }

    // An arm with only one visible lambda does not supply a full Core prefix.
    let short = |side: &str| {
        format!(
            "x => box_case {{a}} (call_case {{box}} (invoke (u => {side} u) x)
         <f => f, f => f>) <l,r>"
        )
    };
    probe(
        input,
        signature,
        "a -o a",
        &short("left"),
        "x => l x",
        Stage::Partial,
        &[Handler(&short("right"))],
    )?;
    Ok(())
}

fn handlers(input: &mut Batch) -> Result<(), String> {
    use Alternative::{Handler, StopEarly};
    use Stage::{Beta, Neutral, Prefix};
    let simple = "a : type\n\
        l : a -o a\n\
        r : a -o a\n\
        %data box : type where
          left : a -o box
          right : a -o box";
    let choose = |ctor: &str| format!("x => box_case {{a}} ({ctor} x) <y => l y, z => r z>");
    probe(
        input,
        simple,
        "a -o a",
        &choose("right"),
        "x => r x",
        Beta,
        &[Handler(&choose("left"))],
    )?;

    // The first substitution crosses a binder. Closing the outer
    // lambda must not capture the linear field in its place.
    let capture = |ctor: &str| {
        format!(
            "x => box_case {{a -o a}} ({ctor} x)
        <u v => pair u v, u v => pair v u>"
        )
    };
    probe(
        input,
        &format!("{simple}\npair : a -o a -o a"),
        "a -o a -o a",
        &capture("left"),
        "x v => pair x v",
        Beta,
        &[Handler(&capture("right"))],
    )?;

    // Erased type arguments also perform an actual LF beta step.
    let typed = "a : type\n\
        l : (0 t : type) -> a\n\
        r : (0 t : type) -> a\n\
        %data box : type where
          left : (0 t : type) -> box
          right : (0 t : type) -> box";
    let erased = |ctor: &str| format!("t => box_case {{a}} ({ctor} t) <u => l u, v => r v>");
    probe(
        input,
        typed,
        "(0 t : type) -> a",
        &erased("left"),
        "t => l t",
        Beta,
        &[Handler(&erased("right"))],
    )?;

    // Two erased type fields alternate with two linear terms. Giving
    // either pair in the opposite order still produces checked evidence.
    let bundle = "a : type\n\
        pack : (0 t : type, 1 x : a, 0 u : type) -> a -o a\n\
        %data bundle : type where
          send : (0 t : type, 1 x : a, 0 u : type) -> a -o bundle
          stop : bundle\n\
        empty : a";
    let send = |args: &str| {
        format!("t x u y => bundle_case {{a}} (send {args}) <i p j q => pack i p j q, empty>")
    };
    probe(
        input,
        bundle,
        "(0 t : type, 1 x : a, 0 u : type) -> a -o a",
        &send("t x u y"),
        "t x u y => pack t x u y",
        Beta,
        &[Handler(&send("u x t y")), Handler(&send("t y u x"))],
    )?;

    // The last application belongs to the caller. Returning its final
    // answer would conceal an extra beta beyond the two method fields.
    let packet = "a : type\n\
        %data packet : type where
          front : a -o a -o packet
          back : a -o a -o packet";
    let pending = |ctor: &str| {
        format!(
            "x y w => packet_case {{a -o a}} ({ctor} x y)
            <u v z => join u v z, u v z => join v u z> w"
        )
    };
    probe(
        input,
        &format!("{packet}\njoin : a -o a -o a -o a"),
        "a -o a -o a -o a",
        &pending("front"),
        "x y w => join x y w",
        Stage::Pending,
        &[Handler(&pending("back"))],
    )?;

    // A neutral result blocks the enclosing case. Even though no
    // constructor is exposed, its subject retains the contracted method.
    let nested = |ctor: &str| {
        format!(
            "x y => token_case {{a}}
            (packet_case {{token}} ({ctor} x y) <u v => wrap u v, u v => wrap v u>) h"
        )
    };
    probe(
        input,
        &format!(
            "{packet}\n\
            %data token : type where
              here : token
              there : token\n\
            wrap : a -o a -o token\n\
            h : a & a"
        ),
        "a -o a -o a",
        &nested("front"),
        "x y => token_case {a} (wrap x y) h",
        Beta,
        &[Handler(&nested("back"))],
    )?;

    // The identity arm consumes just one field. A second lambda
    // appears only after substituting the function argument.
    let partial =
        |op: &str| format!("x => call_case {{a}} (invoke (u => {op} u) x) <f => f, stop>");
    probe(
        input,
        "a : type\n\
        l : a -o a\n\
        r : a -o a\n\
        stop : a\n\
        %data call : type where
          invoke : (a -o a) -o a -o call
          empty : call",
        "a -o a",
        &partial("l"),
        "x => l x",
        Stage::Partial,
        &[Handler(&partial("r"))],
    )?;

    // Selecting the middle branch needs both projections. Keep all
    // arguments including the erased index and the pending sibling.
    let parcel = "a : type\n\
        l : a -o a -o a -o a\n\
        r : a -o a -o a -o a\n\
        outer : a -o a\n\
        other : a -o a\n\
        %data parcel : nat -> type where
          one : (0 i : nat) -> a -o a -o parcel (add i 2)
          two : (0 i : nat) -> a -o a -o parcel (add i 2)
          three : (0 i : nat) -> a -o a -o parcel (add i 2)";
    let mixed = |ctor: &str, sibling: &str| {
        format!(
            "n x y w => parcel_caseDep (i b => a -o a)
             {{add n (add 1 1)}} ({ctor} n x y)
             <i p q t => l p q t, <i p q t => r q p t, i p q t => r p q t>> ({sibling} w)"
        )
    };
    probe(
        input,
        parcel,
        "(0 n : nat) -> a -o a -o a -o a",
        &mixed("two", "outer"),
        "n x y w => r y x (outer w)",
        Prefix(3),
        &[
            Handler(&mixed("three", "outer")),
            StopEarly(&mixed("two", "other")),
        ],
    )?;

    // Both recursive calls have known object types. Substitute them
    // after the constructor fields, without reducing either child.
    probe(
        input,
        "%data tree : nat -> type where
          leaf : tree 0
          bud : tree 0
          fork : (0 i : nat, 1 l : tree i, r : tree i) -> tree (add i 1)",
        "tree (add 0 1)",
        "tree_ind (i b => tree i) {add 0 1} (fork 0 leaf bud)
          <bud, <leaf, i l r u v => fork i u v>>",
        "fork 0 bud leaf",
        Stage::Prefix(5),
        &[0, 1].map(Alternative::EagerChild),
    )?;

    // An opaque handler is a valid dispatch without an inline selection.
    let stuck = |ctor: &str| format!("x h => box_case {{a}} ({ctor} x) h");
    probe(
        input,
        simple,
        "a -o ((a -o a) & (a -o a)) -o a",
        &stuck("left"),
        "x h => fst h x",
        Neutral,
        &[Handler(&stuck("right"))],
    )?;
    Ok(())
}

#[test]
#[ignore = "compare case and induction steps with independent Lean graph judgments"]
fn case_steps() -> Result<(), String> {
    use Alternative::*;

    let mut input = Batch::default();
    // Swapping these two fields preserves typing but changes the result.
    let one = "%data only : type where\n  two : nat -o nat -o only\nh : nat -o nat -o nat";
    probe(
        &mut input,
        one,
        "nat",
        "only_case {nat} (two 4 3) h",
        "h 4 3",
        Stage::Root,
        &[Witness("h 3 4")],
    )?;
    let choices = "%data marker : type where
          mark : marker\n\
        %data choice : type where
          red : choice
          green : choice
          blue : choice\n\
        h : nat & (nat & nat)";
    for (ctor, result, other) in [
        ("red", "fst h", "fst (snd h)"),
        ("green", "fst (snd h)", "snd (snd h)"),
        ("blue", "snd (snd h)", "fst h"),
    ] {
        probe(
            &mut input,
            choices,
            "nat",
            &format!("choice_case {{nat}} {ctor} h"),
            result,
            Stage::Root,
            &[Witness(other)],
        )?;
    }
    let pack = "%data pack : type where
          box : (0 a : type) -> a -o pack\n\
        openBox : (0 a : type) -> a -o nat";
    probe(
        &mut input,
        pack,
        "nat",
        "pack_case {nat} (box nat 7) openBox",
        "openBox nat 7",
        Stage::Root,
        &[Witness("openBox nat 8")],
    )?;
    // Named values keep this graph in Core. The identity checks at both
    // grades, so even swapping the erased types or changing just one
    // arrow grade gives a well-typed but incorrect immediate reduct.
    let parcel = "x : nat\n\
        y : nat\n\
        %data parcel : type where
          seal : (0 r s : type) -> r -o nat -> nat -o parcel
          empty : parcel\n\
        h : ((0 r s : type) -> r -o nat -> nat -o nat) & nat";
    probe(
        &mut input,
        parcel,
        "nat",
        "parcel_case {nat} (seal (nat -o nat) (nat -> nat) (n => n) x y) h",
        "fst h (nat -o nat) (nat -> nat) (n => n) x y",
        Stage::Root,
        &[
            Witness("fst h (nat -> nat) (nat -o nat) (n => n) x y"),
            Witness("fst h (nat -> nat) (nat -> nat) (n => n) x y"),
            Witness("fst h (nat -o nat) (nat -> nat) (n => n) y x"),
            MissingField,
        ],
    )?;
    let packet = "%data packet : nat -> type where
          send : (0 i : nat) -> (nat -o nat) -> (nat -o nat) -o packet (add i 1)
          none : packet 0";
    let subject = "(send 1 (n => n) (m => m))";
    let handler = "<i f g => f (g 4), 0>";
    for index in ["add 1 1", "2", "mul 1 2"] {
        probe(
            &mut input,
            packet,
            "nat",
            &format!("packet_case {{nat}} {{{index}}} {subject} {handler}"),
            "4",
            Stage::Root,
            &[Normal],
        )?;
    }
    // Only the closed subexpression in the index computes. The two
    // erased binders, linear fields and arms are pairwise interchangeable
    // by type, so replay alone cannot detect these wrong steps.
    let open = "%data parcel : nat -> type where
          send : (0 i : nat) -> nat -o nat -o parcel (add i 2)
          save : (0 i : nat) -> nat -o nat -o parcel (add i 2)";
    let handler = "(0 i : nat) -> nat -o nat -o nat";
    probe(
        &mut input,
        open,
        &format!("(0 n m : nat) -> nat -o nat -o (({handler}) & ({handler})) -o nat"),
        "n m x y h => parcel_case {nat} {add n (add 1 1)} (send n x y) h",
        "n m x y h => fst h n x y",
        Stage::Replay,
        &[
            Witness("n m x y h => fst h m x y"),
            Witness("n m x y h => fst h n y x"),
            Witness("n m x y h => snd h n x y"),
        ],
    )?;
    probe(
        &mut input,
        &format!("combine : nat -o nat -o nat\n{open}"),
        "(0 n : nat) -> nat -o nat -o nat",
        "n x y => parcel_case {nat} {add n 2} (send n x y)
            <i a b => combine a b, i a b => combine b a>",
        "n x y => combine x y",
        Stage::Under,
        &[Normal],
    )?;
    // Core counts both type and term binders in the graph, but only
    // terms in evidence. The second type binder shifts the type of x.
    probe(
        &mut input,
        "%data parcel : type where
          seal : (0 t : type) -> t -o t -o parcel
          empty : parcel",
        "(0 a : type, 1 x : a, 0 b : type, 1 y : a) ->
            (((0 t : type) -> t -o t -o b) & b) -o b",
        "a x b y h => parcel_case {b} (seal a x y) h",
        "a x b y h => fst h a x y",
        Stage::Replay,
        &[Witness("a x b y h => fst h a y x")],
    )?;
    // The open result depends on both the outer motive and index.
    // A constant motive agrees at n yet changes the actual operand.
    probe(
        &mut input,
        "%data parcel : nat -> type where
          send : (0 q : nat -> type, 0 i : nat) -> q i -o q i -o parcel (add i 2)
          stop : parcel 0",
        "(0 p : nat -> type, 0 n : nat) -> p n -o p n -o
            (((0 q : nat -> type, 0 i : nat) -> q i -o q i -o p n) & p n) -o p n",
        "p n x y h => parcel_case {p n} {add n (add 1 1)} (send (j => p j) n x y) h",
        "p n x y h => fst h (j => p j) n x y",
        Stage::Replay,
        &[Witness("p n x y h => fst h (j => p n) n x y")],
    )?;
    // Both indices agree at the constructor and at the neutral subject.
    // Switching the captured motive to the other coordinate still checks,
    // but the outer case must retain its exact dependent operand.
    let field = "(point_caseDep (i j ignore => p j) {n} {n} x y)";
    probe(
        &mut input,
        "%data point : nat -> nat -> type where
          origin : point 0 0\n\
        %data parcel : type where
          send : (0 q : nat -> type, 0 i : nat) -> q i -o parcel
          stop : parcel",
        "(0 p : nat -> type, 0 n : nat) -> point n n -o p 0 -o
            (((0 q : nat -> type, 0 i : nat) -> q i -o p n) & p n) -o p n",
        &format!("p n x y h => parcel_case {{p n}} (send (j => p j) n {field}) h"),
        &format!("p n x y h => fst h (j => p j) n {field}"),
        Stage::Replay,
        &[Witness(
            "p n x y h => fst h (j => p j) n (point_caseDep (i j ignore => p i) {n} {n} x y)",
        )],
    )?;
    // The outer projection remains neutral. The head evaluator returns
    // its input, although it selected a method underneath the application.
    let token = "%data token : type where\n  here : token\n  there : token";
    probe(
        &mut input,
        &format!("{token}\nh : (nat -o (nat & nat)) & (nat -o (nat & nat))"),
        "nat -o nat",
        "x => fst (token_case {nat -o (nat & nat)} here h x)",
        "x => fst (fst h x)",
        Stage::Replay,
        &[Witness("x => fst (snd h x)"), Unchanged],
    )?;
    // A sum elimination demands its scrutinee. Both handlers have the
    // same type, so a swap passes typing but changes the retained frame.
    probe(
        &mut input,
        &format!("{token}\na : type\nh : (a -o (a + a)) & (a -o (a + a))\nf : a -o a\ng : a -o a"),
        "a -o a",
        "x => cases (token_case {a -o (a + a)} there h x) f g",
        "x => cases (snd h x) f g",
        Stage::Replay,
        &[Witness("x => cases (snd h x) g f")],
    )?;
    // Both projections read the very same graph node. Only the function
    // occurrence takes a step. Reducing its argument as well would be
    // convertible but would no longer describe this one contraction.
    let pair = "((a -o a) -o a -o a) & (a -o a)";
    let shared = format!("(token_case {{{pair}}} here h)");
    probe(
        &mut input,
        &format!("{token}\na : type\nh : ({pair}) & ({pair})"),
        "a -o a",
        &format!("x => fst {shared} (snd {shared}) x"),
        &format!("x => fst (fst h) (snd {shared}) x"),
        Stage::Replay,
        &[
            Witness(&format!("x => fst {shared} (snd (fst h)) x")),
            Witness("x => fst (fst h) (snd (fst h)) x"),
        ],
    )?;
    // The method gets the constructor index before the surrounding
    // application supplies its live field. The projection must survive.
    let arm = "(0 i : nat) -> p n -o (p n & p n)";
    probe(
        &mut input,
        "%data packet : nat -> type where
          send : (0 i : nat) -> packet (add i 1)
          alt : (0 i : nat) -> packet (add i 1)\n\
        p : nat -> type",
        &format!("(0 n : nat) -> p n -o (({arm}) & ({arm})) -o p n"),
        "n x h => snd (packet_case {p n -o (p n & p n)} {add n 1} (send n) h x)",
        "n x h => snd (fst h n x)",
        Stage::Replay,
        &[Witness("n x h => fst (fst h n x)")],
    )?;
    // Both open indices convert by folding their closed subexpressions.
    // The selected arm must receive the original indices, the erased
    // type and both linear fields in order. All alternatives replay.
    let indexed = "p : nat -> nat -> type\n\
        %data marker : type where
          mark : marker\n\
        %data parcel : nat -> nat -> type where
          send : (0 i j : nat, 0 t : type) -> t -o t -o parcel (add i 2) (mul j 3)
          save : (0 i j : nat, 0 t : type) -> t -o t -o parcel (add i 2) (mul j 3)";
    let arm = "(0 i j : nat, 0 t : type) -> t -o t -o p (add i 2) (mul j 3)";
    probe(
        &mut input,
        indexed,
        &format!(
            "(0 a : type, 0 n m : nat) -> a -o a -o (({arm}) & ({arm})) -o p (add n 2) (mul m 3)"
        ),
        "a n m x y h => parcel_caseDep (i j ignored => p i j)
            {add n (add 1 1)} {mul m (add 1 2)} (save n m a x y) h",
        "a n m x y h => snd h n m a x y",
        Stage::Demand,
        &[
            Witness("a n m x y h => fst h n m a x y"),
            Witness("a n m x y h => snd h n m a y x"),
        ],
    )?;
    // The unary result motive captures a binary family. A field
    // specializes another binary motive on the diagonal, so swapping
    // its parameters preserves the result and uses but changes the term.
    probe(
        &mut input,
        "%data tagged : nat -> type where
          tag : (0 i : nat, 0 p : nat -> nat -> type) -> p i i -o tagged i",
        "(0 q : nat -> nat -> type, 0 n : nat) -> q n n -o
            ((0 i : nat, 0 p : nat -> nat -> type) -> p i i -o (q i n & q i n)) -o q n n",
        "q n x h => fst (tagged_caseDep (i b => q i n & q i n) {n} (tag n (u v => q u v) x) h)",
        "q n x h => fst (h n (u v => q u v) x)",
        Stage::Demand,
        &[Witness("q n x h => fst (h n (u v => q v u) x)")],
    )?;
    // A nullary motive still binds the erased subject. The projected
    // inline handler has lost its annotation at the observed step.
    probe(
        &mut input,
        "%data token : type where\n  put : nat -o token\n  stop : token",
        "nat -o nat",
        "x => token_caseDep (ignored => nat) (put x) <u => u, 0>",
        "x => x",
        Stage::Demand,
        &[Normal],
    )?;
    check_induction_boundary(token)?;
    // Nonrecursive induction still requires a reusable algebra. Both
    // projections check, but only the selected branch is the contraction.
    let choose = "h => token_ind (b => nat) here h";
    let linear = format!("{token}\n%synth use : (nat & nat) -o nat");
    assert!(Modules::default()
        .statement(&linear, BUDGET)?
        .compile_proof(&format!("use = {choose}"))
        .is_err());
    probe(
        &mut input,
        token,
        "(nat & nat) -> nat",
        choose,
        "h => fst h",
        Stage::Demand,
        &[Witness("h => snd h")],
    )?;

    // The first child is linear and precedes the last natural field.
    // The second is reusable. Their hypotheses follow *all* fields,
    // each at its own instantiated pair of indices.
    let tree = "%data tree : nat -> nat -> type where
          leaf : tree 0 1
          fork : (0 i j : nat, 1 l : tree (add i 2) j,
            0 k : nat, r : tree i (mul k j)) -> tree k (add i j)";
    let fold = "tree_ind (i j t => tree i j)";
    let algebra = "<leaf, i j l k r u v => fork i j u k v>";
    let rhs = |index: &str| {
        format!(
            "m n a x y => fork n m
         ({fold} {{add n 2}} {{m}} x {algebra}) (add a 2)
         ({fold} {{n}} {{{index}}} y {algebra})"
        )
    };
    // Changing only the spelling of the second child's index preserves
    // conversion and grades. The immediate step must still distinguish it.
    probe(
        &mut input,
        tree,
        "(0 m n a : nat) -> tree (add n 2) m -o tree n (mul (add a 2) m) ->
            tree (add a 2) (add n m)",
        &format!("m n a x y => {fold} {{add a 2}} {{add n m}} (fork n m x (add a 2) y) {algebra}"),
        &rhs("mul (add a 2) m"),
        Stage::Demand,
        &[Normal, ChildIndex(&rhs("mul (add a (add 1 1)) m"))],
    )?;
    blocked_subjects(&mut input, token)?;
    // The inner case is demanded although its result remains neutral.
    // Keep the outer motive, handlers, and closing lambda exactly intact.
    for (outer, inner) in [
        ("token_case {nat}", "token_caseDep (b => token)"),
        ("token_ind (b => nat)", "token_case {token}"),
    ] {
        probe(
            &mut input,
            &format!("{token}\ng : nat & nat"),
            "(token & token) -o nat",
            &format!("h => {outer} ({inner} here h) g"),
            &format!("h => {outer} (fst h) g"),
            Stage::Demand,
            &[Witness(&format!("h => {outer} (snd h) g")), Unchanged],
        )?;
    }
    // Two subjects under a lambda, with different operators on each
    // layer. Conversion equates the middle indices, but a raw step must
    // preserve the unreduced spelling outside the inner case.
    let outer = |index: &str, value: &str| {
        format!(
            "n h => token_ind (b => nat)
              (parcel_caseDep (i b => token) {{{index}}} ({value}) ack) g"
        )
    };
    let index = "add n (add 1 1)";
    probe(
        &mut input,
        &format!(
            "{token}\n\
            %data parcel : nat -> type where
              send : (0 i : nat) -> parcel i\n\
            ack : (0 i : nat) -> token\n\
            g : nat & nat"
        ),
        "(0 n : nat) -> (parcel (add n 2) & parcel (add n 2)) -o nat",
        &outer(index, "token_case {parcel (add n 2)} here h"),
        &outer(index, "fst h"),
        Stage::Demand,
        &[Witness(&outer("add n 2", "fst h"))],
    )?;
    // Sharing does not transfer demand from subject to handler. A wrong
    // occurrence and a double update both retain the original type.
    let shared = "(stamp_ind (b => stamp) press ink)";
    probe(
        &mut input,
        "%data stamp : type where\n  press : stamp\nink : stamp",
        "stamp",
        &format!("stamp_case {{stamp}} {shared} {shared}"),
        &format!("stamp_case {{stamp}} ink {shared}"),
        Stage::Demand,
        &[Sibling, Witness("stamp_case {stamp} ink ink")],
    )?;
    // The selected element is under two pair projections. Both
    // constructors and both handler projections have the same type.
    probe(
        &mut input,
        &format!("{token}\na : type\nh : a & a"),
        "a",
        "token_case {a} (fst (snd <here, <there, here>>)) h",
        "snd h",
        Stage::Reached {
            call: "token_case {a} there h",
            wrong: "token_case {a} here h",
        },
        &[Witness("fst h")],
    )?;
    // The selected method stays under the caller's subject frame.
    probe(
        &mut input,
        &format!("{token}\ng : nat & nat"),
        "(token & token) -o nat",
        "h => token_caseDep (b => nat) (token_case {token} (snd <there, here>) h) g",
        "h => token_caseDep (b => nat) (fst h) g",
        Stage::Reached {
            call: "h => token_caseDep (b => nat) (token_case {token} here h) g",
            wrong: "h => token_caseDep (b => nat) (token_case {token} there h) g",
        },
        &[Witness("h => token_caseDep (b => nat) (snd h) g")],
    )?;
    // The open index converts without changing its spelling. Both
    // constructor alternatives consume the same two linear fields.
    let arm = "(0 i : nat) -> nat -o nat -o nat";
    let select =
        |value: &str| format!("n x y => parcel_ind (i b => nat) {{add n (add 1 1)}} ({value}) h");
    probe(
        &mut input,
        &format!("{open}\nh : ({arm}) & ({arm})"),
        "(0 n : nat) -> nat -o nat -o nat",
        &select("snd <send n x y, save n y x>"),
        "n x y => snd h n y x",
        Stage::Reached {
            call: &select("save n y x"),
            wrong: &select("send n x y"),
        },
        &[Witness("n x y => fst h n x y")],
    )?;
    // Identical projections share a graph address. Selection must
    // leave the second occurrence, in the handler, unreduced.
    let both = "(fst <press, ink>)";
    probe(
        &mut input,
        "%data stamp : type where\n  press : stamp\nink : stamp",
        "stamp",
        &format!("stamp_case {{stamp}} {both} {both}"),
        both,
        Stage::Reached {
            call: &format!("stamp_case {{stamp}} press {both}"),
            wrong: &format!("stamp_case {{stamp}} {both} press"),
        },
        &[Witness("press")],
    )?;
    projection_paths(&mut input, token, open)?;
    constructor_paths(&mut input)?;
    handlers(&mut input)?;
    resume_cases(&mut input)?;
    definition_cases(&mut input)?;
    closed_definition(&mut input)?;
    definition_chain(&mut input)?;
    named_cases(&mut input)?;
    named_definition(&mut input)?;
    direct_definition(&mut input)?;
    direct_applications(&mut input)?;
    natural_handlers(&mut input)?;
    prefix_handlers(&mut input)?;
    object_handlers(&mut input)?;
    let input = input.finish();
    let mut child = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "CaseMethodCases.lean",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
    Ok(())
}
