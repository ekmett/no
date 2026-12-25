//! Trace the first data step in the actual weak-head evaluator. Rebuild
//! its enclosing eliminations and check that precise term in Lean.
use super::*;
use crate::lf_parse::{events, Modules, Parser, Scope};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

const BUDGET: usize = 100_000;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    Neutral,
    Opaque,
    Beta,
    Prefix(usize),
    Pending,
    Partial,
}

enum Alternative<'a> {
    Handler(Stage, &'a str),
    StopEarly(usize, &'a str),
    EagerChild {
        fields: usize,
        which: usize,
    },
    Witness(&'a str),
    ChildIndex(&'a str),
    Sibling,
    Selection {
        reached: &'a str,
        wrong_call: &'a str,
        wrong_result: &'a str,
    },
    Partial,
    Unchanged,
    Normal,
}

impl Alternative<'_> {
    fn stage(&self) -> Option<Stage> {
        match self {
            Self::Handler(stage, _) => Some(*stage),
            Self::EagerChild { fields, .. } => Some(Stage::Prefix(*fields)),
            Self::StopEarly(n, _) => Some(Stage::Prefix(*n)),
            _ => None,
        }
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
}

// Record the actual weak-head stack on the way out of the first data
// step. Leading pair selections have already returned by then. An open
// elimination that still awaits the step remains in its context.
#[derive(Clone, Copy)]
pub(in crate::lf) enum Frame {
    Apply(Id),
    Project(bool),
    Cases(Id, Id),
    Subject(Id, Id),
}

impl Frame {
    fn plug(self, k: &mut Kernel, t: Id) -> Id {
        let node = match self {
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

    pub(in crate::lf) fn retain_frame(&mut self, pending: bool, frame: Frame) {
        if pending {
            if let Some(first) = &mut self.observed_case {
                first.frames.push(frame);
            }
        }
    }
}

struct Step {
    reached: Id,
    immediate: Id,
    stages: Vec<Id>,
    head: Id,
    contextual: bool,
    projected: bool,
    subjects: usize,
}

fn apply(k: &mut Kernel, head: Id, args: &[Id]) -> Id {
    args.iter().fold(head, |f, &x| k.push(App(f, x)))
}

// Follow the evaluator only at the method head. The untouched spine
// includes original constructor fields and any induction hypotheses.
fn follow(k: &mut Kernel, result: Id, stage: Stage) -> Result<Vec<Id>, String> {
    let (method, args) = spine(k, result);
    assert!(matches!(k.node(method), Proj(..)));
    let arm = k.whnf(method)?;
    assert!(k.observed_case.is_none());
    if stage == Stage::Neutral {
        assert_eq!(arm, method);
        return Ok(Vec::new());
    }
    assert!(matches!(k.node(arm), Lam(..)));
    let chosen = apply(k, arm, &args);
    let mut stages = vec![chosen];
    if let Stage::Prefix(n) = stage {
        // Only lambdas visible before substitution count. Supply the
        // expected prefix and put back the entire untouched tail.
        assert!(0 < n && n <= args.len());
        let (front, rest) = args.split_at(n);
        let mut body = arm;
        for _ in front {
            let Lam(_, next) = k.node(body) else {
                return Err("missing method binder".into());
            };
            body = next;
        }
        let call = apply(k, arm, front);
        let beta = k.whnf(call)?;
        if matches!(k.node(body), Lam(..)) {
            assert!(matches!(k.node(beta), Lam(..)));
        } else {
            // A short arm stops at the original neutral head.
            assert_eq!(spine(k, body).0, spine(k, beta).0);
        }
        stages.push(apply(k, beta, rest));
    } else if stage != Stage::Opaque {
        // Count only the lambdas exposed in the selected arm. For a
        // shorter prefix, evaluation can reveal another lambda supplied
        // by a field, but this is not part of the dispatch contract.
        let mut body = arm;
        let complete = args.iter().all(|_| {
            if let Lam(_, next) = k.node(body) {
                body = next;
                true
            } else {
                false
            }
        });
        assert_eq!(complete, stage != Stage::Partial);
        if complete {
            // These arms stop at a neutral term or a residual lambda.
            // Do not reattach the caller's frames until this returns.
            stages.push(k.whnf(chosen)?);
        }
    }
    assert!(k.observed_case.is_none());
    Ok(stages)
}

// Opening a lambda is a test operation. Weak-head evaluation of the
// resulting body decides which contraction is observed. Its final
// result may discard that work, as with a neutral projection.
fn trace_step(k: &mut Kernel, t: Id, stage: Option<Stage>) -> Result<Step, String> {
    if let Lam(name, body) = k.node(t) {
        let inside = trace_step(k, body, stage)?;
        return Ok(Step {
            reached: k.push(Lam(name, inside.reached)),
            immediate: k.push(Lam(name, inside.immediate)),
            stages: inside
                .stages
                .into_iter()
                .map(|x| k.push(Lam(name, x)))
                .collect(),
            head: k.push(Lam(name, inside.head)),
            contextual: true,
            projected: inside.projected,
            subjects: inside.subjects,
        });
    }
    k.observed_case = None;
    let head = k.whnf(t)?;
    let Observation {
        prefix,
        value,
        handlers,
        result,
        frames,
    } = k.observed_case.take().ok_or("no demanded case")?;
    let applied = k.push(App(prefix, value));
    let call = k.push(App(applied, handlers));
    let operator = spine(k, prefix).0;
    let stages = match stage {
        Some(stage) => follow(k, result, stage)?,
        None => Vec::new(),
    };
    if stage == Some(Stage::Pending) {
        assert!(frames.iter().any(|f| matches!(f, Frame::Apply(_))));
    }
    let mut plug = |t| frames.iter().fold(t, |x, frame| frame.plug(k, x));
    Ok(Step {
        reached: plug(call),
        immediate: plug(result),
        stages: stages.into_iter().map(plug).collect(),
        subjects: frames
            .iter()
            .filter(|f| matches!(f, Frame::Subject(..)))
            .count(),
        head,
        contextual: !frames.is_empty(),
        projected: k
            .constructors
            .values()
            .any(|c| c.cases[1..].contains(&operator)),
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

// A projection must keep both recursive operands intact. Evaluate just
// one saturated child to obtain a convertible, premature alternative.
fn early_child(
    k: &mut Kernel,
    original: Id,
    step: &Step,
    fields: usize,
    which: usize,
) -> Result<(Id, Vec<Id>), String> {
    let [selected, beta] = step.stages.as_slice() else {
        return Err("expected a selected method and its field substitutions".into());
    };
    let (arm, mut args) = spine(k, *selected);
    let (method, original_args) = spine(k, step.immediate);
    assert_eq!(original_args, args);
    let (residual, pending) = spine(k, *beta);
    assert_eq!(pending, args[fields..]);
    let fold = spine(k, original).0;
    let child = args[fields..]
        .iter_mut()
        .filter(|id| spine(k, **id).0 == fold)
        .nth(which)
        .ok_or("missing induction hypothesis")?;
    let reduced = k.whnf(*child)?;
    assert_ne!(*child, reduced);
    assert!(k.equal(*child, reduced)?);
    *child = reduced;
    Ok((
        apply(k, method, &args),
        vec![apply(k, arm, &args), apply(k, residual, &args[fields..])],
    ))
}

fn probe(
    input: &mut String,
    signature: &str,
    target: &str,
    lhs: &str,
    expected: &str,
    alternatives: &[Alternative<'_>],
) -> Result<(), String> {
    let modules = Modules::default();
    let source = format!("{signature} %synth use : {target}.");
    let mut claim = modules.statement(&source, BUDGET)?;
    let before = claim.compile_proof(&format!("use = {lhs}."))?;
    let rows = events::run(&modules, &source, &before, None, BUDGET)?;

    let mut k = Kernel::new(BUDGET);
    let mut parser = Parser::new(signature)?;
    parser.run(&mut k, false)?;
    let (ty, original) = judgment(&mut k, &before)?;
    k.check_closed(original, ty, true)?;
    let stage = alternatives.first().and_then(Alternative::stage);
    assert!(alternatives.iter().all(|a| a.stage() == stage));
    let step = trace_step(&mut k, original, stage)?;
    let raw = step.immediate;
    let observed = graph(&mut k, ty, step.reached)?;
    let after = graph(&mut k, ty, raw)?;
    let inline = step.contextual
        && alternatives
            .iter()
            .any(|a| matches!(a, Alternative::Normal));
    let output_rows = if let Some(stage) = stage {
        assert_eq!(before, observed);
        // The input supplies the lost annotation. A selected lambda
        // application need not support inference as an isolated term.
        match stage {
            Stage::Neutral => "neutral\n",
            Stage::Opaque => "opaque\n",
            Stage::Beta | Stage::Prefix(_) | Stage::Pending => "beta\n",
            Stage::Partial => "partial\n",
        }
        .to_owned()
    } else if inline {
        // Projection loses the expected type of the inline pair. The
        // original opening must suffice to type this intermediate graph.
        assert!(claim.replay(&after).is_err());
        "under\n".to_owned()
    } else if step.contextual {
        events::run(&modules, &source, &after, None, BUDGET)?
    } else {
        "root\n".to_owned()
    };
    // Every result alternative is compared at the same reached call,
    // even when further normalization is itself the negative control.
    let mut selections = alternatives.iter().filter_map(|a| match a {
        Alternative::Selection {
            reached,
            wrong_call,
            ..
        } => Some((reached, wrong_call)),
        _ => None,
    });
    let output = if let Some((reached, wrong_call)) = selections.next() {
        assert!(selections.all(|pair| pair == (reached, wrong_call)));
        assert_eq!(observed, claim.compile_proof(&format!("use = {reached}."))?);
        let wrong = claim.compile_proof(&format!("use = {wrong_call}."))?;
        assert_eq!(claim.replay(&observed)?, 1);
        assert_eq!(claim.replay(&wrong)?, 1);
        assert_ne!(before, observed);
        assert_ne!(observed, wrong);
        format!("reached\n\n{observed}\n{wrong}")
    } else if stage.is_none() && (step.subjects > 0 || step.projected) {
        assert_eq!(before, observed);
        "demand\n".to_owned()
    } else {
        output_rows
    };
    let answer = parser.witness(&mut k, "use", ty, &format!("use = {expected}."))?;
    let normal = k.normal(original, ty, true)?.term;
    assert!(k.equal(original, answer)? && k.syntax_equal(raw, answer)?);
    assert!(k.syntax_equal(normal, answer)?);
    if matches!(stage, Some(Stage::Beta | Stage::Prefix(_) | Stage::Pending)) {
        let [_, beta] = step.stages.as_slice() else {
            return Err("missing beta step".into());
        };
        let emitted = graph(&mut k, ty, *beta)?;
        if stage != Some(Stage::Beta) {
            assert_ne!(emitted, graph(&mut k, ty, answer)?);
            assert!(k.equal(*beta, answer)?);
        } else {
            assert_eq!(emitted, graph(&mut k, ty, answer)?);
            assert_eq!(claim.replay(&emitted)?, 1);
        }
    }
    for alternative in alternatives {
        let mut wrong_stages = Vec::new();
        let other = match alternative {
            Alternative::Witness(body)
            | Alternative::Selection {
                wrong_result: body, ..
            } => {
                // Neutral handlers retain enough information for replay.
                if !inline {
                    assert_eq!(after, graph(&mut k, ty, answer)?);
                    assert_eq!(claim.replay(&after)?, 1);
                }
                let term = parser.witness(&mut k, "use", ty, &format!("use = {body}."))?;
                let candidate = graph(&mut k, ty, term)?;
                assert_eq!(claim.replay(&candidate)?, 1);
                candidate
            }
            Alternative::Handler(_, sibling) | Alternative::StopEarly(_, sibling) => {
                // Change one choice or one pending operand in another
                // checked call and follow the same evaluator path.
                let other = claim.compile_proof(&format!("use = {sibling}."))?;
                let (alt_ty, alt) = judgment(&mut k, &other)?;
                k.check_closed(alt, alt_ty, true)?;
                let wrong = trace_step(&mut k, alt, stage)?;
                assert_eq!(other, graph(&mut k, alt_ty, wrong.reached)?);
                wrong_stages = wrong.stages;
                if stage == Some(Stage::Beta) {
                    // The alternative beta is also well typed at this goal.
                    let changed = graph(&mut k, alt_ty, wrong_stages[1])?;
                    assert_eq!(claim.replay(&changed)?, 1);
                } else if stage == Some(Stage::Pending) {
                    // Consuming the caller's beta would yield a
                    // convertible but premature result.
                    assert_eq!(claim.replay(&graph(&mut k, ty, normal)?)?, 1);
                    wrong_stages[1] = normal;
                } else if let Alternative::StopEarly(n, _) = alternative {
                    // A shorter contraction of the same call is still
                    // convertible, but leaves the final field unapplied.
                    assert!(*n > 1);
                    let short = trace_step(&mut k, original, Some(Stage::Prefix(n - 1)))?;
                    assert!(k.equal(short.stages[1], answer)?);
                    wrong_stages[1] = short.stages[1];
                } else if matches!(stage, Some(Stage::Prefix(_))) {
                    assert!(k.equal(wrong_stages[1], alt)?);
                }
                graph(&mut k, alt_ty, wrong.immediate)?
            }
            Alternative::EagerChild { fields, which } => {
                let (early, chosen) = early_child(&mut k, original, &step, *fields, *which)?;
                wrong_stages = chosen;
                graph(&mut k, ty, early)?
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
                candidate
            }
            Alternative::ChildIndex(body) => {
                let checked = parser.witness(&mut k, "use", ty, &format!("use = {body}."))?;
                assert_eq!(claim.replay(&graph(&mut k, ty, checked)?)?, 1);
                let changed = change_child(&mut k, raw, checked)?;
                assert!(k.equal(raw, changed)? && k.syntax_equal(changed, checked)?);
                graph(&mut k, ty, changed)?
            }
            Alternative::Unchanged => {
                // This neutral projection returns the original root
                // even though its demanded child took a case step.
                let weak = graph(&mut k, ty, step.head)?;
                assert_eq!(weak, before);
                weak
            }
            Alternative::Partial => {
                let App(prefix, _) = k.node(raw) else {
                    return Err("expected a final field".into());
                };
                let short = graph(&mut k, ty, prefix)?;
                assert!(claim.replay(&short).is_err());
                short
            }
            // A projected inline pair can lose an annotation. Even its
            // correct normal form must fail as a one-step output.
            Alternative::Normal => {
                let reduced = graph(&mut k, ty, normal)?;
                assert_eq!(claim.replay(&reduced)?, 1);
                reduced
            }
        };
        assert_ne!(after, other);
        let mut extra = String::new();
        assert_eq!(step.stages.len(), wrong_stages.len());
        for (&next, bad) in step.stages.iter().zip(wrong_stages) {
            let expected = graph(&mut k, ty, next)?;
            let rejected = graph(&mut k, ty, bad)?;
            assert_ne!(expected, rejected);
            write!(extra, "\n{expected}\n{rejected}").unwrap();
        }
        write!(
            input,
            "{source}\n\n{before}\n{rows}\n{after}\n{other}\n{output}{extra}\n"
        )
        .unwrap();
    }
    Ok(())
}

// A neutral subject blocks its handler. A missing handler leaves even
// a reducible subject untouched. Each term itself has a checked graph.
fn blocked_subjects(input: &mut String, token: &str) -> Result<(), String> {
    let signature = format!("{token} h : token & token. g : nat & nat. opaque : token.");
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
        "{token} h : token & token.
         %data wrapped : type where pack : token -o wrapped. %end.
         wrap : token -o wrapped. consume : token -o nat."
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
    input: &mut String,
    signature: &str,
    cases: &[(&str, &str, Option<&str>)],
) -> Result<(), String> {
    let modules = Modules::default();
    let mut k = Kernel::new(BUDGET);
    Parser::new(signature)?.run(&mut k, false)?;
    for &(target, term, reduced) in cases {
        let source = format!("{signature} %synth use : {target}.");
        let mut claim = modules.statement(&source, BUDGET)?;
        let before = claim.compile_proof(&format!("use = {term}."))?;
        let rows = events::run(&modules, &source, &before, None, BUDGET)?;
        let (ty, value) = judgment(&mut k, &before)?;
        k.observed_case = None;
        let weak = k.whnf(value)?;
        assert!(k.observed_case.is_none());
        if let Some(result) = reduced {
            let expected = claim.compile_proof(&format!("use = {result}."))?;
            assert_eq!(graph(&mut k, ty, weak)?, expected);
        } else {
            assert_eq!(weak, value);
        }
        write!(input, "{source}\n\n{before}\n{rows}\nblocked\n\n").unwrap();
    }
    Ok(())
}

// Conversion may compute through an erased subject or a nested induction
// in an index. The projected event language permits neither operation.
fn check_induction_boundary(token: &str) -> Result<(), String> {
    let modules = Modules::default();
    let signature = format!(
        "{token} %data path : nat -> type where start : path 0. %end.
         p : nat -> type. z : p 0. o : p 1."
    );
    let source = format!("{signature} %synth use : p 0.");
    let mut claim = modules.statement(&source, BUDGET)?;
    let mut k = Kernel::new(BUDGET);
    Parser::new(&signature)?.run(&mut k, false)?;
    let z = k.lookup("z")?;
    for term in [
        "token_ind (b => p (token_case {nat} b <0,1>)) here <z,o>",
        "path_ind (i b => p i) {token_ind (b => nat) here <0,1>} start z",
    ] {
        let before = claim.compile_proof(&format!("use = {term}."))?;
        assert_eq!(claim.replay(&before)?, 1);
        let (_, value) = judgment(&mut k, &before)?;
        assert_eq!(trace_step(&mut k, value, None)?.head, z);
        assert!(events::run(&modules, &source, &before, None, BUDGET).is_err());
    }
    Ok(())
}

fn constructor_paths(input: &mut String) -> Result<(), String> {
    use Alternative::{Normal, Selection};
    // The same Core projection occurs twice. Only the constructor
    // selected inside the scrutinee should lose its pair.
    let pick = "(fst <left, right>)";
    let h = format!("(build {pick})");
    probe(
        input,
        "a : type. %data box : type where left : a -o box. right : a -o box. %end.
         build : (a -o box) -> ((a -o box) & (a -o box)).",
        "a -o box",
        &format!("x => box_case {{box}} ({pick} x) {h}"),
        &format!("x => fst {h} x"),
        &[Selection {
            reached: &format!("x => box_case {{box}} (left x) {h}"),
            wrong_call: &format!("x => box_case {{box}} ({pick} x) (build left)"),
            wrong_result: "x => fst (build left) x",
        }],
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
        "%data tree : nat -> type where leaf : tree 0.
         branch : pi (0 i : nat) (0 a : type). a -o tree i -o tree (add i 1). %end.",
        "pi (0 n : nat). tree n -o tree (add n 1)",
        &call(&format!("fst <{linear}, {reusable}>")),
        &result(linear),
        &[
            Normal,
            Selection {
                reached: &call(linear),
                wrong_call: &call(reusable),
                wrong_result: &result(reusable),
            },
        ],
    )
}

fn projection_paths(input: &mut String, token: &str, open: &str) -> Result<(), String> {
    use Alternative::Selection;
    // The subject selection exposes a case and leaves a pending outer
    // method. Choosing the other element still yields a typed call.
    let token_globals = format!("{token} h : token & token. g : nat & nat.");
    probe(
        input,
        &token_globals,
        "nat",
        "token_case {nat} (fst <token_case {token} here h, there>) g",
        "token_case {nat} (fst h) g",
        &[Selection {
            reached: "token_case {nat} (token_case {token} here h) g",
            wrong_call: "token_case {nat} there g",
            wrong_result: "token_case {nat} (snd h) g",
        }],
    )?;
    // These projections have selected a partial operator. The final
    // handler comes from the application outside both pairs.
    probe(
        input,
        &token_globals,
        "nat",
        "fst (snd <here, <token_case {nat} here, token_case {nat} there>>) g",
        "fst g",
        &[Selection {
            reached: "token_case {nat} here g",
            wrong_call: "token_case {nat} there g",
            wrong_result: "snd g",
        }],
    )?;
    // A completed partial call may itself have to demand its subject.
    // Rebuild its selected prefix, leaving the later handler intact.
    probe(
        input,
        &token_globals,
        "nat",
        "fst <token_case {nat} (token_case {token} here h), token_case {nat} there> g",
        "token_case {nat} (fst h) g",
        &[Selection {
            reached: "token_case {nat} (token_case {token} here h) g",
            wrong_call: "token_case {nat} (token_case {token} there h) g",
            wrong_result: "token_case {nat} (snd h) g",
        }],
    )?;
    // Selection consumes h exactly once on either side. The trailing
    // linear argument is still pending when the chosen method fires.
    probe(
        input,
        token,
        "((nat -o nat) & (nat -o nat)) -o nat -o nat",
        "h x => snd <token_case {nat -o nat} here h, token_case {nat -o nat} there h> x",
        "h x => snd h x",
        &[Selection {
            reached: "h x => token_case {nat -o nat} there h x",
            wrong_call: "h x => token_case {nat -o nat} here h x",
            wrong_result: "h x => fst h x",
        }],
    )?;
    // Only the first of two occurrences of one shared projection is
    // forced. The sibling in the handler remains literally untouched.
    let pick = "(fst <stamp_case {stamp} press ink, press>)";
    probe(
        input,
        "%data stamp : type where press : stamp. %end. ink : stamp.",
        "stamp",
        &format!("stamp_case {{stamp}} {pick} {pick}"),
        &format!("stamp_case {{stamp}} ink {pick}"),
        &[Selection {
            reached: &format!("stamp_case {{stamp}} (stamp_case {{stamp}} press ink) {pick}"),
            wrong_call: &format!("stamp_case {{stamp}} {pick} (stamp_case {{stamp}} press ink)"),
            wrong_result: &format!("stamp_case {{stamp}} {pick} ink"),
        }],
    )?;
    // The inner step is demanded through a selected operator. Both
    // prefixes have the same residual type, but only one was selected.
    probe(
        input,
        &token_globals,
        "nat",
        "fst <token_case {nat}, token_caseDep (b => nat)> (token_case {token} here h) g",
        "token_case {nat} (fst h) g",
        &[Selection {
            reached: "token_case {nat} (token_case {token} here h) g",
            wrong_call: "token_caseDep (b => nat) (token_case {token} here h) g",
            wrong_result: "token_caseDep (b => nat) (fst h) g",
        }],
    )?;
    // A projected induction operator is completed by a reusable algebra.
    // Both alternatives consume the same linear pair at the same index.
    let arm = "pi (0 i : nat). nat -o nat -o nat";
    let op = "parcel_ind (i b => nat) {add n (add 1 1)}";
    probe(
        input,
        &format!("{open} h : ({arm}) & ({arm})."),
        "pi (0 n : nat). nat -o nat -o nat",
        &format!("n x y => snd <{op} (send n x y), {op} (save n y x)> h"),
        "n x y => snd h n y x",
        &[Selection {
            reached: &format!("n x y => {op} (save n y x) h"),
            wrong_call: &format!("n x y => {op} (save n x y) h"),
            wrong_result: "n x y => snd h n x y",
        }],
    )?;
    Ok(())
}

// A natural field can be erased or linear. The written index has an
// extra arithmetic redex, while the field itself remains a variable.
// Changing the field also exchanges the captured operand, so each
// alternative is still well typed even at the linear grade.
fn natural_handlers(input: &mut String) -> Result<(), String> {
    use Alternative::Handler;
    use Stage::Beta;
    for q in [0, 1] {
        let signature = format!(
            "a : type. l : pi ({q} i j : nat). a -o a. r : pi ({q} i j : nat). a -o a.
             %data box : nat -> type where
               left : pi ({q} i : nat). box (add i 2).
               right : pi ({q} i : nat). box (add i 2).
             %end."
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
            &format!("pi ({q} n m : nat). a -o a"),
            &call("left", "n", "m"),
            "n m x => l n m x",
            &[
                Handler(Beta, &call("right", "n", "m")),
                Handler(Beta, &call("left", "m", "n")),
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
                "pi (1 n m : nat). a -o a",
                &waiting("left"),
                "n m x => l n m x",
                &[Handler(Stage::Pending, &waiting("right"))],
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
                format!("pi (0 t : nat). p (add {i} t)")
            } else {
                format!("p {i}")
            }
        };
        let result = family("(add i 2)");
        let signature = format!(
            "a : type. p : nat -> type.
             l : pi (0 s : type) (0 i : nat). a -o {result}.
             r : pi (0 s : type) (0 i : nat). a -o {result}.
             %data box : nat -> type where
               left : pi (0 i : nat). box (add i 2).
               right : pi (0 i : nat). box (add i 2).
             %end."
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
            &[Handler(Beta, &other)],
        )?;
    }
    // An opaque natural-valued field can be passed to a constant
    // codomain. It is an ordinary application, with no index readback.
    let opaque = |ctor: &str| {
        format!("n x => box_case {{a}} {{0}} ({ctor} (op n)) <i => l i x, i => r i x>")
    };
    probe(
        input,
        "a : type. op : nat -o nat.
         l : pi (1 i : nat). a -o a. r : pi (1 i : nat). a -o a.
         %data box : nat -> type where
           left : pi (1 i : nat). box 0. right : pi (1 i : nat). box 0.
         %end.",
        "nat -o a -o a",
        &opaque("left"),
        "n x => l (op n) x",
        &[Handler(Stage::Opaque, &opaque("right"))],
    )?;
    Ok(())
}

fn prefix_handlers(input: &mut String) -> Result<(), String> {
    use Alternative::{Handler, StopEarly};
    use Stage::Prefix;

    // A direct natural arrow supplies a live index even though the
    // constructor's result is independent of its value.
    let simple = |ctor: &str| {
        format!("n x => box_case {{a}} {{0}} ({ctor} n x) <i u => l i u, i u => r i u>")
    };
    probe(
        input,
        "a : type. l : nat -o a -o a. r : nat -o a -o a.
         %data box : nat -> type where
           left : nat -o a -o box 0. right : nat -o a -o box 0.
         %end.",
        "nat -o a -o a",
        &simple("left"),
        "n x => l n x",
        &[Handler(Stage::Beta, &simple("right"))],
    )?;

    // Both natural fields specialize. The erased type, two linear
    // fields and extra caller application keep their positions.
    let mixed = |fields: &str| {
        format!(
            "n m x y w => packet_case {{a -o a}} {{add n (add 1 1)}} {{m}}
              (send n m (a -o a) {fields})
              <i j t u v z => join i j t u v z, blank> w"
        )
    };
    probe(
        input,
        "a : type. blank : a -o a.
         join : pi (1 i : nat) (0 j : nat) (0 t : type). a -o a -o a -o a.
         %data packet : nat -> nat -> type where
           send : pi (1 i : nat) (0 j : nat) (0 t : type). a -o a -o packet (add i 2) j.
           empty : packet 0 0.
         %end.",
        "pi (1 n : nat) (0 m : nat). a -o a -o a -o a",
        &mixed("x y"),
        "n m x y w => join n m (a -o a) x y w",
        &[Handler(Prefix(2), &mixed("y x"))],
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
        "a : type. p : nat -> type. blank : a -o a.
         join : pi (0 i : nat) (1 j : nat) (w k : nat) (1 x : p (add i 2)) (0 l : nat). a -o a.
         %data pack : nat -> type where
           put : pi (0 i : nat) (1 j : nat) (w k : nat) (1 x : p (add i 2)) (0 l : nat). pack (add i j).
           empty : pack 0.
         %end.",
        "pi (1 n : nat) (w m : nat). p 4 -o a -o a",
        &triple("x 9"),
        "n m x w => join (add 1 1) n m x 9 w",
        &[StopEarly(5, &triple("x 8"))],
    )?;

    // Both fields are arithmetic, but the selected arm exposes just
    // one lambda. The untouched second argument still contains its sum.
    let short =
        |ctor: &str| format!("n => box_case {{a}} {{n}} ({ctor} n (add 1 1)) <i => l i, i => r i>");
    probe(
        input,
        "a : type. l : pi (0 i j : nat). a. r : pi (0 i j : nat). a.
         %data box : nat -> type where
           left : pi (0 i j : nat). box i. right : pi (0 i j : nat). box i.
         %end.",
        "pi (0 n : nat). a",
        &short("left"),
        "n => l n 2",
        &[Handler(Prefix(1), &short("right"))],
    )?;

    // A type argument specializing an arrow to nat comes first. The
    // later natural field cannot be substituted across that binder.
    let typed = |ctor: &str| {
        format!("n => box_case {{nat}} {{0}} ({ctor} nat n) <t x => l t x, t x => r t x>")
    };
    probe(
        input,
        "l : pi (0 t : type). t -o nat. r : pi (0 t : type). t -o nat.
         %data box : nat -> type where
           left : pi (0 t : type). t -o box 0. right : pi (0 t : type). t -o box 0.
         %end.",
        "nat -o nat",
        &typed("left"),
        "n => l nat n",
        &[Handler(Stage::Opaque, &typed("right"))],
    )?;

    Ok(())
}

fn object_handlers(input: &mut String) -> Result<(), String> {
    use Alternative::Handler;
    // Substituting x past a captured v and one binder of each role
    // exchanges two adjacent raw variables. Only a reusable field can
    // be supplied twice to the same linear function.
    let result = "pi (0 i : nat) (0 t : type) (0 p : nat -> type). a -o a";
    for (q, field, expected) in [("1", "z", "x"), ("w", "(l z z)", "(l x x)")] {
        let call = |args: &str| {
            format!(
                "x v => box_case {{{result}}} {{0}} (put x)
                   <z i t p y => l (l {args}) y, i t p y => l v y>"
            )
        };
        probe(
            input,
            &format!(
                "a : type. l : a -o a -o a.
                 %data box : nat -> type where
                   put : pi ({q} z : a). box 0. skip : box 0.
                 %end."
            ),
            &format!("pi ({q} x : a). a -o {result}"),
            &call(&format!("{field} v")),
            &format!("x v i t p y => l (l {expected} v) y"),
            &[Handler(Stage::Beta, &call(&format!("v {field}")))],
        )?;
    }

    // The pair and lambda both capture linear arguments. Substituting
    // them must preserve the lambda's own binder and the pending type.
    let pack = |args: &str| {
        format!(
            "x y => box_case {{a}} {{0}} (put <x,x> (z => merge {args}) nat)
                 <p f t => finish t p f, empty>"
        )
    };
    probe(
        input,
        "a : type. merge : a -o a -o a. empty : a.
         finish : pi (0 t : type). (a & a) -o (a -o a) -o a.
         %data box : nat -> type where
           put : (a & a) -o (a -o a) -o pi (0 t : type). box 0.
           skip : box 0.
         %end.",
        "a -o a -o a",
        &pack("y z"),
        "x y => finish nat <x,x> (z => merge y z)",
        &[Handler(Stage::Prefix(2), &pack("z y"))],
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
                "a : type. base : a. l : {ty} -o a -o a. r : {ty} -o a -o a.
                 %data box : nat -> type where
                   left : {ty} -o box 0. right : {ty} -o box 0.
                 %end."
            ),
            "(pi (1 i : nat). nat & (a -o a)) -o nat -o a -o a",
            &call("left"),
            &format!("f n x => l ({field}) x"),
            &[Handler(stage, &call("right"))],
        )?;
    }

    // Every actual result is a. Accept substitution only when the
    // declaration already fixes that shape independently of its formals.
    let mut specialize = |decl: &str, field: &str, stage| {
        let call = |ctor: &str| {
            format!("x => box_case {{a}} {{0}} ({ctor} ({field})) <u => l u, u => r u>")
        };
        probe(
            input,
            &format!(
                "a : type. {decl}. l : a -o a. r : a -o a.
                 %data box : nat -> type where
                   left : a -o box 0. right : a -o box 0.
                 %end."
            ),
            "a -o a",
            &call("left"),
            &format!("x => l ({field})"),
            &[Handler(stage, &call("right"))],
        )
    };
    specialize("id : pi (0 t : type). t -o t", "id a x", Stage::Opaque)?;
    specialize("pack : pi (0 t : type). t -o a", "pack a x", Stage::Beta)?;

    // Only the first projection depends on the erased type or motive.
    // The dependence on t survives crossing the second type binder.
    for (decl, value) in [
        ("pick : pi (0 t : type) (1 x : a). t & a", "pick a x"),
        (
            "pick : pi (0 p : nat -> type) (1 x : a). p 0 & a",
            "pick (i => a) x",
        ),
        ("pick : pi (0 t u : type). u -o (t & a)", "pick a a x"),
    ] {
        specialize(decl, &format!("fst ({value})"), Stage::Opaque)?;
        specialize(decl, &format!("snd ({value})"), Stage::Beta)?;
    }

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
        "a : type. go : a -o a.
         l : a -o (a -o a) -o a. r : a -o (a -o a) -o a.
         %data box : nat -> type where
           left : a -o (a -o a) -o box 0. right : a -o (a -o a) -o box 0.
         %end.",
        "(a + a) -o a",
        &branch("left"),
        "x => l (cases x (z => z) go) (z => z)",
        &[Handler(Stage::Beta, &branch("right"))],
    )?;
    Ok(())
}

fn handlers(input: &mut String) -> Result<(), String> {
    use Alternative::{Handler, StopEarly};
    use Stage::{Beta, Neutral, Prefix};
    let simple = "a : type. l : a -o a. r : a -o a.
        %data box : type where left : a -o box. right : a -o box. %end.";
    let choose = |ctor: &str| format!("x => box_case {{a}} ({ctor} x) <y => l y, z => r z>");
    probe(
        input,
        simple,
        "a -o a",
        &choose("right"),
        "x => r x",
        &[Handler(Beta, &choose("left"))],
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
        &format!("{simple} pair : a -o a -o a."),
        "a -o a -o a",
        &capture("left"),
        "x v => pair x v",
        &[Handler(Beta, &capture("right"))],
    )?;

    // Erased type arguments also perform an actual LF beta step.
    let typed = "a : type. l : pi (0 t : type). a. r : pi (0 t : type). a.
        %data box : type where left : pi (0 t : type). box. right : pi (0 t : type). box. %end.";
    let erased = |ctor: &str| format!("t => box_case {{a}} ({ctor} t) <u => l u, v => r v>");
    probe(
        input,
        typed,
        "pi (0 t : type). a",
        &erased("left"),
        "t => l t",
        &[Handler(Beta, &erased("right"))],
    )?;

    // Two erased type fields alternate with two linear terms. Giving
    // either pair in the opposite order still produces checked evidence.
    let bundle = "a : type.
        pack : pi (0 t : type) (1 x : a) (0 u : type). a -o a.
        %data bundle : type where
           send : pi (0 t : type) (1 x : a) (0 u : type). a -o bundle.
           stop : bundle. %end.
        empty : a.";
    let send = |args: &str| {
        format!("t x u y => bundle_case {{a}} (send {args}) <i p j q => pack i p j q, empty>")
    };
    probe(
        input,
        bundle,
        "pi (0 t : type) (1 x : a) (0 u : type). a -o a",
        &send("t x u y"),
        "t x u y => pack t x u y",
        &[
            Handler(Beta, &send("u x t y")),
            Handler(Beta, &send("t y u x")),
        ],
    )?;

    // The last application belongs to the caller. Returning its final
    // answer would conceal an extra beta beyond the two method fields.
    let packet = "a : type.
        %data packet : type where
          front : a -o a -o packet. back : a -o a -o packet.
        %end.";
    let pending = |ctor: &str| {
        format!(
            "x y w => packet_case {{a -o a}} ({ctor} x y)
            <u v z => join u v z, u v z => join v u z> w"
        )
    };
    probe(
        input,
        &format!("{packet} join : a -o a -o a -o a."),
        "a -o a -o a -o a",
        &pending("front"),
        "x y w => join x y w",
        &[Handler(Stage::Pending, &pending("back"))],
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
            "{packet} %data token : type where here : token. there : token. %end.
            wrap : a -o a -o token. h : a & a."
        ),
        "a -o a -o a",
        &nested("front"),
        "x y => token_case {a} (wrap x y) h",
        &[Handler(Beta, &nested("back"))],
    )?;

    // The identity arm consumes just one field. A second lambda
    // appears only after substituting the function argument.
    let partial =
        |op: &str| format!("x => call_case {{a}} (invoke (u => {op} u) x) <f => f, stop>");
    probe(
        input,
        "a : type. l : a -o a. r : a -o a. stop : a.
         %data call : type where invoke : (a -o a) -o a -o call. empty : call. %end.",
        "a -o a",
        &partial("l"),
        "x => l x",
        &[Handler(Stage::Partial, &partial("r"))],
    )?;

    // Selecting the middle branch needs both projections. Keep all
    // arguments including the erased index and the pending sibling.
    let parcel = "a : type. l : a -o a -o a -o a. r : a -o a -o a -o a.
        outer : a -o a. other : a -o a.
        %data parcel : nat -> type where
          one : pi (0 i : nat). a -o a -o parcel (add i 2).
          two : pi (0 i : nat). a -o a -o parcel (add i 2).
          three : pi (0 i : nat). a -o a -o parcel (add i 2).
        %end.";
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
        "pi (0 n : nat). a -o a -o a -o a",
        &mixed("two", "outer"),
        "n x y w => r y x (outer w)",
        &[
            Handler(Prefix(3), &mixed("three", "outer")),
            StopEarly(3, &mixed("two", "other")),
        ],
    )?;

    // The index and both constructors substitute. Their recursive
    // calls stay pending, even when either can reduce to a leaf.
    probe(
        input,
        "%data tree : nat -> type where
          leaf : tree 0. bud : tree 0.
          fork : pi (0 i : nat) (1 l : tree i) (w r : tree i). tree (add i 1).
        %end.",
        "tree (add 0 1)",
        "tree_ind (i b => tree i) {add 0 1} (fork 0 leaf bud)
          <bud, <leaf, i l r u v => fork i u v>>",
        "fork 0 bud leaf",
        &[0, 1].map(|which| Alternative::EagerChild { fields: 3, which }),
    )?;

    // An opaque handler is a valid dispatch without an inline selection.
    let stuck = |ctor: &str| format!("x h => box_case {{a}} ({ctor} x) h");
    probe(
        input,
        simple,
        "a -o ((a -o a) & (a -o a)) -o a",
        &stuck("left"),
        "x h => fst h x",
        &[Handler(Neutral, &stuck("right"))],
    )?;
    Ok(())
}

#[test]
#[ignore = "compare case and induction steps with independent Lean graph judgments"]
fn case_steps() -> Result<(), String> {
    use Alternative::*;

    let mut input = String::new();
    // Swapping these two fields preserves typing but changes the result.
    let one = "%data only : type where two : nat -o nat -o only. %end. h : nat -o nat -o nat.";
    probe(
        &mut input,
        one,
        "nat",
        "only_case {nat} (two 4 3) h",
        "h 4 3",
        &[Witness("h 3 4")],
    )?;
    let choices = "%data marker : type where mark : marker. %end.
        %data choice : type where red : choice. green : choice. blue : choice. %end.
        h : nat & (nat & nat).";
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
            &[Witness(other)],
        )?;
    }
    let pack = "%data pack : type where box : pi (0 a : type). a -o pack. %end.
        openBox : pi (0 a : type). a -o nat.";
    probe(
        &mut input,
        pack,
        "nat",
        "pack_case {nat} (box nat 7) openBox",
        "openBox nat 7",
        &[Witness("openBox nat 8")],
    )?;
    // Named values keep this graph in Core. The identity checks at both
    // grades, so even swapping the erased types or changing just one
    // arrow grade gives a well-typed but incorrect immediate reduct.
    let parcel = "x : nat. y : nat. %data parcel : type where
        seal : pi (0 r s : type). r -o nat -> nat -o parcel. empty : parcel. %end.
        h : (pi (0 r s : type). r -o nat -> nat -o nat) & nat.";
    probe(
        &mut input,
        parcel,
        "nat",
        "parcel_case {nat} (seal (nat -o nat) (nat -> nat) (n => n) x y) h",
        "fst h (nat -o nat) (nat -> nat) (n => n) x y",
        &[
            Witness("fst h (nat -> nat) (nat -o nat) (n => n) x y"),
            Witness("fst h (nat -> nat) (nat -> nat) (n => n) x y"),
            Witness("fst h (nat -o nat) (nat -> nat) (n => n) y x"),
            Partial,
        ],
    )?;
    let packet = "%data packet : nat -> type where
      send : pi (0 i : nat). (nat -o nat) -> (nat -o nat) -o packet (add i 1).
      none : packet 0. %end.";
    let subject = "(send 1 (n => n) (m => m))";
    let handler = "<i f g => f (g 4), 0>";
    for index in ["add 1 1", "2", "mul 1 2"] {
        probe(
            &mut input,
            packet,
            "nat",
            &format!("packet_case {{nat}} {{{index}}} {subject} {handler}"),
            "4",
            &[Normal],
        )?;
    }
    // Only the closed subexpression in the index computes. The two
    // erased binders, linear fields and arms are pairwise interchangeable
    // by type, so replay alone cannot detect these wrong steps.
    let open = "%data parcel : nat -> type where
        send : pi (0 i : nat). nat -o nat -o parcel (add i 2).
        save : pi (0 i : nat). nat -o nat -o parcel (add i 2). %end.";
    let handler = "pi (0 i : nat). nat -o nat -o nat";
    probe(
        &mut input,
        open,
        &format!("pi (0 n m : nat). nat -o nat -o (({handler}) & ({handler})) -o nat"),
        "n m x y h => parcel_case {nat} {add n (add 1 1)} (send n x y) h",
        "n m x y h => fst h n x y",
        &[
            Witness("n m x y h => fst h m x y"),
            Witness("n m x y h => fst h n y x"),
            Witness("n m x y h => snd h n x y"),
        ],
    )?;
    probe(
        &mut input,
        &format!("combine : nat -o nat -o nat. {open}"),
        "pi (0 n : nat). nat -o nat -o nat",
        "n x y => parcel_case {nat} {add n 2} (send n x y)
            <i a b => combine a b, i a b => combine b a>",
        "n x y => combine x y",
        &[Normal],
    )?;
    // Core counts both type and term binders in the graph, but only
    // terms in evidence. The second type binder shifts the type of x.
    probe(
        &mut input,
        "%data parcel : type where
            seal : pi (0 t : type). t -o t -o parcel. empty : parcel. %end.",
        "pi (0 a : type) (1 x : a) (0 b : type) (1 y : a).
            ((pi (0 t : type). t -o t -o b) & b) -o b",
        "a x b y h => parcel_case {b} (seal a x y) h",
        "a x b y h => fst h a x y",
        &[Witness("a x b y h => fst h a y x")],
    )?;
    // The open result depends on both the outer motive and index.
    // A constant motive agrees at n yet changes the actual operand.
    probe(
        &mut input,
        "%data parcel : nat -> type where
            send : pi (0 q : nat -> type) (0 i : nat). q i -o q i -o parcel (add i 2).
            stop : parcel 0. %end.",
        "pi (0 p : nat -> type) (0 n : nat). p n -o p n -o
            ((pi (0 q : nat -> type) (0 i : nat). q i -o q i -o p n) & p n) -o p n",
        "p n x y h => parcel_case {p n} {add n (add 1 1)} (send (j => p j) n x y) h",
        "p n x y h => fst h (j => p j) n x y",
        &[Witness("p n x y h => fst h (j => p n) n x y")],
    )?;
    // Both indices agree at the constructor and at the neutral subject.
    // Switching the captured motive to the other coordinate still checks,
    // but the outer case must retain its exact dependent operand.
    let field = "(point_caseDep (i j ignore => p j) {n} {n} x y)";
    probe(
        &mut input,
        "%data point : nat -> nat -> type where origin : point 0 0. %end.
         %data parcel : type where
            send : pi (0 q : nat -> type) (0 i : nat). q i -o parcel.
            stop : parcel. %end.",
        "pi (0 p : nat -> type) (0 n : nat). point n n -o p 0 -o
            ((pi (0 q : nat -> type) (0 i : nat). q i -o p n) & p n) -o p n",
        &format!("p n x y h => parcel_case {{p n}} (send (j => p j) n {field}) h"),
        &format!("p n x y h => fst h (j => p j) n {field}"),
        &[Witness(
            "p n x y h => fst h (j => p j) n (point_caseDep (i j ignore => p i) {n} {n} x y)",
        )],
    )?;
    // The outer projection remains neutral. The head evaluator returns
    // its input, although it selected a method underneath the application.
    let token = "%data token : type where here : token. there : token. %end.";
    probe(
        &mut input,
        &format!("{token} h : (nat -o (nat & nat)) & (nat -o (nat & nat))."),
        "nat -o nat",
        "x => fst (token_case {nat -o (nat & nat)} here h x)",
        "x => fst (fst h x)",
        &[Witness("x => fst (snd h x)"), Unchanged],
    )?;
    // A sum elimination demands its scrutinee. Both handlers have the
    // same type, so a swap passes typing but changes the retained frame.
    probe(
        &mut input,
        &format!("{token} a : type. h : (a -o (a + a)) & (a -o (a + a)). f : a -o a. g : a -o a."),
        "a -o a",
        "x => cases (token_case {a -o (a + a)} there h x) f g",
        "x => cases (snd h x) f g",
        &[Witness("x => cases (snd h x) g f")],
    )?;
    // Both projections read the very same graph node. Only the function
    // occurrence takes a step. Reducing its argument as well would be
    // convertible but would no longer describe this one contraction.
    let pair = "((a -o a) -o a -o a) & (a -o a)";
    let shared = format!("(token_case {{{pair}}} here h)");
    probe(
        &mut input,
        &format!("{token} a : type. h : ({pair}) & ({pair})."),
        "a -o a",
        &format!("x => fst {shared} (snd {shared}) x"),
        &format!("x => fst (fst h) (snd {shared}) x"),
        &[
            Witness(&format!("x => fst {shared} (snd (fst h)) x")),
            Witness("x => fst (fst h) (snd (fst h)) x"),
        ],
    )?;
    // The method gets the constructor index before the surrounding
    // application supplies its live field. The projection must survive.
    let arm = "pi (0 i : nat). p n -o (p n & p n)";
    probe(
        &mut input,
        "%data packet : nat -> type where
            send : pi (0 i : nat). packet (add i 1).
            alt : pi (0 i : nat). packet (add i 1). %end. p : nat -> type.",
        &format!("pi (0 n : nat). p n -o (({arm}) & ({arm})) -o p n"),
        "n x h => snd (packet_case {p n -o (p n & p n)} {add n 1} (send n) h x)",
        "n x h => snd (fst h n x)",
        &[Witness("n x h => fst (fst h n x)")],
    )?;
    // Both open indices convert by folding their closed subexpressions.
    // The selected arm must receive the original indices, the erased
    // type and both linear fields in order. All alternatives replay.
    let indexed = "p : nat -> nat -> type.
        %data marker : type where mark : marker. %end.
        %data parcel : nat -> nat -> type where
            send : pi (0 i j : nat) (0 t : type). t -o t -o parcel (add i 2) (mul j 3).
            save : pi (0 i j : nat) (0 t : type). t -o t -o parcel (add i 2) (mul j 3).
        %end.";
    let arm = "pi (0 i j : nat) (0 t : type). t -o t -o p (add i 2) (mul j 3)";
    probe(
        &mut input,
        indexed,
        &format!(
            "pi (0 a : type) (0 n m : nat). a -o a -o (({arm}) & ({arm})) -o p (add n 2) (mul m 3)"
        ),
        "a n m x y h => parcel_caseDep (i j ignored => p i j)
            {add n (add 1 1)} {mul m (add 1 2)} (save n m a x y) h",
        "a n m x y h => snd h n m a x y",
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
            tag : pi (0 i : nat) (0 p : nat -> nat -> type). p i i -o tagged i. %end.",
        "pi (0 q : nat -> nat -> type) (0 n : nat). q n n -o
            (pi (0 i : nat) (0 p : nat -> nat -> type). p i i -o (q i n & q i n)) -o q n n",
        "q n x h => fst (tagged_caseDep (i b => q i n & q i n) {n} (tag n (u v => q u v) x) h)",
        "q n x h => fst (h n (u v => q u v) x)",
        &[Witness("q n x h => fst (h n (u v => q v u) x)")],
    )?;
    // A nullary motive still binds the erased subject. The projected
    // inline handler has lost its annotation at the observed step.
    probe(
        &mut input,
        "%data token : type where put : nat -o token. stop : token. %end.",
        "nat -o nat",
        "x => token_caseDep (ignored => nat) (put x) <u => u, 0>",
        "x => x",
        &[Normal],
    )?;
    check_induction_boundary(token)?;
    // Nonrecursive induction still requires a reusable algebra. Both
    // projections check, but only the selected branch is the contraction.
    let choose = "h => token_ind (b => nat) here h";
    let linear = format!("{token} %synth use : (nat & nat) -o nat.");
    assert!(Modules::default()
        .statement(&linear, BUDGET)?
        .compile_proof(&format!("use = {choose}."))
        .is_err());
    probe(
        &mut input,
        token,
        "(nat & nat) -> nat",
        choose,
        "h => fst h",
        &[Witness("h => snd h")],
    )?;

    // The first child is linear and precedes the last natural field.
    // The second is reusable. Their hypotheses follow *all* fields,
    // each at its own instantiated pair of indices.
    let tree = "%data tree : nat -> nat -> type where
        leaf : tree 0 1.
        fork : pi (0 i j : nat) (1 l : tree (add i 2) j)
                   (0 k : nat) (w r : tree i (mul k j)). tree k (add i j).
        %end.";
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
        "pi (0 m n a : nat). tree (add n 2) m -o tree n (mul (add a 2) m) ->
            tree (add a 2) (add n m)",
        &format!("m n a x y => {fold} {{add a 2}} {{add n m}} (fork n m x (add a 2) y) {algebra}"),
        &rhs("mul (add a 2) m"),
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
            &format!("{token} g : nat & nat."),
            "(token & token) -o nat",
            &format!("h => {outer} ({inner} here h) g"),
            &format!("h => {outer} (fst h) g"),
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
            "{token}
            %data parcel : nat -> type where send : pi (0 i : nat). parcel i. %end.
            ack : pi (0 i : nat). token. g : nat & nat."
        ),
        "pi (0 n : nat). (parcel (add n 2) & parcel (add n 2)) -o nat",
        &outer(index, "token_case {parcel (add n 2)} here h"),
        &outer(index, "fst h"),
        &[Witness(&outer("add n 2", "fst h"))],
    )?;
    // Sharing does not transfer demand from subject to handler. A wrong
    // occurrence and a double update both retain the original type.
    let shared = "(stamp_ind (b => stamp) press ink)";
    probe(
        &mut input,
        "%data stamp : type where press : stamp. %end. ink : stamp.",
        "stamp",
        &format!("stamp_case {{stamp}} {shared} {shared}"),
        &format!("stamp_case {{stamp}} ink {shared}"),
        &[Sibling, Witness("stamp_case {stamp} ink ink")],
    )?;
    // The selected element is under two pair projections. Both
    // constructors and both handler projections have the same type.
    probe(
        &mut input,
        &format!("{token} a : type. h : a & a."),
        "a",
        "token_case {a} (fst (snd <here, <there, here>>)) h",
        "snd h",
        &[Selection {
            reached: "token_case {a} there h",
            wrong_call: "token_case {a} here h",
            wrong_result: "fst h",
        }],
    )?;
    // The selected method stays under the caller's subject frame.
    probe(
        &mut input,
        &format!("{token} g : nat & nat."),
        "(token & token) -o nat",
        "h => token_caseDep (b => nat) (token_case {token} (snd <there, here>) h) g",
        "h => token_caseDep (b => nat) (fst h) g",
        &[Selection {
            reached: "h => token_caseDep (b => nat) (token_case {token} here h) g",
            wrong_call: "h => token_caseDep (b => nat) (token_case {token} there h) g",
            wrong_result: "h => token_caseDep (b => nat) (snd h) g",
        }],
    )?;
    // The open index converts without changing its spelling. Both
    // constructor alternatives consume the same two linear fields.
    let arm = "pi (0 i : nat). nat -o nat -o nat";
    let select =
        |value: &str| format!("n x y => parcel_ind (i b => nat) {{add n (add 1 1)}} ({value}) h");
    probe(
        &mut input,
        &format!("{open} h : ({arm}) & ({arm})."),
        "pi (0 n : nat). nat -o nat -o nat",
        &select("snd <send n x y, save n y x>"),
        "n x y => snd h n y x",
        &[Selection {
            reached: &select("save n y x"),
            wrong_call: &select("send n x y"),
            wrong_result: "n x y => fst h n x y",
        }],
    )?;
    // Identical projections share a graph address. Selection must
    // leave the second occurrence, in the handler, unreduced.
    let both = "(fst <press, ink>)";
    probe(
        &mut input,
        "%data stamp : type where press : stamp. %end. ink : stamp.",
        "stamp",
        &format!("stamp_case {{stamp}} {both} {both}"),
        both,
        &[Selection {
            reached: &format!("stamp_case {{stamp}} press {both}"),
            wrong_call: &format!("stamp_case {{stamp}} {both} press"),
            wrong_result: "press",
        }],
    )?;
    projection_paths(&mut input, token, open)?;
    constructor_paths(&mut input)?;
    handlers(&mut input)?;
    natural_handlers(&mut input)?;
    prefix_handlers(&mut input)?;
    object_handlers(&mut input)?;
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
