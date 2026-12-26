//! Search and editor commands of the full frontend. This module is
//! absent from the standalone LF verifier.
use crate::lf::{Kernel, Node};
use crate::lf_parse::{Candidates, Discovery, Modules, Parser, Request, Signature};
use crate::number::Word;
use crate::synth::Depth;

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

fn produce(
    k: &mut Kernel,
    source: Candidates<'_>,
    request: Request,
    depth: Depth,
) -> Result<String, String> {
    match request {
        Request::Synthesize(ty) => {
            let result = crate::synth::search(k, source, ty, depth)?;
            Ok(result.text)
        }
        Request::Contrapose(f) => {
            let term = refutation::derive(k, f)?;
            crate::synth::display(k, term)
        }
        Request::Find { body, bound } => {
            for i in 0..=bound {
                k.tick()?;
                let n = k.push(Node::Num(Word::small(i)));
                let instance = k.subst(body, n)?;
                let target = k.push(Node::Not(instance));
                let normal = k.whnf(target)?;
                if k.decide(normal)? {
                    let d = k.push(Node::Decide);
                    let term = k.push(Node::Counter(n, d));
                    return Ok(k.render(term, 8));
                }
            }
            Err(format!("unresolved: no counterexample through {}", bound))
        }
    }
}

pub fn parser(src: &str) -> Result<Parser, String> {
    Ok(Parser::new(src)?.with_discovery(Discovery {
        produce: |k, source, request| produce(k, source, request, Depth::default()),
        lower: crate::jit::lower,
    }))
}

// Track actual requests. A comment, a literate paragraph or an unrelated
// proof obligation cannot make a synthesis-only option applicable.
pub fn run(
    input: &mut Parser,
    k: &mut Kernel,
    verbose: bool,
    depth: Option<Depth>,
) -> Result<(), String> {
    let Some(depth) = depth else {
        return input.run(k, verbose);
    };
    let mut requested = false;
    input.run_with(
        k,
        verbose,
        Some(&mut |k, source, request| {
            requested |= matches!(request, Request::Synthesize(_));
            produce(k, source, request, depth)
        }),
    )?;
    if !requested {
        return Err("--synth-depth requires a %synth request".into());
    }
    Ok(())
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
                mut address: Option<(&mut crate::decoder::Decoder, &mut crate::number::Pool)>|
     -> Result<Option<HoleEdits>, String> {
        let mut slots: Vec<_> = markers.iter().map(|&(_, m)| (m, None)).collect();
        let mut terms = Vec::new();
        for (i, &(token, m)) in markers.iter().enumerate() {
            let goal = crate::elab::inspect(k, &input, m, &slots)?;
            let draw = address.as_mut().map(|(d, p)| (&mut **d, &mut **p));
            let Some(solution) =
                crate::synth::fill(k, input.candidates, goal, draw, i + 1 < markers.len())?
            else {
                return Ok(None);
            };
            slots[i].1 = Some(solution.term);
            terms.push((token, solution.text));
        }
        crate::elab::filled(k, &input, &slots)?;
        Ok(Some(HoleEdits {
            terms,
            end: input.end,
        }))
    };
    if markers.len() == 1 {
        return path(k, None);
    }
    // Try the first path without spending bits on permutations of
    // independent holes. Decode alternatives if a later goal fails.
    if let Ok(Some(result)) = path(k, None) {
        return Ok(Some(result));
    }
    let mode = crate::decoder::Walk {
        mode: crate::decoder::Mode::Tree(8),
        finite: true,
        weights: Default::default(),
        seed: 0,
        adaptive: false,
        mutate: false,
        log: false,
        cold: false,
    };
    let mut solution = None;
    let mut pool = crate::number::Pool::new();
    crate::decoder::explore(&mode, &mut pool, 1_000_000, false, None, |d, p, left| {
        k.trial(left, |k| {
            // A failed type or usage constraint closes this assignment
            // only. The decoder retries earlier choices on a new path.
            if let Ok(Some(result)) = path(k, Some((d, p))) {
                solution = Some(result);
                Ok("solved\n".to_string())
            } else {
                Ok("no_answer\n".to_string())
            }
        })
    })?;
    Ok(solution)
}

pub fn bit_synthesis(
    input: &mut Parser,
    k: &mut Kernel,
    mode: &crate::decoder::Walk,
    budget: usize,
    proof: bool,
    depth: Depth,
) -> Result<String, String> {
    let (name, a) = input.synthesis_goal(k, Signature::General)?;
    crate::synth::walk(
        k,
        input.candidates(),
        (&name, a),
        mode,
        budget,
        proof,
        depth,
    )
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

pub fn certify(
    modules: &crate::lf_parse::Modules,
    signature: &str,
    claims: &str,
    fuel: usize,
) -> Result<(), String> {
    let mut kernel = Kernel::new(fuel);
    let mut source = parser(signature)?;
    modules.prepare(&mut source, &mut kernel)?;
    source.run(&mut kernel, false)?;
    let mut proof = parser(claims)?;
    proof.scope = std::mem::take(&mut source.scope);
    proof.run(&mut kernel, false)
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
