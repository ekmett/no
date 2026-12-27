//! A draw succeeds exactly when every query succeeds on its remaining
//! address. Only owned output escapes the enclosing declaration trial.
use crate::cli::{Output, ProofFormat};
use crate::decoder::Decoder;
use crate::frontend::{Program, Query};
use crate::lf::{Id, Kernel};
use crate::number::Pool;
use crate::{relational, solver};

// A stand-alone typed query has one immutable signature. Reuse its
// classification, but trial allocations and solver state are per draw.
pub(crate) fn probe(
    k: &mut Kernel,
    (program, objects, q): (&Program, &[Id], &Query),
    d: &mut Decoder,
    p: &mut Pool,
    left: &mut usize,
    output: &Output,
    route: &relational::Route,
) -> Result<String, String> {
    d.combined = true;
    if !d.ordinary() {
        d.resume(left, 0);
    }
    let answer = k.trial(left, |k| {
        let result = path(k, program, objects, d, p, output, Some((q, route)))?;
        if d.census && d.incomplete && d.pending == 0 {
            return Err("unresolved branch in answer enumeration".into());
        }
        d.answered = matches!(result, Path::Answer(_));
        Ok(match result {
            Path::Malformed(reason) => return Err(reason),
            Path::Answer(text) => text,
            Path::Miss(_) if d.incomplete => "unresolved\n".into(),
            Path::Miss(_) => "no_answer\n".into(),
        })
    });
    *left = d.available(*left);
    if *left == 0 {
        d.answered = false;
        return Ok("budget_exhausted\n".into());
    }
    answer
}

pub(super) enum Path {
    Malformed(String),
    Answer(String),
    // Number of checked goals actually attempted, including this failure.
    Miss(usize),
}

pub(super) fn path(
    k: &mut Kernel,
    program: &Program,
    objects: &[Id],
    d: &mut Decoder,
    p: &mut Pool,
    output: &Output,
    prepared: Option<(&Query, &relational::Route)>,
) -> Result<Path, String> {
    let proof = match output {
        Output::Proof(format) => Some(*format),
        Output::Decode { proof, .. } => *proof,
        _ => None,
    };
    let census = d.census;
    let reconstruct = proof.is_some() || census;
    let witness = matches!(output, Output::Witness);
    let certify = matches!(output, Output::Certify(_));
    let mut result = String::new();
    // Fresh per draw. Relative wide-number IDs in queries refer to the
    // signature *after* the current assignments and their declarations.
    let mut search_pool = k.pool().clone();
    let queries = match prepared {
        Some((q, _)) => std::slice::from_ref(q),
        None => &program.queries,
    };
    for (i, q) in queries.iter().enumerate() {
        if (proof.is_some() || certify) && q.all {
            return Err("proof output expects a single answer per query".into());
        }
        let typed = q.typed(k);
        if matches!(proof, Some(ProofFormat::Graph)) && !typed {
            let message = "--proof-graph requires typed queries".into();
            return if d.ordinary() && d.pending == 0 && !d.deferred {
                k.check_budget()?;
                Ok(Path::Malformed(message))
            } else {
                Err(message)
            };
        }
        let before = k.remaining_steps();
        let mut left = before;
        let resolved = if typed && !certify {
            let target = if reconstruct {
                relational::Output::Proof(None)
            } else if witness {
                relational::Output::Witness
            } else {
                relational::Output::Answer
            };
            relational::answer_with(
                k,
                objects,
                program,
                q,
                target,
                &mut left,
                Some((d, p, prepared.map(|(_, route)| route.clone()))),
            )
        } else {
            Ok(relational::Resolution::FirstOrder)
        };
        d.restore_slice(k);
        k.charge(before - left);
        k.check_budget()?;
        let resolved = resolved?;
        if census && matches!(resolved, relational::Resolution::Incomplete) {
            return Err("unresolved branch in answer enumeration".into());
        }
        let answer = if let relational::Resolution::Answer(answer) = resolved {
            answer
        } else {
            let run = solver::Run {
                witness,
                incomplete: matches!(resolved, relational::Resolution::Incomplete),
            };
            let before = left;
            left = d.available(left);
            k.reserve_steps(0);
            let projected = matches!(resolved, relational::Resolution::ProjectedProof);
            let target = if projected {
                solver::Output::Projected(k, objects)
            } else if reconstruct {
                solver::Output::Proof(k)
            } else if certify {
                solver::Output::Certify(k, None)
            } else if typed {
                solver::Output::Checked(k)
            } else {
                solver::Output::Search(k)
            };
            d.transfer(p, &mut search_pool);
            let answer = run.path(program, q, &mut search_pool, d, target, &mut left);
            d.transfer(&search_pool, p);
            left = d.total(left);
            d.restore_slice(k);
            k.charge(before - left);
            let mut text = match answer {
                Err(solver::PathError::UndefinedRoot(reason))
                    if !typed && d.ordinary() && d.pending == 0 && !d.deferred =>
                {
                    k.check_budget()?;
                    return Ok(Path::Malformed(reason));
                }
                result => result?,
            };
            if projected && !text.is_empty() {
                let source = crate::lf_parse::Candidates {
                    objects,
                    scope: &program.scope,
                };
                let Some(retained) = relational::distinct_projection(
                    k,
                    program,
                    (q, prepared.map(|(_, route)| route)),
                    source,
                    text,
                    reconstruct,
                    witness,
                )?
                else {
                    return Ok(Path::Miss(i + 1));
                };
                text = retained;
                left = k.remaining_steps();
            }
            // A failed reconstruction rejects this candidate while
            // earlier choices are still live, before publishing it.
            if !projected && !census && proof.is_some() && typed && !text.is_empty() {
                crate::lf_parse::check_answer(k, q, &text)?;
            }
            text
        };
        if answer.is_empty() || left == 0 {
            return Ok(Path::Miss(i + 1));
        }
        result.push_str(&answer);
    }
    Ok(Path::Answer(result))
}
