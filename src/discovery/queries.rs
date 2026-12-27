//! A draw succeeds exactly when every query succeeds on its remaining
//! address. Only owned output escapes the enclosing declaration trial.
use crate::cli::{Output, ProofFormat};
use crate::decoder::Decoder;
use crate::frontend::Program;
use crate::lf::{Id, Kernel};
use crate::number::Pool;
use crate::{relational, solver};

pub(super) fn path(
    k: &mut Kernel,
    program: &Program,
    objects: &[Id],
    d: &mut Decoder,
    p: &mut Pool,
    output: &Output,
) -> Result<Option<String>, String> {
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
    for q in &program.queries {
        if (proof.is_some() || certify) && q.all {
            return Err("proof output expects a single answer per query".into());
        }
        let typed = q.typed(k);
        if matches!(proof, Some(ProofFormat::Graph)) && !typed {
            return Err("--proof-graph requires typed queries".into());
        }
        let before = k.remaining_steps();
        let mut left = before;
        if census && relational::needs_resolution(k, program, q, &mut left)? {
            k.charge(before - left);
            return Err("incomplete query coverage in answer enumeration".into());
        }
        let resolved = if typed && !certify {
            let target = if reconstruct {
                relational::Output::Proof(None)
            } else if witness {
                relational::Output::Witness
            } else {
                relational::Output::Answer
            };
            relational::answer_with(k, objects, program, q, target, &mut left, Some((d, p)))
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
            let alias = matches!(resolved, relational::Resolution::ProjectedProof);
            let target = if reconstruct || alias {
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
            let mut text = answer?;
            if alias && !text.is_empty() {
                let source = crate::lf_parse::Candidates {
                    objects,
                    scope: &program.scope,
                };
                let Some(retained) =
                    relational::distinct_projection(k, q, source, text, proof.is_some(), witness)?
                else {
                    return Ok(None);
                };
                text = retained;
                left = k.remaining_steps();
            }
            // A failed reconstruction rejects this candidate while
            // earlier choices are still live, before publishing it.
            if !alias && !census && proof.is_some() && typed && !text.is_empty() {
                crate::lf_parse::check_answer(k, q, &text)?;
            }
            text
        };
        if answer.is_empty() || left == 0 {
            return Ok(None);
        }
        result.push_str(&answer);
    }
    Ok(Some(result))
}
