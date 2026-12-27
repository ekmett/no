use no_core::{anf, elab, frontend, lf, lf_parse, number, replay_cli, usage};

mod air;
mod cli;
mod decoder;
mod discovery;
mod editor;
mod file_uri;
mod jit;
mod json;
mod linear;
mod lsp;
mod matching;
mod prelude;
mod range;
mod recurrence;
mod relational;
mod scalar;
mod solver;
mod synth;
mod tape;
mod unique;

use cli::{Action, LfExport, Output, ProofFormat};

const DEFAULT_STEPS: usize = 1_000_000;

fn help() {
    println!("no --unique CLUES | no --verify-unique CERTIFICATE CLUES");
    println!("no --unique-term FILE | no --verify-unique-term CERTIFICATE FILE");
    println!("no --term-air FILE | no --term-witness CERTIFICATE FILE");
    println!("no --synth-air FILE | no --synth-trace FILE");
    println!("no --air BITS FILE | no --air-witness BITS FILE");
    println!("no --separator BITS (ARG|auto) [--cases PATH [--cold]] FILE");
    println!(
        "no [--proof | --proof-graph] (--bits PREFIX | --draw | --draw-answers | --bit-depth N | --luby UNIT) FILE"
    );
    println!("no (--coverage|--output-coverage) FAMILY FILE    Export coverage matrices for Lean");
    println!("no --schedule FAMILY FILE    Export the indexed rule schedule for Lean");
    println!("no --publish SIGNATURE ENTRY    Export public implementations for replay");
    println!("no --core NAME FILE    Export an explicit LF definition for Lean");
    println!("no --lsp   Run the language server over stdio");
    println!(
        "no [--anf | --proof | --proof-graph | --witness | --certify SIGNATURE] [--steps N] FILE"
    );
    println!(
        "--no-jit keeps scalar constraints. --jit-proof prints the checked specialization law."
    );
    println!("Read LF signatures, definitions, rules and queries. Use .lno for literate source.");
    println!(
        "--synth-depth N bounds backward steps per %synth path (0 to {}).",
        lf::MAX_CHECK_DEPTH
    );
    println!(
        "Ordinary first-answer search can reach depth {} by default. Addressed search and enumeration default to 4.",
        lf::MAX_CHECK_DEPTH
    );
    println!("--draw samples paths without replacement. --bit-depth N bounds address length.");
    println!("--draw-answers samples distinct answers from checked finite typed scalar support.");
    println!("--range uses 32-bit intervals. --weight NAME=N sets a positive branch weight.");
    println!("--luby UNIT [--seed N] schedules local draws between root restarts.");
    println!(
        "--adaptive scores remaining mass. --mutate reuses draws. --trace-draws logs decisions."
    );
    println!("--cold disables relational choice checkpoints.");
    println!("--proof exports checked synthesis, refutation and query evidence.");
    println!("--proof-graph exports checked LF evidence as a replayed NO-LF-1 graph.");
    println!(
        "no {}    Check supplied evidence or export its explicit LF graph.",
        replay_cli::USAGE
    );
    println!("square : nat -> nat -> type");
    println!("sq : (0 x : nat) -> square x (mul x x)");
    println!("%query square _ 144");
}

fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    // Both binaries give the complete request to the same replay parser.
    if args.iter().any(|arg| replay_cli::selects(arg)) {
        return replay_cli::run(args);
    }
    if let [flag] = args.as_slice() {
        match flag.as_str() {
            "--lsp" => return lsp::run(),
            "--help" | "-h" => {
                help();
                return Ok(());
            }
            _ => {}
        }
    }
    let cli::Request {
        path,
        steps,
        action,
    } = cli::parse(&args)?;
    let raw = match action {
        Action::Unique(_) => read(&path)?,
        _ => lf_parse::Modules::read_source(&path)?,
    };
    let budget = steps.unwrap_or(DEFAULT_STEPS);
    if raw.trim_start().starts_with("NO-COLUMNS-1 ")
        && !no_core::literate::is_literate_path(path.as_ref())
    {
        if steps.is_some()
            || !matches!(
                action,
                Action::Program {
                    output: Output::Normal,
                    jit: true,
                    depth: None
                }
            )
        {
            return Err("NO-COLUMNS-1 tapes require a plain run without options".into());
        }
        for line in raw.lines().filter(|line| !line.is_empty()) {
            println!("{}", tape::evaluate(line));
        }
        return Ok(());
    }
    let prepared = |fuel| {
        let modules = lf_parse::Modules::load(&path, &raw)?;
        let mut parser = discovery::parser(&raw)?;
        let mut k = lf::Kernel::new(fuel);
        modules.prepare(&mut parser, &mut k)?;
        Ok::<_, String>((parser, k))
    };
    let result = match action {
        Action::Unique(None) => unique::prove(&raw, budget)?,
        Action::Unique(Some(file)) => unique::verify(&raw, &read(&file)?)?,
        Action::Short(export) => {
            let (mut parser, mut k) = prepared(budget)?;
            discovery::short_problem(&mut parser, &mut k, export)?
        }
        Action::Publish(file) => {
            let signature = lf_parse::Modules::read_source(&file)?;
            let verifier = lf_parse::Modules::load(&file, &signature)?;
            let (parser, k) = prepared(budget)?;
            discovery::publish(parser, k, &verifier, &signature)?
        }
        Action::Lf(export, name) => {
            let (mut parser, mut k) = prepared(budget)?;
            discovery::run(&mut parser, &mut k, false, None)?;
            let name = parser.resolved(name)?;
            match export {
                LfExport::Core => k.core_text(&name)?,
                LfExport::Coverage => elab::coverage::export(&mut k, &name)?,
                LfExport::OutputCoverage => elab::coverage::outputs(&mut k, &name)?,
                LfExport::Schedule => elab::coverage::schedule(&mut k, &name)?,
            }
        }
        Action::Arithmetic(bits, mode) => {
            let (mut parser, mut k) = prepared(DEFAULT_STEPS)?;
            discovery::run(&mut parser, &mut k, false, None)?;
            air::compile(&parser.program, &mut k.pool().clone(), bits, mode, budget)?
        }
        Action::Program { output, jit, depth } => {
            return program(&path, &raw, output, jit, budget, depth)
        }
    };
    print!("{result}");
    Ok(())
}

fn read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|_| format!("cannot read {path}"))
}

fn program(
    path: &str,
    raw: &str,
    output: Output,
    jit: bool,
    budget: usize,
    depth: Option<synth::Depth>,
) -> Result<(), String> {
    let modules = lf_parse::Modules::load(path, raw)?;
    let mut parser = discovery::parser(raw)?;
    let queries = parser.has_queries();
    let format = match &output {
        Output::Proof(format) => Some(*format),
        Output::Decode { proof, .. } => *proof,
        _ => None,
    };
    let graph_mode = matches!(format, Some(ProofFormat::Graph));
    let reconstruct = format.is_some();
    let diagnostic = matches!(output, Output::Anf | Output::JitProof);
    if !queries && !diagnostic {
        if !jit {
            return Err("--no-jit requires a query or --anf".into());
        }
        match &output {
            Output::Witness | Output::Certify(_) => return Err("source has no query".into()),
            Output::Decode { walk, .. } if matches!(walk.mode, decoder::Mode::Answers) => {
                return Err("--draw-answers requires one typed scalar query".into())
            }
            Output::Decode { walk, .. } if walk.cold => {
                return Err("--cold requires a relational query or separator cases".into())
            }
            _ => {}
        }
    }
    // With search, --steps applies to each query or synthesis walk.
    let lf_budget = if (queries && !diagnostic) || matches!(output, Output::Decode { .. }) {
        DEFAULT_STEPS
    } else {
        budget
    };
    let (mut kernel, mut replay) = if reconstruct {
        let (k, imports) = modules.for_proof(&mut parser, lf_budget)?;
        (k, Some(imports))
    } else {
        let mut k = lf::Kernel::new(lf_budget);
        modules.prepare(&mut parser, &mut k)?;
        (k, None)
    };
    // A supplied binding can affect later declarations. Compile the full
    // text in source order in that case. Query-only files can instead share
    // each checked answer's terms before its temporary arena is rewound.
    let publish = |imports: lf_parse::CheckedImports<'_>,
                   text: &str,
                   graph: Option<lf_parse::QueryGraph>|
     -> Result<(), String> {
        if graph_mode {
            let data = match graph {
                Some(g) => g.finish(),
                None => imports.compile_proof(raw, text)?,
            };
            lf_parse::replay(&modules, raw, &data, lf_budget)?;
            print!("{data}");
        } else {
            imports.replay(raw, text)?;
            print!("{text}");
        }
        Ok(())
    };
    // Only a suspended first-answer search consumes this verifier.
    // A completed answer census must export its exact selected witness.
    let census = matches!(&output, Output::Decode { walk, .. } if matches!(walk.mode, decoder::Mode::Answers));
    let mut verifier = || {
        replay
            .take()
            .ok_or("missing graph verifier")?
            .statement(raw)
    };
    let mut recipient = match &output {
        Output::Certify(path) => Some(discovery::Verifier::load(path, budget)?),
        _ => None,
    };
    let answer = if let Some(receiver) = &mut recipient {
        receiver.discover(&mut parser, &mut kernel, &output, jit, budget)?
    } else {
        discovery::entry(
            &mut parser,
            &mut kernel,
            &output,
            jit,
            if graph_mode && !census {
                Some(&mut verifier)
            } else {
                None
            },
            depth,
            budget,
        )?
    };
    if let Some(result) = answer {
        if let Some(imports) = replay {
            return publish(imports, &result, None);
        }
        print!("{result}");
        return Ok(());
    }
    for (_, message) in &parser.reports {
        println!("ok {}", message);
    }
    let (mut program, objects, generated) = parser.into_program();
    let mut certificates = if reconstruct {
        generated
    } else {
        String::new()
    };
    if program.queries.is_empty() && !diagnostic {
        if let Some(imports) = replay {
            publish(imports, &certificates, None)?;
        }
        return Ok(());
    }

    let jit_proof = matches!(output, Output::JitProof);
    prepare_queries(&mut kernel, &mut program, jit, jit_proof)?;
    if jit_proof {
        return Ok(());
    }
    if matches!(output, Output::Anf) {
        program.clauses.retain(|c| c.line != 0);
        anf::dump(&program, kernel.pool());
        return Ok(());
    }
    // Preserve the signature's interned numeric prefix. Search and kernel
    // trials can extend and rewind their own pools independently.
    let mut search_pool = kernel.pool().clone();
    let mut graph =
        (graph_mode && certificates.is_empty()).then(|| lf_parse::QueryGraph::new(&program.scope));
    if let Output::Decode { walk, .. } = output {
        let [query] = program.queries.as_slice() else {
            return Err(if matches!(walk.mode, decoder::Mode::Answers) {
                "--draw-answers requires one typed scalar query"
            } else {
                "bit search expects one query"
            }
            .into());
        };
        let typed = query.typed(&kernel);
        if graph_mode && !typed {
            return Err("--proof-graph requires typed queries".into());
        }
        // Fixed addresses and selected census witnesses get exactly
        // one read. Other graph walks can decline a candidate in place.
        let retry = !matches!(
            walk.mode,
            decoder::Mode::Address(_) | decoder::Mode::Answers
        );
        let export = match &mut graph {
            Some(g) if retry => decoder::Export::Graph(g),
            _ => reconstruct.into(),
        };
        let result = decoder::walk(
            &walk,
            (&program, &objects),
            query,
            &mut search_pool,
            budget,
            export,
            &mut kernel,
        )?
        .unwrap_or_else(|| "no_answer\n".into());
        if let Some(imports) = replay {
            if !result.starts_with("%check ") {
                return Err(result.trim().to_string());
            }
            // Replay only the retained claim. A new search at this
            // public key could choose different private inputs.
            if let Some(g) = &mut graph {
                if !retry {
                    g.record_text(&mut kernel, query, &result)?;
                }
            } else {
                certificates.push_str(&result);
            }
            publish(imports, &certificates, graph)?;
        } else {
            print!("{result}");
        }
        return Ok(());
    }
    let mut certifier = recipient
        .as_mut()
        .map(|verifier| move |claim| verifier.review(claim));
    let certify = reconstruct || certifier.is_some();
    for q in &program.queries {
        if certify && q.all {
            return Err("proof output expects a single answer per query".to_string());
        }
        let mut remaining = budget;
        let typed = q.typed(&kernel);
        if graph_mode && !typed {
            return Err("--proof-graph requires typed queries".into());
        }
        let open = typed
            && q.all
            && q.family_route == Some(frontend::ProofRoute::Open)
            && matches!(output, Output::Normal | Output::Witness);
        let resolved = if !open
            && typed
            && matches!(output, Output::Normal | Output::Proof(_) | Output::Witness)
        {
            relational::answer(
                &mut kernel,
                &objects,
                &program,
                q,
                if reconstruct {
                    relational::Output::Proof(graph.as_mut())
                } else if matches!(output, Output::Witness) {
                    relational::Output::Witness
                } else {
                    relational::Output::Answer
                },
                &mut remaining,
            )?
        } else {
            relational::Resolution::FirstOrder
        };
        if open || matches!(resolved, relational::Resolution::NeedsType) {
            let export = if let Some(g) = &mut graph {
                decoder::Export::Graph(g)
            } else if reconstruct {
                decoder::Export::Text
            } else if matches!(output, Output::Witness) {
                decoder::Export::Witness
            } else {
                decoder::Export::Answers
            };
            let result = decoder::walk(
                &decoder::Walk::ordinary(),
                (&program, &objects),
                q,
                &mut search_pool,
                remaining,
                export,
                &mut kernel,
            )?;
            let answer = result.unwrap_or_else(|| "no_answer\n".into());
            if reconstruct {
                if !answer.starts_with("%check ") {
                    return Err(answer.trim().into());
                }
                if graph.is_none() {
                    certificates.push_str(&answer);
                }
            } else {
                print!("{answer}");
            }
            continue;
        }
        let answer = if let relational::Resolution::Answer(answer) = resolved {
            if graph.is_some() {
                // Resolution recorded the checked answer before its trial rewound.
                continue;
            }
            answer
        } else {
            let target = match (&output, certifier.as_mut()) {
                (_, Some(check)) => solver::Output::Certify(&mut kernel, Some(check)),
                (Output::Proof(ProofFormat::Graph), _) => match &mut graph {
                    Some(g) => {
                        let prior = match &resolved {
                            relational::Resolution::Rejected(reason) => Some(reason.clone()),
                            _ => None,
                        };
                        solver::Output::Graph(&mut kernel, g, prior)
                    }
                    None => solver::Output::Proof(&mut kernel),
                },
                (Output::Proof(ProofFormat::Text), _) => solver::Output::Proof(&mut kernel),
                _ if typed => solver::Output::Checked(&mut kernel),
                _ => solver::Output::Search(&mut kernel),
            };
            solver::Run {
                witness: matches!(output, Output::Witness),
                incomplete: matches!(resolved, relational::Resolution::Incomplete),
            }
            .solve(&program, q, &mut search_pool, target, &mut remaining)?
        };
        if graph.is_some() {
            if !answer.is_empty() {
                return Err(answer.trim().to_string());
            }
        } else if certify {
            certificates.push_str(&answer);
        } else {
            print!("{}", answer);
        }
    }
    if let Some(imports) = replay {
        publish(imports, &certificates, graph)?;
    }
    if certifier.is_some() {
        print!("{}", certificates);
    }
    Ok(())
}
fn prepare_queries(
    kernel: &mut lf::Kernel,
    program: &mut frontend::Program,
    jit: bool,
    jit_proof: bool,
) -> Result<(), String> {
    let mut library = lf_parse::Parser::prelude(prelude::SOURCE, kernel)?;
    for clause in &mut library.clauses {
        clause.line = 0;
    }
    program.clauses.append(&mut library.clauses);
    if jit {
        jit::specialize(program, kernel, jit_proof)?;
    }
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("no: {}", e);
        std::process::exit(2);
    }
}

#[cfg(all(test, feature = "bench"))]
#[path = "../tests/bench/solver_phases.rs"]
mod solver_phases;
