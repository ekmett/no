use no_core::{anf, elab, frontend, lf, lf_parse, number, replay_cli, usage};

mod air;
mod cli;
mod decoder;
mod discovery;
mod editor;
mod jit;
mod json;
mod linear;
mod lsp;
mod prelude;
mod range;
mod recurrence;
mod relational;
mod scalar;
mod solver;
mod synth;
mod tape;
mod unique;

use cli::{Action, LfExport, Output};

const DEFAULT_STEPS: usize = 1_000_000;

fn help() {
    println!("no --unique CLUES | no --verify-unique CERTIFICATE CLUES");
    println!("no --unique-term FILE | no --verify-unique-term CERTIFICATE FILE");
    println!("no --term-air FILE | no --term-witness CERTIFICATE FILE");
    println!("no --synth-air FILE | no --synth-trace FILE");
    println!("no --air BITS FILE | no --air-witness BITS FILE");
    println!("no --separator BITS (ARG|auto) [--cases PATH [--cold]] FILE");
    println!(
        "no [--proof] (--bits PREFIX | --draw | --draw-answers | --bit-depth N | --luby UNIT) FILE"
    );
    println!("no (--coverage|--output-coverage) FAMILY FILE    Export coverage matrices for Lean");
    println!("no --schedule FAMILY FILE    Export the indexed rule schedule for Lean");
    println!("no --core NAME FILE    Export an explicit LF definition for Lean");
    println!("no --lsp   Run the language server over stdio");
    println!(
        "no [--anf | --proof | --proof-graph | --witness | --certify SIG.no] [--steps N] FILE"
    );
    println!(
        "--no-jit keeps scalar constraints. --jit-proof prints the checked specialization law."
    );
    println!("Read LF signatures, definitions, rules and queries.");
    println!("--draw samples paths without replacement. --bit-depth N bounds address length.");
    println!("--draw-answers samples distinct answers from checked finite typed scalar support.");
    println!("--range uses 32-bit intervals. --weight NAME=N sets a positive branch weight.");
    println!("--luby UNIT [--seed N] schedules local draws between root restarts.");
    println!(
        "--adaptive scores remaining mass. --mutate reuses draws. --trace-draws logs decisions."
    );
    println!("--cold disables relational choice checkpoints.");
    println!("--proof exports checked synthesis, refutation and query evidence.");
    println!(
        "no {}    Check supplied evidence or export its explicit LF graph.",
        replay_cli::USAGE
    );
    println!("square : nat -> nat -> type. sq : pi (0 x : nat). square x (mul x x). %query square _ 144.");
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
    let raw = read(&path)?;
    let budget = steps.unwrap_or(DEFAULT_STEPS);
    if raw.trim_start().starts_with("NO-COLUMNS-1 ") {
        if steps.is_some()
            || !matches!(
                action,
                Action::Program {
                    output: Output::Normal,
                    jit: true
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
        Action::Lf(export, name) => {
            let (mut parser, mut k) = prepared(budget)?;
            parser.run(&mut k, false)?;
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
            parser.run(&mut k, false)?;
            air::compile(&parser.program, &mut k.pool().clone(), bits, mode, budget)?
        }
        Action::Program { output, jit } => return program(&path, &raw, output, jit, budget),
    };
    print!("{result}");
    Ok(())
}

fn read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|_| format!("cannot read {path}"))
}

fn program(path: &str, raw: &str, output: Output, jit: bool, budget: usize) -> Result<(), String> {
    let modules = lf_parse::Modules::load(path, raw)?;
    let mut parser = discovery::parser(raw)?;
    let queries = parser.has_queries();
    let graph_mode = matches!(output, Output::ProofGraph);
    let reconstruct =
        graph_mode || matches!(output, Output::Proof | Output::Decode { proof: true, .. });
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
    let (mut kernel, replay) = if reconstruct {
        let (k, imports) = modules.for_proof(&mut parser, lf_budget)?;
        (k, Some(imports))
    } else {
        let mut k = lf::Kernel::new(lf_budget);
        modules.prepare(&mut parser, &mut k)?;
        (k, None)
    };
    if let Output::Decode { walk, proof } = &output {
        if !queries {
            let result = discovery::bit_synthesis(&mut parser, &mut kernel, walk, budget, *proof)?;
            if let Some(imports) = replay {
                imports.replay(raw, &result)?;
            }
            print!("{result}");
            return Ok(());
        }
    }
    parser.run(&mut kernel, matches!(output, Output::Normal))?;
    for (_, message) in &parser.reports {
        println!("ok {}", message);
    }
    let (mut program, objects, generated) = parser.into_program();
    let mut certificates = if reconstruct {
        generated
    } else {
        String::new()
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
    if program.queries.is_empty() && !diagnostic {
        if let Some(imports) = replay {
            publish(imports, &certificates, None)?;
        }
        return Ok(());
    }

    let mut library = lf_parse::Parser::prelude(prelude::SOURCE, &mut kernel)?;
    for clause in &mut library.clauses {
        clause.line = 0;
    }
    program.clauses.append(&mut library.clauses);
    let jit_proof = matches!(output, Output::JitProof);
    if jit {
        jit::specialize(&mut program, &mut kernel, jit_proof)?;
    }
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
    if let Output::Decode { walk, proof } = output {
        let [query] = program.queries.as_slice() else {
            return Err("bit search expects one query".into());
        };
        let typed = query.typed(&kernel);
        let result = decoder::walk(
            &walk,
            &program,
            query,
            &mut search_pool,
            budget,
            proof,
            typed.then_some(&mut kernel),
        )?
        .unwrap_or_else(|| "no_answer\n".into());
        if let Some(imports) = replay {
            if !result.starts_with("%check ") {
                return Err(result.trim().to_string());
            }
            certificates.push_str(&result);
            imports.replay(raw, &certificates)?;
            print!("{certificates}");
        } else {
            print!("{result}");
        }
        return Ok(());
    }
    let mut graph =
        (graph_mode && certificates.is_empty()).then(|| lf_parse::QueryGraph::new(&program.scope));
    let certify = graph_mode || matches!(output, Output::Proof | Output::Certify(_));
    for q in &program.queries {
        if certify && q.all {
            return Err("proof output expects a single answer per query".to_string());
        }
        let mut remaining = budget;
        let typed = q.typed(&kernel);
        if graph_mode && !typed {
            return Err("--proof-graph requires typed queries".into());
        }
        let resolved =
            if typed && matches!(output, Output::Normal | Output::Proof | Output::ProofGraph) {
                relational::answer(
                    &mut kernel,
                    &objects,
                    &program,
                    q,
                    reconstruct,
                    &mut remaining,
                )?
            } else {
                None
            };
        let answer = if let Some(answer) = resolved {
            if let Some(g) = &mut graph {
                g.record_text(&mut kernel, q, &answer)?;
                continue;
            }
            answer
        } else {
            let target = match output {
                Output::ProofGraph => match &mut graph {
                    Some(g) => solver::Output::Graph(&mut kernel, g),
                    None => solver::Output::Proof,
                },
                Output::Proof => solver::Output::Proof,
                Output::Certify(_) => solver::Output::Certify,
                _ if typed => solver::Output::Checked(&mut kernel),
                _ => solver::Output::Search,
            };
            solver::solve(
                &program,
                q,
                &mut search_pool,
                matches!(output, Output::Witness),
                target,
                &mut remaining,
            )?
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
    if let Output::Certify(path) = output {
        let sig = read(&path)?;
        discovery::certify(
            &lf_parse::Modules::load(&path, &sig)?,
            &sig,
            &certificates,
            budget,
        )?;
        print!("{}", certificates);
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
