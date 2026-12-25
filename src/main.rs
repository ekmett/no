use no_core::{anf, elab, frontend, lf, lf_parse, number, replay_cli, usage};

mod air;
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

fn run() -> Result<(), String> {
    // A replay request must never dispatch an unrelated command first,
    // even an early exit such as --help or --lsp.
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.iter().any(|arg| replay_cli::selects(arg)) {
        return replay_cli::run(args);
    }
    let mut mode = None;
    let mut weights = std::collections::HashMap::new();
    let mut finite = false;
    let mut cold = false;
    let mut seed = None;
    let (mut adaptive, mut mutate, mut log) = (false, false, false);
    let mut path = String::new();
    let mut unique_proof = None;
    let mut signature = None;
    let mut arithmetic = None;
    let mut cases = None;
    let mut search_air = None;
    let mut checked_export = None;
    let mut reconstruct = false;
    let mut witness = false;
    let mut show_anf = false;
    let mut no_jit = false;
    let mut jit_proof = false;
    let mut budget = 1_000_000usize;
    let mut args = args.into_iter();
    while let Some(s) = args.next() {
        match s.as_str() {
            "--bits" | "--bit-depth" | "--luby" | "--draw" | "--draw-answers" if mode.is_some() => {
                return Err("choose one bit search mode".to_string())
            }
            "--cold" => cold = true,
            "--cases" if cases.is_none() => {
                cases = Some(args.next().ok_or("expected a case file")?);
            }
            "--draw" => mode = Some(decoder::Mode::Draw),
            "--draw-answers" => mode = Some(decoder::Mode::Answers),
            "--adaptive" => adaptive = true,
            "--mutate" => mutate = true,
            "--trace-draws" => log = true,
            "--range" => finite = true,
            "--weight" => {
                let spec = args.next().ok_or("expected NAME=WEIGHT".to_string())?;
                let (name, raw) = spec
                    .split_once('=')
                    .ok_or("expected NAME=WEIGHT".to_string())?;
                let w = raw
                    .parse::<u32>()
                    .ok()
                    .filter(|&w| w > 0)
                    .ok_or("expected positive 32-bit weight".to_string())?;
                if name.is_empty() || weights.insert(name.to_string(), w).is_some() {
                    return Err("expected a distinct weight name".to_string());
                }
                finite = true;
            }
            "--seed" => {
                seed = Some(
                    args.next()
                        .and_then(|x| x.parse::<u64>().ok())
                        .ok_or("expected unsigned seed".to_string())?,
                )
            }
            "--luby" => {
                let unit = args
                    .next()
                    .and_then(|x| x.parse::<usize>().ok())
                    .filter(|&x| x > 0)
                    .ok_or("expected positive Luby draw unit".to_string())?;
                mode = Some(decoder::Mode::Luby(unit));
                finite = true;
            }
            "--bits" => {
                mode = Some(decoder::Mode::Address(
                    args.next().ok_or("missing bit prefix".to_string())?,
                ))
            }
            "--bit-depth" => {
                mode = Some(decoder::Mode::Tree(
                    args.next()
                        .ok_or("missing bit depth".to_string())?
                        .parse::<usize>()
                        .map_err(|_| "invalid bit depth".to_string())?,
                ))
            }
            "--unique" => unique_proof = Some(None),
            "--verify-unique" => {
                unique_proof = Some(Some(
                    args.next()
                        .ok_or("expected uniqueness certificate".to_string())?,
                ))
            }
            "--unique-term" => search_air = Some(discovery::Export::Linear(None)),
            "--verify-unique-term" => {
                search_air = Some(discovery::Export::Linear(Some(
                    args.next()
                        .ok_or("expected a term certificate".to_string())?,
                )))
            }
            "--term-air" => search_air = Some(discovery::Export::Term),
            "--term-witness" => {
                search_air = Some(discovery::Export::Witness(
                    args.next()
                        .ok_or("expected a witness assignment".to_string())?,
                ))
            }
            "--air" | "--air-witness" | "--separator" => {
                if arithmetic.is_some() {
                    return Err("choose one arithmetic command".into());
                }
                let bits = args
                    .next()
                    .ok_or("expected AIR bit width".to_string())?
                    .parse::<usize>()
                    .map_err(|_| "invalid AIR bit width".to_string())?;
                let mode = match s.as_str() {
                    "--air" => air::Mode::Statement,
                    "--air-witness" => air::Mode::Witness,
                    _ => air::Mode::Separator {
                        arg: match args.next().as_deref() {
                            Some("auto") => None,
                            n => Some(
                                n.and_then(|arg| arg.parse::<usize>().ok())
                                    .and_then(|n| n.checked_sub(1))
                                    .ok_or("expected auto or a one-based separator argument")?,
                            ),
                        },
                        cases: None,
                        cold: false,
                    },
                };
                arithmetic = Some((bits, mode));
            }
            "--synth-air" | "--synth-trace" => {
                search_air = Some(if s == "--synth-trace" {
                    discovery::Export::Trace
                } else {
                    discovery::Export::Search
                })
            }
            "--lsp" => return lsp::run(),
            "--help" | "-h" => {
                println!("no --unique CLUES | no --verify-unique CERTIFICATE CLUES");
                println!("no --unique-term FILE | no --verify-unique-term CERTIFICATE FILE");
                println!("no --term-air FILE | no --term-witness CERTIFICATE FILE");
                println!("no --synth-air FILE | no --synth-trace FILE");
                println!("no --air BITS FILE | no --air-witness BITS FILE");
                println!("no --separator BITS (ARG|auto) [--cases PATH [--cold]] FILE");
                println!("no --bits PREFIX FILE | no --draw FILE | no --bit-depth N FILE");
                println!("no (--coverage|--output-coverage) FAMILY FILE    Export coverage matrices for Lean");
                println!("no --core NAME FILE    Export an explicit LF definition for Lean");
                println!("no --lsp   Run the language server over stdio");
                println!("no [--anf | --proof | --certify SIG.no] [--witness] [--steps N] FILE");
                println!("--no-jit keeps scalar constraints. --jit-proof prints the checked specialization law.");
                println!("Read LF signatures, definitions, rules and queries.");
                println!(
                    "--draw samples paths without replacement. --bit-depth N bounds address length."
                );
                println!("--draw-answers exhausts finite typed scalar search, then draws distinct answers.");
                println!(
                    "--range uses 32-bit intervals. --weight NAME=N sets a positive branch weight."
                );
                println!("--luby UNIT [--seed N] schedules local draws between root restarts.");
                println!("--adaptive scores remaining mass. --mutate reuses draws. --trace-draws logs decisions.");
                println!("--cold disables relational choice checkpoints.");
                println!("--proof exports checked synthesis, refutation and query evidence.");
                println!(
                    "no {}    Check supplied evidence or export its explicit LF graph.",
                    replay_cli::USAGE
                );
                println!("square : nat -> nat -> type. sq : pi (0 x : nat). square x (mul x x). %query square _ 144.");
                return Ok(());
            }
            "--certify" => {
                signature = Some(args.next().ok_or("expected LF signature".to_string())?)
            }
            "--no-jit" => no_jit = true,
            "--jit-proof" => jit_proof = true,
            "--proof" => reconstruct = true,
            "--core" | "--coverage" | "--output-coverage" => {
                if checked_export.is_some() {
                    return Err("select one LF export".into());
                }
                checked_export = Some((args.next().ok_or("expected an LF declaration name")?, s));
            }
            "--anf" => show_anf = true,
            "--witness" => witness = true,
            "--steps" => {
                budget = args
                    .next()
                    .ok_or("expected step count".to_string())?
                    .parse::<usize>()
                    .map_err(|_| "bad step count".to_string())?
            }
            _ => {
                if path.is_empty() {
                    path = s;
                } else {
                    return Err("use one source file".to_string());
                }
            }
        }
    }
    if finite && mode.is_none() {
        return Err(
            "range decoding requires --bits, --draw, --draw-answers, --bit-depth or --luby"
                .to_string(),
        );
    }
    if let Some(file) = cases {
        let Some((
            _,
            air::Mode::Separator {
                cases,
                cold: disabled,
                ..
            },
        )) = &mut arithmetic
        else {
            return Err("--cases requires --separator".into());
        };
        *cases = Some(std::fs::read_to_string(&file).map_err(|_| format!("cannot read {file}"))?);
        *disabled = std::mem::take(&mut cold);
    }
    if (cold || adaptive || mutate || log || seed.is_some())
        && matches!(mode, None | Some(decoder::Mode::Address(_)))
    {
        return Err(
            "sampling options require --draw, --draw-answers, --luby or --bit-depth".to_string(),
        );
    }
    let walk = mode.map(|mode| decoder::Walk {
        mode,
        weights,
        finite,
        seed: seed.unwrap_or(0),
        cold,
        adaptive,
        mutate,
        log,
    });
    if path.is_empty() {
        return Err(
            "usage: no [--anf | --proof | --certify SIG.no] [--witness] [--steps N] FILE"
                .to_string(),
        );
    }
    let raw = std::fs::read_to_string(&path).map_err(|_| format!("cannot read {}", path))?;
    if let Some((name, format)) = checked_export {
        if walk.is_some()
            || unique_proof.is_some()
            || search_air.is_some()
            || signature.is_some()
            || arithmetic.is_some()
            || witness
            || show_anf
            || jit_proof
            || reconstruct
        {
            return Err("LF export requires a standalone run".to_string());
        }
        let graph = lf_parse::Modules::load(&path, &raw)?;
        let mut parser = discovery::parser(&raw)?;
        let mut k = lf::Kernel::new(budget);
        graph.prepare(&mut parser, &mut k)?;
        parser.run(&mut k, false)?;
        let result = if format == "--core" {
            k.core_text(&name)?
        } else if format == "--output-coverage" {
            elab::coverage::outputs(&mut k, &name)?
        } else {
            elab::coverage::export(&mut k, &name)?
        };
        print!("{}", result);
        return Ok(());
    }
    if walk.is_some()
        && (unique_proof.is_some()
            || search_air.is_some()
            || signature.is_some()
            || arithmetic.is_some()
            || witness
            || show_anf
            || jit_proof
            || raw.trim_start().starts_with("NO-COLUMNS-1 "))
    {
        return Err("bit search requires a standalone query or synthesis goal".to_string());
    }
    if let Some(proof) = unique_proof {
        if arithmetic.is_some()
            || search_air.is_some()
            || reconstruct
            || signature.is_some()
            || show_anf
            || jit_proof
            || witness
        {
            return Err("uniqueness expects a standalone clues file".to_string());
        }
        let result = if let Some(file) = proof {
            unique::verify(
                &raw,
                &std::fs::read_to_string(file)
                    .map_err(|_| "cannot read uniqueness certificate".to_string())?,
            )?
        } else {
            unique::prove(&raw, budget)?
        };
        print!("{}", result);
        return Ok(());
    }
    let modules = lf_parse::Modules::load(&path, &raw)?;
    if let Some(trace) = search_air {
        if arithmetic.is_some()
            || reconstruct
            || signature.is_some()
            || show_anf
            || jit_proof
            || witness
        {
            return Err("search export requires a standalone run".to_string());
        }
        let mut k = lf::Kernel::new(budget);
        let mut parser = discovery::parser(&raw)?;
        modules.prepare(&mut parser, &mut k)?;
        print!("{}", discovery::short_problem(&mut parser, &mut k, trace)?);
        return Ok(());
    }
    if reconstruct && signature.is_some() {
        return Err("choose --proof or --certify".to_string());
    }
    let certify = signature.is_some() || reconstruct;
    if certify && (witness || show_anf || raw.trim_start().starts_with("NO-COLUMNS-1 ")) {
        return Err("proof output requires queries without diagnostic flags".to_string());
    }
    if arithmetic.is_some()
        && (walk.is_some()
            || certify
            || witness
            || show_anf
            || jit_proof
            || raw.trim_start().starts_with("NO-COLUMNS-1 "))
    {
        return Err("AIR export expects a standalone source query".to_string());
    }
    if raw.trim_start().starts_with("NO-COLUMNS-1 ") {
        for line in raw.lines() {
            if !line.is_empty() {
                println!("{}", tape::evaluate(line));
            }
        }
        return Ok(());
    }
    let mut parser = discovery::parser(&raw)?;
    let queries = parser.has_queries();
    let synthesis = walk.as_ref().filter(|_| !queries);
    if synthesis.is_some_and(|mode| matches!(mode.mode, decoder::Mode::Answers)) {
        return Err("--draw-answers requires one typed scalar query".into());
    }
    let lf_budget = if queries || walk.is_some() {
        1_000_000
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
    if let Some(mode) = synthesis {
        let result = discovery::bit_synthesis(&mut parser, &mut kernel, mode, budget, reconstruct)?;
        if let Some(imports) = replay {
            imports.replay(&raw, &result)?;
        }
        print!("{}", result);
        return Ok(());
    }
    parser.run(
        &mut kernel,
        !certify && !show_anf && !jit_proof && arithmetic.is_none(),
    )?;
    if let Some((bits, mode)) = arithmetic {
        print!(
            "{}",
            air::compile(
                &parser.program,
                &mut kernel.pool().clone(),
                bits,
                mode,
                budget
            )?
        );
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
    // Built-in list operations and constraint names are fallbacks. Typed
    // goals must dispatch to their declared constructors, including in
    // callbacks. lt and ne are the kernel's own arithmetic predicates.
    for name in [
        "permutation",
        "column",
        "boxes",
        "all_distinct",
        "length",
        "array",
        "nth",
        "between",
        "mod",
        "label",
        "neq",
    ] {
        if kernel.declared(name) {
            program.shadowed.insert(name.to_string());
        }
    }
    if walk.is_some() && program.queries.len() != 1 {
        return Err("bit search expects one query".to_string());
    }
    if program.queries.is_empty() && !show_anf && !jit_proof {
        if let Some(imports) = replay {
            imports.replay(&raw, &certificates)?;
            print!("{}", certificates);
            return Ok(());
        }
        if certify || witness {
            return Err("source has no query".to_string());
        }
        return Ok(());
    }
    let library = lf_parse::Parser::prelude(prelude::SOURCE, &mut kernel)?;
    for mut clause in library.clauses {
        clause.line = 0;
        program.clauses.push(clause);
    }
    if jit_proof && (no_jit || show_anf || certify || witness) {
        return Err("--jit-proof requires a standalone run".to_string());
    }
    if !no_jit {
        jit::specialize(&mut program, &mut kernel, jit_proof)?;
    }
    if jit_proof {
        return Ok(());
    }
    if show_anf {
        program.clauses.retain(|c| c.line != 0);
        anf::dump(&program, kernel.pool());
        return Ok(());
    }
    // Preserve the signature's interned numeric prefix. Search and kernel
    // trials can extend and rewind their own pools independently.
    let mut search_pool = kernel.pool().clone();
    if let Some(mode) = walk {
        let typed = program.queries[0].typed(&kernel);
        let result = decoder::walk(
            &mode,
            &program,
            &program.queries[0],
            &mut search_pool,
            budget,
            reconstruct,
            typed.then_some(&mut kernel),
        )?;
        if let Some(imports) = replay {
            if !result.starts_with("%check ") {
                return Err(result.trim().to_string());
            }
            certificates.push_str(&result);
            imports.replay(&raw, &certificates)?;
            print!("{}", certificates);
        } else {
            print!("{}", result);
        }
        return Ok(());
    }
    for q in &program.queries {
        if certify && q.all {
            return Err("proof output expects a single answer per query".to_string());
        }
        let mut remaining = budget;
        let resolved = if !witness && (!certify || reconstruct) && q.typed(&kernel) {
            relational::answer(&mut kernel, &objects, q, reconstruct, &mut remaining)?
        } else {
            None
        };
        let answer = if let Some(answer) = resolved {
            answer
        } else {
            let output = if reconstruct {
                solver::Output::Proof
            } else if certify {
                solver::Output::Certify
            } else if q.typed(&kernel) {
                solver::Output::Checked(&mut kernel)
            } else {
                solver::Output::Search
            };
            solver::solve(
                &program,
                q,
                &mut search_pool,
                witness,
                output,
                &mut remaining,
            )?
        };
        if certify {
            certificates.push_str(&answer);
        } else {
            print!("{}", answer);
        }
    }
    if let Some(imports) = replay {
        imports.replay(&raw, &certificates)?;
        print!("{}", certificates);
    }
    if let Some(path) = signature {
        let sig = std::fs::read_to_string(&path).map_err(|_| format!("cannot read {}", path))?;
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
