mod anf;
mod frontend;
mod lf;
mod lf_parse;
mod nat;
mod number;
mod prelude;
mod recurrence;
mod solver;
mod tape;
mod usage;

fn run() -> Result<(), String> {
    let mut path = String::new();
    let mut signature = None;
    let mut lf_mode = false;
    let mut witness = false;
    let mut show_anf = false;
    let mut budget = 1_000_000usize;
    let mut args = std::env::args().skip(1);
    while let Some(s) = args.next() {
        match s.as_str() {
            "--help" | "-h" => {
                println!("clank [--lf | --anf | --certify SIG.lf] [--witness] [--steps N] FILE");
                println!("Use --lf or a .lf extension for quantitative LF.");
                println!("Read defrel clauses and query or query all requests.");
                println!("Example: defrel square(x,y) do y=x*x end query square(_,144)");
                return Ok(());
            }
            "--certify" => {
                signature = Some(args.next().ok_or("expected LF signature".to_string())?)
            }
            "--lf" => lf_mode = true,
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
    if path.is_empty() {
        return Err(
            "usage: clank [--lf | --anf | --certify SIG.lf] [--witness] [--steps N] FILE"
                .to_string(),
        );
    }
    let raw = std::fs::read_to_string(&path).map_err(|_| format!("cannot read {}", path))?;
    let certify = signature.is_some();
    if certify
        && (lf_mode
            || path.ends_with(".lf")
            || witness
            || show_anf
            || raw.trim_start().starts_with("CLANK1 "))
    {
        return Err("--certify requires relational queries without diagnostic flags".to_string());
    }
    if lf_mode || path.ends_with(".lf") {
        if show_anf || witness {
            return Err("--anf and --witness require relational source".to_string());
        }
        return lf::run(&raw, budget);
    }
    if raw.trim_start().starts_with("CLANK1 ") {
        for line in raw.lines() {
            if !line.is_empty() {
                println!("{}", tape::evaluate(line));
            }
        }
        return Ok(());
    }
    let mut pool = number::Pool::new();
    let mut program = frontend::parse(&raw, &mut pool)?;
    if show_anf {
        anf::dump(&program, &pool);
        return Ok(());
    }
    let library = frontend::parse(prelude::SOURCE, &mut pool)?;
    for mut clause in library.clauses {
        clause.line = 0;
        program.clauses.push(clause);
    }
    if program.queries.is_empty() {
        return Err("source has no query".to_string());
    }
    let mut certificates = String::new();
    for q in &program.queries {
        if certify && q.all {
            return Err("--certify expects a single answer per query".to_string());
        }
        let answer = solver::solve(&program, q, &mut pool, witness, certify, budget)?;
        if certify {
            certificates.push_str(&answer);
        } else {
            print!("{}", answer);
        }
    }
    if let Some(path) = signature {
        let sig = std::fs::read_to_string(&path).map_err(|_| format!("cannot read {}", path))?;
        lf::certify(&sig, &certificates, budget)?;
        print!("{}", certificates);
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("clank: {}", e);
        std::process::exit(2);
    }
}
