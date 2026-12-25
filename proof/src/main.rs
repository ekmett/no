//! Optional comparison commands. File access belongs to the driver.
use no_proof::{
    comparison::{Input, Scheme},
    Plan,
};
use std::{
    fs,
    io::{self, Read},
};

fn run(command: &str, source: &str, output: &str) -> Result<(), String> {
    let ioerr = |e: io::Error| e.to_string();
    let text = fs::read_to_string(source).map_err(ioerr)?;
    if command == "replay-air" {
        println!(
            "{}",
            Plan::parse(&text)?.replay(&fs::read_to_string(output).map_err(ioerr)?, None)?
        );
        return Ok(());
    }
    let (action, family) = command.split_once('-').unwrap_or((command, "sudoku"));
    let scheme = match family {
        "sudoku" if command == action => Scheme::Sudoku,
        "air" => Scheme::Arithmetic,
        "tiles" => Scheme::Tiles,
        "term" => Scheme::Term,
        "search" => Scheme::Search,
        "unique" => Scheme::Unique,
        _ => return Err("unknown command (see no-proof --help)".into()),
    };
    let mut witness = String::new();
    let input = match action {
        "prove" => {
            io::stdin().read_to_string(&mut witness).map_err(ioerr)?;
            Input::Witness(&witness)
        }
        "verify" => Input::Proof(fs::read(output).map_err(ioerr)?),
        _ => return Err("unknown command (see no-proof --help)".into()),
    };
    let result = scheme.check(&text, input)?;
    if action == "prove" {
        fs::write(output, result.proof).map_err(ioerr)?;
    }
    if let Some(term) = result.term {
        eprintln!("{}", result.report);
        println!("{term}");
    } else {
        println!("{}", result.report);
    }
    Ok(())
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") {
        println!("no-proof replay-air PLAN RECORD");
        println!("no-proof prove-tiles|verify-tiles PLAN BUNDLE");
        println!("no-proof prove-air|verify-air PLAN PROOF");
        println!("no-proof prove-term|verify-term PLAN PROOF");
        println!("no-proof prove-search|verify-search PLAN PROOF");
        println!("no-proof prove|verify|prove-unique|verify-unique CLUES PROOF");
        println!(
            "Proving reads the witness on stdin. NO_JOBS selects 1 to 64 replay or tile workers."
        );
        return;
    }
    if args.len() != 4 {
        eprintln!("usage: no-proof COMMAND STATEMENT FILE (see --help)");
        std::process::exit(2);
    }
    if let Err(e) = run(&args[1], &args[2], &args[3]) {
        eprintln!("rejected: {e}");
        std::process::exit(1);
    }
}
