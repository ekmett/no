//! Replay supplied LF evidence. This crate does not compile the solver,
//! proof search, JIT, language server or proof backend.

macro_rules! discovery_module {
    ($name:ident, $path:literal) => {};
}

// Shared modules expose additional operations to the full frontend.
// Keep dead-code checking active for verifier-specific code.
#[allow(dead_code)]
mod anf;
mod contra;
#[allow(dead_code)]
mod elab;
#[allow(dead_code)]
mod frontend;
#[allow(dead_code)]
mod lf;
#[allow(dead_code)]
mod lf_parse;
#[allow(dead_code)]
mod nat;
#[allow(dead_code)]
mod number;
mod replay_cli;
#[allow(dead_code)]
mod usage;

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() == 1 && matches!(args[0].as_str(), "--help" | "-h") {
        println!("usage: no-lf {}", replay_cli::USAGE);
        return;
    }
    if let Err(e) = replay_cli::run(args) {
        eprintln!("no-lf: {}", e);
        std::process::exit(2);
    }
}
