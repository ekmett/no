//! Check supplied LF evidence using the same replay entry point as `no`.
use no_core::replay_cli;

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() == 1 && matches!(args[0].as_str(), "--help" | "-h") {
        println!("usage: no-check {}", replay_cli::USAGE);
        return;
    }
    if let Err(e) = replay_cli::run(args) {
        eprintln!("no-check: {}", e);
        std::process::exit(2);
    }
}
