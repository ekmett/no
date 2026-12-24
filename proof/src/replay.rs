//! Public, full-data replay at a characteristic selected after the record.
mod record;
fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") {
        println!("no-replay PLAN RECORD\nCheck all recorded revisions and their late-prime projection. NO_JOBS sets the worker cap.");
        return;
    }
    if args.len() != 3 {
        eprintln!("usage: no-replay PLAN RECORD");
        std::process::exit(2)
    }
    if let Err(e) = record::run(&args[1], &args[2]) {
        eprintln!("rejected: {e}");
        std::process::exit(1)
    }
}
