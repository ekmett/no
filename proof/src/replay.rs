//! Public, full-data replay at a characteristic selected after the record.
mod record;
fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") {
        println!("no-replay [--audit-padding ROWS] PLAN RECORD\nCheck all recorded revisions and their late-prime projection. NO_JOBS sets the worker cap.");
        return;
    }
    let (offset, padding) = if args.len() == 5 && args[1] == "--audit-padding" {
        let Ok(rows) = args[2].parse::<usize>() else {
            eprintln!("expected nonnegative row count");
            std::process::exit(2);
        };
        (3, Some(rows))
    } else {
        (1, None)
    };
    if args.len() != offset + 2 {
        eprintln!("usage: no-replay [--audit-padding ROWS] PLAN RECORD");
        std::process::exit(2)
    }
    if let Err(e) = record::run(&args[offset], &args[offset + 1], padding) {
        eprintln!("rejected: {e}");
        std::process::exit(1)
    }
}
