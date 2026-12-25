// The file snapshot is fixed. Measure one complete graph replay at each
// possible boundary, including any copying required by its public API.
use super::Modules;
use crate::lf_parse::replay;
use std::time::Instant;

fn median(mut operation: impl FnMut() -> usize, count: usize) -> u128 {
    let n = operation();
    let mut samples = [0; 9];
    for sample in &mut samples {
        let start = Instant::now();
        for _ in 0..count {
            assert_eq!(std::hint::black_box(operation()), n);
        }
        *sample = start.elapsed().as_nanos() / count as u128;
    }
    samples.sort_unstable();
    samples[4]
}

#[test]
#[ignore = "time a checked import graph, entry prefix and residual evidence"]
fn statement_cost() {
    let prefix: String = (0..500)
        .map(|i| format!("spare{i} : nat = {i}. "))
        .collect();
    println!("entry,fresh_ns,imports_ns,statement_ns");
    for (name, body, proof) in [
        ("binding", "%synth goal : nat.", "goal = Lib::result."),
        (
            "query",
            "p : nat -> type. rule : p Lib::result. %query p _.",
            "%check rule : p 7.",
        ),
        (
            "dependent",
            "%synth g : nat. p : nat -> type. rule : p g. %query p _.",
            "g = Lib::result. %check rule : p 7.",
        ),
    ] {
        let source = format!("%import Lib. {prefix}{body}");
        let modules = Modules::resolve("Main", &source, |file| match file {
            "Lib" => Ok("%import Base. result = Base::v.".into()),
            "Base" => Ok(format!("{prefix} v = add 3 4.")),
            _ => unreachable!(),
        })
        .unwrap();
        let imports = modules.checked(1_000_000).unwrap();
        let mut entry = imports.clone().statement(&source).unwrap();
        let graph = entry.compile_proof(proof).unwrap();
        let fresh = median(|| replay(&modules, &source, &graph, 1_000_000).unwrap(), 15);
        let shared = median(|| imports.clone().replay(&source, &graph).unwrap(), 30);
        let cached = median(|| entry.replay(&graph).unwrap(), 1000);
        println!("{name},{fresh},{shared},{cached}");
    }
}
