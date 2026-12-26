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
        .map(|i| format!("spare{i} : nat = {i}\n"))
        .collect();
    println!("entry,fresh_ns,imports_ns,statement_ns");
    for (name, body, proof) in [
        ("binding", "%synth goal : nat", "goal = lib::result"),
        (
            "query",
            "p : nat -> type\nrule : p lib::result\n%query p _",
            "%check rule : p 7",
        ),
        (
            "dependent",
            "%synth g : nat\np : nat -> type\nrule : p g\n%query p _",
            "g = lib::result\n%check rule : p 7",
        ),
    ] {
        let source = format!("%import lib\n{prefix}{body}");
        let modules = Modules::resolve("main", &source, |file| match file {
            "lib" => Ok("%import base\nresult = base::v".into()),
            "base" => Ok(format!("{prefix}v = add 3 4")),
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

#[test]
#[ignore = "compare clean and incremental import resolution and graph replay"]
fn revision_cost() {
    let big: String = (0..1000)
        .map(|i| format!("d{i} : nat = add 1 {i}\n"))
        .collect();
    println!("edit,full_ns,revision_ns");
    let early = "%import small\n%import big";
    let late = "%import big\n%import small";
    let same = "result = add base::n 1";
    let change = "result = add base::n 2";
    let grow = "x = add base::n 2\nresult = mul x 3";
    for (label, old, imports, base, small) in [
        ("unchanged", late, late, 1, same),
        ("late", late, late, 1, change),
        ("early", early, early, 1, change),
        ("insert", early, early, 1, grow),
        ("reorder", late, early, 1, same),
        ("private", late, late, 2, same),
    ] {
        let source = format!("{imports}\n%synth use : nat");
        let files = |prior: &Modules, entry: &str, n, body: &str| {
            prior
                .revision("main", entry, |name| {
                    Ok(match name {
                        "base" => format!("n = {n}"),
                        "big" => format!("%import base\n{big}answer = base::n"),
                        "small" => format!("%import base\n{body}"),
                        _ => unreachable!(),
                    })
                })
                .unwrap()
        };
        let prior = files(
            &Modules::default(),
            &format!("{old}\n%synth use : nat"),
            1,
            same,
        );
        let checked = prior.checked(1_000_000).unwrap();
        let next = files(&prior, &source, base, small);
        let graph = next
            .checked(1_000_000)
            .unwrap()
            .compile_proof(&source, "use = small::result")
            .unwrap();
        let mut costs = [[0; 9]; 2];
        for i in 0..9 {
            for j in [i % 2, (i + 1) % 2] {
                let start = Instant::now();
                for _ in 0..15 {
                    let result = if j == 0 {
                        let cold = files(&Modules::default(), &source, base, small);
                        replay(&cold, &source, &graph, 1_000_000)
                    } else {
                        let warm = files(&prior, &source, base, small);
                        checked.recheck(&warm).unwrap().replay(&source, &graph)
                    };
                    assert_eq!(result, Ok(1));
                }
                costs[j][i] = start.elapsed().as_nanos() / 15;
            }
        }
        for row in &mut costs {
            row.sort_unstable();
        }
        println!("{label},{},{}", costs[0][4], costs[1][4]);
    }
}
