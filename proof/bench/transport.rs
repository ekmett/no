//! Opt-in cost comparison. Hold the current opening fixed while the
//! checked predecessor varies. Every timed result has an independent check.
use super::{Changes, Field, Layout, Plan, Tape};
use crate::{verify_fri, Producer};
use std::{fmt::Write, time::Instant};

const CASES: [&str; 7] = ["direct", "same", "first", "last", "sum", "product", "dense"];
const REPS: usize = 15;
const NONCE: [u8; 32] = [41; 32];

fn input(case: &str, n: usize) -> String {
    let mut line = String::from("$boundary");
    for i in 0..n {
        line.push_str(match case {
            "sum" => " 8 8",      // same sum, changed product
            "product" => " 0 12", // changed sum, same product and square
            "first" if i == 0 => " 2 3",
            "last" if i + 1 == n => " 2 3",
            "dense" => " 2 3",
            _ => " 7 9",
        });
    }
    line
}

fn measure(n: usize, full: bool) -> Result<(), String> {
    // s = x + y, p = s*y, r = p*p, t = r+p. Repeat the first
    // product as an obligation, sharing the sum and both factors.
    let mut source = String::from("NO-NAT-1 256\n");
    for j in 0..n {
        let [x, y, s, p, r, t] = std::array::from_fn(|i| 6 * j + i);
        writeln!(
            source,
            "v\nv\nv\nv\nv\nv\nadd {x} {y} {s}\nmul {s} {y} {p}\n\
            mul {p} {p} {r}\nadd {r} {p} {t}\nmul {s} {y} {p}\nle {x} {y}"
        )
        .unwrap();
    }
    let plan = Plan::parse(&source)?;
    let tape = Tape::compile(&plan)?;
    let records = CASES.map(|case| input(case, n));
    let target = &records[0];
    let pin = plan.record(target)?.root(&NONCE);
    let f = Field::select(&pin)?;
    let z = f.project(&[3]);
    let checked = records.each_ref().map(|s| {
        Tape::compile(&plan)
            .unwrap()
            .decode_boundary(s)
            .unwrap()
            .into_tape(None)
            .1
    });
    let current = &checked[0];
    for layout in [Layout::Expanded, Layout::Residual] {
        let table = f.trace_table(tape.rows(layout, &f, current)?, 0)?;
        let seeds = || f.reverse_lagrange(table.0[0].len(), table.1, z);
        let expected = tape.open(layout, &f, current, seeds())?;
        let reference = if full {
            let p =
                plan.record(target)?
                    .prove_with_layout(pin, &NONCE, layout, Producer::Horner)?;
            verify_fri(
                pin,
                &p.statement,
                &p.proof,
                Some((plan.record(target)?, &NONCE)),
            )?;
            Some(p)
        } else {
            None
        };
        let mut times = [[0u128; REPS]; CASES.len()];
        let mut cuts = [(0, 0); CASES.len()];
        for r in 0..=REPS {
            for p in 0..CASES.len() {
                let j = (r + p) % CASES.len();
                let elapsed = if let Some(reference) = &reference {
                    let start = Instant::now();
                    let now = plan.record(target)?;
                    let proof = if j == 0 {
                        now.prove_with_layout(pin, &NONCE, layout, Producer::Tape { stats: true })?
                    } else {
                        now.prove_from(pin, &NONCE, layout, plan.record(&records[j])?)?
                    };
                    let took = start.elapsed();
                    assert_eq!(proof.statement, reference.statement);
                    assert_eq!(proof.proof, reference.proof);
                    took
                } else {
                    let mut changes = Changes::new(checked[j].clone());
                    let start = Instant::now();
                    let (actual, result) = if j == 0 {
                        let actual = f.trace_table(tape.rows(layout, &f, current)?, 0)?;
                        (actual, tape.open(layout, &f, current, seeds())?)
                    } else {
                        let actual = f.trace_table(changes.rows(&tape, layout, &f, current)?, 0)?;
                        cuts[j] = (changes.count(), changes.bytes());
                        (actual, changes.open(&tape, layout, &f, current, seeds())?)
                    };
                    let took = start.elapsed();
                    assert_eq!(actual, table);
                    assert_eq!(result, expected);
                    took
                };
                if r > 0 {
                    times[j][r - 1] = elapsed.as_nanos();
                }
            }
        }
        for (j, case) in CASES.iter().enumerate() {
            times[j].sort_unstable();
            let ns = times[j][REPS / 2];
            let (count, bytes) = cuts[j];
            if full {
                println!("proof,{n},{layout:?},{case},{ns},,");
            } else {
                println!("tape,{n},{layout:?},{case},{ns},{count},{bytes}");
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "measure trace, opening and complete proof costs in release mode"]
fn transport_cost() -> Result<(), String> {
    println!("work,groups,layout,predecessor,median_ns,products,retained_bytes");
    measure(512, false)?;
    measure(16, true)
}
