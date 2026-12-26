//! Compare two complete solves on one signature. The unchecked path is a
//! diagnostic control. Neither path may answer a different question.
use super::*;
use std::time::Instant;

fn measure(name: &str, source: &str, expected: &str) -> Result<(), String> {
    let mut k = lf::Kernel::new(DEFAULT_STEPS);
    let mut parser = discovery::parser(source)?;
    lf_parse::Modules::load(name, source)?.prepare(&mut parser, &mut k)?;
    parser.run(&mut k, true)?;
    let (mut program, _, _) = parser.into_program();
    let mut library = lf_parse::Parser::prelude(prelude::SOURCE, &mut k)?;
    for clause in &mut library.clauses {
        clause.line = 0;
    }
    program.clauses.append(&mut library.clauses);
    jit::specialize(&mut program, &mut k, false)?;
    let [q] = program.queries.as_slice() else {
        return Err("expected one query".into());
    };
    assert!(q.typed(&k));
    let mut times = [[0; 11]; 2];
    for i in 0..13 {
        for j in [i % 2, (i + 1) % 2] {
            let mut pool = k.pool().clone();
            let mut budget = DEFAULT_STEPS;
            let output = if j == 0 {
                solver::Output::Search(&mut k)
            } else {
                solver::Output::Checked(&mut k)
            };
            let now = Instant::now();
            let answer = solver::solve(&program, q, &mut pool, false, output, &mut budget)?;
            let elapsed = now.elapsed().as_nanos();
            assert_eq!(answer, expected, "{name}");
            if i >= 2 {
                times[j][i - 2] = elapsed;
            }
        }
    }
    for row in &mut times {
        row.sort_unstable();
    }
    println!("{name},{},{}", times[0][5], times[1][5]);
    Ok(())
}

#[test]
#[ignore = "median search and checked answer cost on the same typed queries"]
fn solve_cost() -> Result<(), String> {
    println!("case,search_ns,checked_ns");
    let rows = [
        "987654321",
        "246173985",
        "351928746",
        "128537694",
        "634892157",
        "795461832",
        "519286473",
        "472319568",
        "863745219",
    ];
    let digits = |row: &str| row.chars().map(|d| d.to_string()).collect::<Vec<_>>();
    let scalar = digits(&rows.concat()).join(" ");
    let grid = rows
        .map(|row| format!("[{}]", digits(row).join(", ")))
        .join(", ");
    measure(
        "scalar17",
        &read("examples/sudoku.no")?,
        &format!("puzzle {scalar}\n"),
    )?;
    measure(
        "list17",
        &read("examples/list-sudoku.no")?,
        &format!("sudoku [{grid}]\n"),
    )?;

    let items = ["z", "(s z)", "(s (s z))", "(s (s (s z)))"];
    let list = |order: [usize; 4]| {
        order
            .into_iter()
            .cycle()
            .take(32)
            .fold("nil".to_owned(), |xs, i| {
                format!("(cons {} {xs})", items[i])
            })
    };
    let xs = list([3, 2, 1, 0]);
    let ys = list([0, 1, 2, 3]);
    let sig = read("benchmarks/lists.no")?;
    measure(
        "reverse32",
        &format!("{sig}\n%query rev {xs} _\n"),
        &format!("rev {xs} {ys}\n"),
    )
}
