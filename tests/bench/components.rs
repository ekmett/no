//! Send original discovery occurrences and public local rows to the
//! independent replay of the checked source. No search choices in Lean.
use super::*;
use crate::{air, json::quote};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

fn sites(g: &Graph<'_>) -> Vec<Vec<usize>> {
    g.factors
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let mut item = vec![f.scope, f.declared];
            item.push(match f.relation {
                Relation::Domain(Sort::Nat, _) => 0,
                Relation::Between(_) => 1,
                Relation::Equal(_) => 2,
                Relation::Different(Sort::Nat, _) => 3,
                Relation::Less(Sort::Nat, _) => 4,
                Relation::AtMost(_) => 5,
                Relation::Define(eq) => {
                    assert!(matches!(eq.sort, Sort::Nat));
                    assert!(matches!(g.wires[eq.ports[2]].source, Source::Result(k) if k == i));
                    match eq.op {
                        Op::Add => 6,
                        Op::Mul => 7,
                        Op::Sub => panic!("expected natural addition or multiplication"),
                    }
                }
                _ => panic!("expected natural factor"),
            });
            item.extend_from_slice(f.relation.ports());
            item
        })
        .collect()
}

fn capture(text: &str, argument: usize, buffer: &mut String) -> Result<(), String> {
    let mut kernel = Kernel::new(1_000_000);
    let mut parser = discovery::parser(text)?;
    parser.run(&mut kernel, false)?;
    let query = &parser.program.queries[0];
    let Term::Call(name, _) = &query.nodes[query.root] else {
        unreachable!()
    };
    let g = Graph::lower(&parser.program, query, 100_000)?;
    let mut pool = kernel.pool().clone();
    let plan = air::compile(
        &parser.program,
        &mut pool,
        16,
        air::Mode::Statement,
        100_000,
    )?;
    let wire = g.boundary[argument];
    let ids = g.partition(wire)?;
    let factors = sites(&g);
    let links: Vec<_> = g.wires.iter().map(|w| &w.incident).collect();
    let variables: Vec<_> = (0..g.wires.len())
        .filter(|&i| !matches!(g.wires[i].source, Source::Constant(_)))
        .collect();
    let local: Vec<Vec<_>> = ids
        .iter()
        .map(|part| {
            variables
                .iter()
                .copied()
                .filter(|&i| {
                    i != wire
                        && part
                            .iter()
                            .any(|&j| g.factors[j].relation.ports().contains(&i))
                })
                .collect()
        })
        .collect();
    let header = format!(
        r#"{{"source":{},"plan":{},"family":{},"index":{},"boundary":{:?},"sites":{:?},"links":{:?},"wire":{},"ids":{:?}"#,
        quote(text),
        quote(&plan),
        quote(name),
        argument,
        g.boundary,
        factors,
        links,
        wire,
        ids
    );
    let mut budget = 1_000_000;
    let mut solver = g.separator(&mut pool, 16, argument, &mut budget)?;
    let mut rows = Vec::new();
    let stat = solver.enumerate(&[], true, &mut budget, |_, cells| {
        let full = unpack(cells);
        let values: Vec<_> = variables.iter().map(|&i| full[i]).collect();
        let columns: Vec<Vec<_>> = local
            .iter()
            .map(|part| part.iter().map(|&i| [i, full[i]]).collect())
            .collect();
        rows.push(format!(
            r#"{{"key":{},"data":{values:?},"columns":{columns:?}}}"#,
            full[wire]
        ));
    })?;
    assert!(stat.witnesses > 1);
    writeln!(buffer, r#"{header},"rows":[{}]}}"#, rows.join(",")).unwrap();
    Ok(())
}

#[test]
#[ignore = "requires Lean component replay"]
fn public_children() -> Result<(), String> {
    let mut buffer = String::new();
    capture(include_str!("../../examples/overlap.no"), 1, &mut buffer)?;
    let source = "pair : nat -> nat -> nat -> type = s t x =>
      lt s 4 & lt t 4 & lt x 4 & not (ne (add s t) 3).
      %query pair (X+Y) (J+(K*2)) X.";
    for arg in [0, 1] {
        capture(source, arg, &mut buffer)?;
    }
    // These bounds refer to different binders before the query aliases them.
    // Keep both occurrences of the strict comparison and one repeated port.
    capture(
        "more : nat -> nat -> nat -> nat -> type = s t x y =>
          not (lt x 0) & not (lt 3 y) & lt s 4 & lt s 4 & lt t 4 & not (ne (add s t) 3).
          %query more (X+X) (J+K) X X.",
        1,
        &mut buffer,
    )?;
    let mut child = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--run",
            "ComponentReplayCases.lean",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(buffer.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
    Ok(())
}
