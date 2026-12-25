//! Send original discovery occurrences and public local rows to the
//! independent replay of the checked source. No search choices in Lean.
use super::*;
use crate::json::quote;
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

fn capture(
    text: &str,
    arguments: &[usize],
    cases: &[Vec<(usize, &str)>],
    buffer: &mut String,
) -> Result<(), String> {
    let mut kernel = Kernel::new(1_000_000);
    let mut parser = discovery::parser(text)?;
    parser.run(&mut kernel, false)?;
    let query = &parser.program.queries[0];
    let Term::Call(name, _) = &query.nodes[query.root] else {
        unreachable!()
    };
    let g = Graph::lower(&parser.program, query, 100_000)?;
    let plan = g.checked_statement(kernel.pool(), 16)?;
    let links: Vec<_> = g.wires.iter().map(|w| &w.incident).collect();
    let header = format!(
        r#"{{"source":{},"plan":{},"family":{},"boundary":{:?},"sites":{:?},"links":{:?}"#,
        quote(text),
        quote(&plan),
        quote(name),
        g.boundary,
        sites(&g),
        links
    );
    for &argument in arguments {
        let mut pool = kernel.pool().clone();
        cut(&g, &mut pool, &header, argument, cases, buffer)?;
    }
    Ok(())
}

fn cut(
    g: &Graph<'_>,
    pool: &mut Pool,
    header: &str,
    argument: usize,
    cases: &[Vec<(usize, &str)>],
    buffer: &mut String,
) -> Result<(), String> {
    const LIMIT: usize = 1_000_000;
    let wire = g.boundary[argument];
    let mut budget = LIMIT;
    let mut solver = if cases.is_empty() {
        g.separator(pool, 16, argument, &mut budget)?
    } else {
        g.automatic(pool, 16, cases, &mut budget)?
    };
    assert_eq!(solver.wire(), Some(wire));
    let cuts::Plan::Cut(join) = &solver.method else {
        return Err("component replay requires a single-wire cut".into());
    };
    let mut shared: Vec<_> = join.required.keys().copied().collect();
    shared.sort_unstable();
    assert_eq!(shared.is_empty(), cases.is_empty());
    let ids = g.partition_under(wire, |i| shared.contains(&i))?;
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
                        && !shared.contains(&i)
                        && part
                            .iter()
                            .any(|&j| g.factors[j].relation.ports().contains(&i))
                })
                .collect()
        })
        .collect();
    let empty = [Vec::new()];
    let revisions = if cases.is_empty() { &empty } else { cases };
    // The shared setup is charged to both runs. Never reset the
    // allowance across revisions. An empty batch is itself observable.
    let mut run = |cold| {
        let mut remaining = budget;
        let mut batches = Vec::new();
        let mut reused = false;
        for bindings in revisions {
            let mut group = Vec::new();
            let stat = solver.enumerate(bindings, cold, &mut remaining, |_, cells| {
                group.push(unpack(cells))
            })?;
            assert!(stat.components >= 2);
            assert_eq!(stat.witnesses, group.len());
            reused |= stat.work.reuses > 0 || stat.hits > 0;
            batches.push(group);
        }
        if !shared.is_empty() {
            assert_eq!(reused, !cold);
            println!("cut={wire} cold={cold} steps={}", LIMIT - remaining);
        }
        Ok::<_, String>(batches)
    };
    let warm = run(false)?;
    assert_eq!(warm, run(true)?);

    let mut rows = Vec::new();
    for (bindings, group) in revisions.iter().zip(warm) {
        let pins: Vec<_> = bindings
            .iter()
            .map(|&(i, n)| [g.boundary[i], n.parse::<usize>().unwrap()])
            .collect();
        for full in group {
            let values: Vec<_> = variables.iter().map(|&i| full[i]).collect();
            let columns: Vec<Vec<_>> = local
                .iter()
                .map(|part| part.iter().map(|&i| [i, full[i]]).collect())
                .collect();
            rows.push(format!(
                r#"{{"key":{},"pins":{pins:?},"data":{values:?},"columns":{columns:?}}}"#,
                full[wire]
            ));
        }
    }
    assert!(rows.len() > 1);
    if !shared.is_empty() {
        // A later unpinned request must no longer use the prepared split.
        let fallback = solver.enumerate(&[], false, &mut budget, |_, _| {})?;
        assert_eq!(fallback.components, 0);
        assert!(fallback.witnesses > 0);
    }
    writeln!(
        buffer,
        r#"{header},"index":{argument},"wire":{wire},"ids":{ids:?},"shared":{shared:?},"rows":[{}]}}"#,
        rows.join(",")
    ).unwrap();
    Ok(())
}

#[test]
#[ignore = "requires Lean component replay"]
fn public_children() -> Result<(), String> {
    let mut buffer = String::new();
    capture(
        include_str!("../../examples/overlap.no"),
        &[1],
        &[],
        &mut buffer,
    )?;
    let source = "pair : nat -> nat -> nat -> type = s t x =>
      lt s 4 & lt t 4 & lt x 4 & not (ne (add s t) 3).
      %query pair (X+Y) (J+(K*2)) X.";
    capture(source, &[0, 1], &[], &mut buffer)?;
    // These bounds refer to different binders before the query aliases them.
    // Keep both occurrences of the strict comparison and one repeated port.
    capture(
        "more : nat -> nat -> nat -> nat -> type = s t x y =>
          not (lt x 0) & not (lt 3 y) & lt s 4 & lt s 4 & lt t 4 & not (ne (add s t) 3).
          %query more (X+X) (J+K) X X.",
        &[1],
        &[],
        &mut buffer,
    )?;
    // The two sums meet through both S and H. Every revision supplies H
    // through one of its two argument positions.
    let cases =
        [(1, "1"), (2, "2"), (1, "3"), (2, "4"), (1, "0"), (1, "4")].map(|binding| vec![binding]);
    capture(
        "paired : nat -> nat -> nat -> nat -> nat -> nat -> nat -> type =
           s h k a b u v =>
             lt h 6 & lt k 6 & lt a 4 & lt b 4 & lt u 4 & lt v 4 &
             lt a h & lt u k & ne h 5 & ne s h &
             not (ne (add a b) s) & not (ne (add u v) s) & not (ne s 3).
         %query paired _ P P _ _ _ _.",
        &[0],
        &cases,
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
