//! Compare schedules on a single immutable bounded query. Discovery and
//! scheduling must preserve the multiset in original witness coordinates.
use super::*;
use crate::solver::snapshots;
use crate::{discovery, frontend::builtin, lf::Kernel};
use std::time::Instant;

use crate::scalar::cuts::cuts;
// Count exact support in one abstract domain without walking the span.
// A non-machine-size range remains unknown. This count estimates work
// only and never proves an exclusion.
fn width(p: &mut Pool, c: &Cover) -> Option<usize> {
    let mut n = 0usize;
    for &run in &c.runs {
        if run.empty(p) {
            continue;
        }
        let len = run.width(p)?;
        let rest = c.mask.rotate_right(p.residue64(run.0)) & ((1u64 << (len % 64)) - 1);
        n =
            n.checked_add((len / 64) * c.mask.count_ones() as usize + rest.count_ones() as usize)?;
    }
    Some(n)
}

// One whole-graph pass supplies estimates for every candidate. Replay
// the deductions before using any bound as an extra constraint in DFS.
fn close(
    graph: &Graph<'_>,
    p: &mut Pool,
    bits: usize,
    budget: &mut usize,
    work: &mut Work,
) -> Result<Vec<Cover>, String> {
    let mut max = one();
    for _ in 0..bits {
        let x = max;
        p.add(&mut max, x)
    }
    p.sub(&mut max, one());
    let mut checked = graph
        .wires
        .iter()
        .map(|w| {
            Cover::interval(
                p,
                match w.source {
                    Source::Constant(k) => Span(k, k),
                    _ => Span(zero(), max),
                },
            )
        })
        .collect::<Vec<_>>();
    let mut derivation = Derivation {
        state: checked.clone(),
        pending: vec![false; graph.factors.len()],
        work,
    };
    let trace = derivation.derive(
        graph,
        p,
        None,
        &(0..graph.factors.len()).collect::<Vec<_>>(),
        false,
        budget,
    )?;
    for (i, _) in trace.steps {
        work.deductions += 1;
        step(graph.factors[i].relation, p, &mut checked, budget)?;
    }
    Ok(checked)
}

#[derive(Clone, Copy, Debug)]
enum Policy {
    Direct,
    Closure,
    Balance,
    Width,
    Pairs,
    Reuse,
    Fixed(Id),
}

#[derive(Default)]
struct Report {
    selected: Option<Id>,
    estimate: Option<usize>,
    fallback: bool,
    work: Work,
    interval: usize,
    survivors: usize,
    searches: usize,
    steps: usize,
    snapshots: snapshots::Traffic,
    plan_ns: u128,
    total_ns: u128,
}

fn direct(
    graph: &Graph<'_>,
    p: &mut Pool,
    bits: usize,
    closure: Option<&[Cover]>,
    fuel: &mut usize,
    rows: &mut Vec<Vec<Word>>,
) -> Result<(), String> {
    let mut query = graph.query();
    if let Some(domains) = closure {
        if domains
            .iter()
            .any(|d| d.hull.empty(p) || d.mask == 0 || d.runs.is_empty())
        {
            return Ok(());
        }
        for i in graph.choices() {
            let Span(lo, hi) = domains[i].hull;
            let at = query.nodes.len();
            query.nodes.push(Term::Num(lo));
            query.nodes.push(Term::Num(hi));
            query.setup.push(at + 2);
            query
                .nodes
                .push(Term::Call(builtin::BETWEEN.into(), vec![at, at + 1, i]));
        }
    }
    graph.complete(p, bits, &query, fuel, |_, cells| rows.push(cells.to_vec()))?;
    Ok(())
}

fn run(
    graph: &Graph<'_>,
    pool: &Pool,
    bits: usize,
    policy: Policy,
) -> Result<(Report, Vec<Vec<String>>), String> {
    let p = &mut pool.clone();
    let mut report = Report::default();
    let mut rows = Vec::new();
    let mut budget = 1_000_000;
    snapshots::TOTAL.with(|cell| cell.take());
    let start = Instant::now();
    let mut closure = None;
    let mut nominees = Vec::new();
    if matches!(policy, Policy::Balance | Policy::Width | Policy::Pairs) {
        spend(&mut budget, graph.wires.len() + graph.factors.len())?;
        nominees = cuts(graph);
        report.fallback = nominees.is_empty();
    }
    if matches!(policy, Policy::Closure)
        || !nominees.is_empty() && matches!(policy, Policy::Width | Policy::Pairs)
    {
        // Limit cyclic propagation to a graph-sized number of full passes.
        // A suspended projection means we fall back, with its work charged.
        let residual = budget;
        let cap = budget.min((graph.wires.len() + graph.factors.len()).saturating_pow(2));
        let mut fuel = cap;
        closure = close(graph, p, bits, &mut fuel, &mut report.work).ok();
        budget = residual - (cap - fuel);
        report.fallback = closure.is_none();
    }
    report.selected = match policy {
        Policy::Direct | Policy::Closure | Policy::Reuse => None,
        Policy::Fixed(i) => Some(i),
        Policy::Balance => nominees
            .iter()
            .min_by_key(|c| (c.largest, c.pairs, c.wire))
            .map(|c| c.wire),
        Policy::Width | Policy::Pairs => {
            let best = nominees
                .iter()
                .filter_map(|c| {
                    let estimate = width(p, &closure.as_ref()?[c.wire])?;
                    if estimate > budget {
                        return None;
                    }
                    let score = match policy {
                        Policy::Pairs => c.pairs.saturating_mul(estimate as u128),
                        _ => estimate as u128,
                    };
                    Some((score, c.largest, c.wire, estimate, c.total))
                })
                .min();
            if let Some((score, _, wire, estimate, total)) = best {
                report.estimate = Some(estimate);
                // Count ordered pairs retained inside each child, once
                // per boundary value. Splitting must eliminate some work.
                if matches!(policy, Policy::Pairs) && score >= (total as u128).pow(2) {
                    None
                } else {
                    Some(wire)
                }
            } else {
                report.fallback = true;
                None
            }
        }
    };
    report.plan_ns = start.elapsed().as_nanos();
    if matches!(policy, Policy::Reuse) || report.selected.is_some() {
        let mark = p.mark();
        let mut plan = if let Some(i) = report.selected {
            graph.separator_at(p, bits, i, &mut budget)?
        } else {
            graph.automatic(p, bits, std::iter::empty(), &mut budget)?
        };
        report.selected = plan.wire();
        report.plan_ns = start.elapsed().as_nanos();
        let result = plan.enumerate(&[], true, &mut budget, |_, cells| rows.push(cells.to_vec()));
        drop(plan);
        if let Ok(counts) = result {
            report.interval = counts.interval;
            report.survivors = counts.exclusions;
            report.searches = counts.searches;
            report.work.reads += counts.work.reads;
            report.work.visits += counts.work.visits;
        } else {
            if matches!(policy, Policy::Reuse) {
                return Err(result.err().unwrap());
            }
            p.rewind(mark);
            rows.clear();
            report.fallback = true;
            direct(graph, p, bits, None, &mut budget, &mut rows)?;
        }
    } else {
        direct(
            graph,
            p,
            bits,
            if matches!(policy, Policy::Closure) {
                closure.as_deref()
            } else {
                None
            },
            &mut budget,
            &mut rows,
        )?;
    }
    report.total_ns = start.elapsed().as_nanos();
    report.steps = 1_000_000 - budget;
    report.snapshots = snapshots::TOTAL.with(|cell| cell.take());
    let mut canonical = rows
        .iter()
        .map(|row| row.iter().map(|&x| p.show(x)).collect())
        .collect::<Vec<Vec<_>>>();
    canonical.sort_unstable();
    Ok((report, canonical))
}

// Vary the shape and size of each relation across the two halves.
// The ranking rules see only the graph, never the family or test set.
fn examples(held: bool) -> Vec<(String, usize, String)> {
    let mut out = Vec::new();
    let mut add = |name: String, goals: Vec<String>, ports: &str, bits: usize| {
        let args = ports
            .split_whitespace()
            .map(|_| "_")
            .collect::<Vec<_>>()
            .join(" ");
        out.push((
            name,
            bits,
            format!(
                "%rule r : {} -> target {ports}. %query target {args}.",
                goals.join(" -> ")
            ),
        ));
    };
    let shapes = if held {
        [(8, 3, 5), (9, 7, 4), (5, 3, 17)]
    } else {
        [(4, 4, 8), (5, 2, 4), (6, 4, 3)]
    };
    for (tiles, width, pitch) in shapes {
        for (k, holes) in [(0, false), (1, true), (pitch - 1, false), (pitch + 1, true)] {
            let mut goals = vec![
                format!("between 0 {} I", tiles - 1),
                format!("between 0 {} J", tiles - 1),
                format!("between 0 {} U", width - 1),
                format!("between 0 {} V", width - 1),
                format!("between 0 {} W", width - 1),
                format!("V+W={}", width - 1),
                format!("S={pitch}*I+U"),
                format!("S=J*{pitch}+W+{k}"),
            ];
            if holes {
                goals.extend(["I != 2".into(), "J != 1".into()]);
            }
            if held {
                goals.reverse()
            }
            add(
                format!("tile-{tiles}-{width}-{pitch}-{k}-{holes}"),
                goals,
                if holes { "I J" } else { "S I J U V W" },
                16,
            );
        }
    }
    for m in if held { [4, 7] } else { [3, 5] } {
        if held {
            for (tag, bound, left, right) in [
                ("sparse", Some(m), "S=64*X+Y", "S=64*U+V"),
                ("product", Some(m), "S=X*Y", "S=U*V"),
                ("reflected", Some(m - 1), "S=X-Y", "S=V-U"),
                ("loose", Some(65535), "S=X+Y", "S=U+V"),
                ("implicit", None, "S=X+Y", "S=U+V"),
            ] {
                let mut goals = ["X", "Y", "U", "V"]
                    .map(|x| format!("between 0 {m} {x}"))
                    .to_vec();
                if let Some(h) = bound {
                    goals.push(format!("between 0 {h} S"));
                }
                goals.extend([left.to_string(), right.to_string()]);
                add(format!("{tag}-{m}"), goals, "X S V", 16);
            }
        }
        for arms in if held { [2, 4] } else { [2, 3] } {
            let mut goals = vec!["between 0 3 S".to_string()];
            for i in 0..arms {
                goals.extend([
                    format!("between 0 {m} A{i}"),
                    format!("between 0 {m} B{i}"),
                    format!("S=A{i}+B{i}"),
                ]);
            }
            add(
                format!("star-{m}-{arms}"),
                goals,
                if arms == 2 { "S" } else { "A0 B0" },
                16,
            );
        }
        add(
            format!("nonlinear-{m}"),
            vec![
                format!("between 0 {m} I"),
                format!("between 0 {m} J"),
                format!("between 0 {m} K"),
                "S=I*I".into(),
                "S=J*K".into(),
            ],
            "S I J K",
            16,
        );
        add(
            format!("dense-{m}"),
            vec![
                format!("between 0 {m} I"),
                format!("between 0 {m} J"),
                format!("between 0 {m} K"),
                "I<J".into(),
                "J<K".into(),
                "I<K".into(),
            ],
            "I J K",
            16,
        );
        add(
            format!("disjoint-{m}"),
            vec![
                format!("between 0 {m} I"),
                format!("between 0 {m} J"),
                "S=2*I".into(),
                "S=2*J+1".into(),
            ],
            "S",
            16,
        );
        let mut chain = vec![format!("between 0 {m} X0")];
        for j in 0..m {
            chain.push(format!("X{}=X{j}+1", j + 1));
        }
        add(format!("chain-{m}"), chain, "X0", 16);
        add(
            format!("wide-{m}"),
            vec![
                format!("between 0 {m} I"),
                format!("between 0 {m} J"),
                "S=18446744073709551619*I".into(),
                "S=18446744073709551621*J".into(),
            ],
            "I J",
            272,
        );
        add(
            format!("alias-{m}"),
            vec![
                format!("between 0 {m} X"),
                "Y=X".into(),
                "Y=Z".into(),
                "W=Z".into(),
                "Y+W=X+Z".into(),
            ],
            "X Z",
            16,
        );
    }
    out
}

fn check(held: bool, timing: bool) {
    let split = if held { "held" } else { "train" };
    for (name, bits, text) in examples(held) {
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(&text).unwrap();
        parser.run(&mut k, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1_000_000).unwrap();
        let candidates = cuts(&graph);
        let mut policies = vec![
            Policy::Direct,
            Policy::Closure,
            Policy::Balance,
            Policy::Width,
            Policy::Pairs,
            Policy::Reuse,
        ];
        policies.extend(candidates.iter().map(|c| Policy::Fixed(c.wire)));
        let (_, expected) =
            run(&graph, k.pool(), bits, Policy::Direct).unwrap_or_else(|e| panic!("{name} {e}"));
        let mut samples: Vec<Vec<Report>> = policies.iter().map(|_| vec![]).collect();
        let reps = if timing { 9 } else { 1 };
        for round in 0..reps {
            for pos in 0..policies.len() {
                let j = (pos + round) % policies.len();
                let policy = policies[j];
                let (r, records) = run(&graph, k.pool(), bits, policy)
                    .unwrap_or_else(|e| panic!("{name} {policy:?} {e}"));
                assert_eq!(records, expected, "{name} {policy:?}");
                samples[j].push(r);
            }
        }
        if timing {
            for (policy, mut trials) in policies.into_iter().zip(samples) {
                trials.sort_unstable_by_key(|r| r.total_ns);
                let r = &trials[reps / 2];
                let wire = r.selected.map_or_else(|| "none".into(), |v| v.to_string());
                let role = match r.selected {
                    None => "none",
                    Some(v) if graph.boundary.contains(&v) => "public",
                    Some(v) if matches!(graph.wires[v].source, Source::Choice) => "hidden",
                    _ => "computed",
                };
                println!("measure,{split},{name},{policy:?},{},{},{wire},{role},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
                graph.wires.len(),candidates.len(),r.estimate.map_or_else(||"unknown".into(),|v|v.to_string()),
                r.interval,r.survivors,r.work.visits,r.work.reads,r.searches,expected.len(),r.steps,r.snapshots.copied,r.snapshots.resumed,r.snapshots.pending,r.fallback,r.plan_ns,r.total_ns,trials.last().unwrap().total_ns);
            }
        }
    }
}

#[test]
fn checked_schedules_preserve_original_assignments() {
    check(false, false);
}

#[test]
#[ignore = "wall time comparison"]
fn separator_cost_train() {
    println!("\nmeasure,set,case,policy,wires,cuts,wire,role,estimate,interval,survivors,visits,reads,searches,records,steps,copied,resumed,pending,fallback,planning_ns,total_ns,max_ns");
    check(false, true);
}

#[test]
#[ignore = "held-out wall time comparison"]
fn separator_cost_held() {
    println!("\nmeasure,set,case,policy,wires,cuts,wire,role,estimate,interval,survivors,visits,reads,searches,records,steps,copied,resumed,pending,fallback,planning_ns,total_ns,max_ns");
    check(true, true);
}
