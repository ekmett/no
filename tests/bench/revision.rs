//! One checked export per module for the numeric import-revision model.
//! Compare fresh and revised LF checks before consulting the Lean model.
use super::*;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

#[derive(Clone, Copy)]
struct Unit {
    id: usize,
    imports: &'static [usize],
    opens: &'static [usize],
    export: usize,
    // Operation, owner, operand, literal.
    expr: [usize; 4],
}

fn header(imports: &[usize], opens: &[usize]) -> String {
    let mut s = String::new();
    for i in imports {
        write!(s, "%import M{i}. ").unwrap()
    }
    for i in opens {
        write!(s, "%open M{i}. ").unwrap()
    }
    s
}

impl Unit {
    fn text(self) -> String {
        let [op, m, x, d] = self.expr;
        let term = match op {
            0 => d.to_string(),
            1 => format!("add {x} {d}"),
            2 => format!("add M{m}::d{x} {d}"),
            3 => format!("add d{x} {d}"),
            _ => unreachable!(),
        };
        format!(
            "{}d{} : nat = {term}.",
            header(self.imports, self.opens),
            self.export
        )
    }
}

fn left(mut k: Kernel) -> usize {
    std::iter::from_fn(|| k.tick().ok()).count()
}
fn number(s: &str) -> usize {
    s[1..].parse().unwrap()
}
fn observed(c: &CheckedImports<'_>, common: usize) -> Vec<usize> {
    let mut k = c.kernel.clone();
    let mut out = vec![1, left(c.kernel.clone()), common, c.history.0.len()];
    for item in &c.history.0 {
        let [export] = item.names.as_slice() else {
            panic!()
        };
        let label = format!("{}::{export}", item.file.name);
        let value = k.isolated(&mut 1000, |k| {
            let id = k.whnf(k.lookup(&label).unwrap()).unwrap();
            let crate::lf::Node::Num(n) = k.node(id) else {
                panic!()
            };
            n.index_value().unwrap()
        });
        out.extend([number(&item.file.name), number(export), value]);
    }
    for qualified in [true, false] {
        let mut names = vec![];
        for (local, full) in c.scope.iter() {
            if local.contains("::") == qualified {
                let (m, d) = full.split_once("::").unwrap();
                names.push([number(m), number(d)]);
            }
        }
        names.sort_unstable();
        out.push(names.len());
        out.extend(names.into_iter().flatten());
    }
    out
}

fn ids(out: &mut Vec<usize>, xs: &[usize]) {
    out.push(xs.len());
    out.extend(xs);
}

fn row(out: &[usize]) -> String {
    out.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

pub(super) fn cases() {
    let unit = |id, imports, opens, expr| Unit {
        id,
        imports,
        opens,
        export: id,
        expr,
    };
    let a = unit(1, &[], &[], [0, 0, 0, 7]);
    let b = unit(2, &[1], &[], [2, 1, 1, 4]);
    let c = unit(3, &[1], &[1], [3, 0, 1, 8]);
    // Measure primitive LF costs once, independently of the revisions.
    let charge = |u: Unit| {
        let m = Modules::resolve("Main", "%import M1.", |_| Ok(u.text())).unwrap();
        100 - left(m.checked(100).unwrap().kernel)
    };
    let literal = charge(a);
    let add = charge(unit(1, &[], &[], [1, 0, 7, 1]));
    let exact = literal + 2 * add;
    let mut inputs = String::new();
    let mut expected = String::new();
    let mut texts = HashMap::new();
    let mut versions = Vec::new();
    let mut add_case =
        |reset: bool, budget: usize, imports: &[usize], opens: &[usize], files: &[Unit]| {
            let mut encoded = vec![usize::from(reset), budget];
            ids(&mut encoded, imports);
            ids(&mut encoded, opens);
            encoded.push(files.len());
            let mut sources = HashMap::new();
            for &unit in files {
                let text = unit.text();
                let next = texts.len() + 1;
                let version = *texts.entry(text.clone()).or_insert(next);
                sources.insert(format!("M{}", unit.id), text);
                encoded.extend([unit.id, version]);
                ids(&mut encoded, unit.imports);
                ids(&mut encoded, unit.opens);
                encoded.push(unit.export);
                encoded.extend(unit.expr);
                encoded.push(if unit.expr[0] == 0 { literal } else { add });
            }
            writeln!(inputs, "{}", row(&encoded)).unwrap();
            let root = header(imports, opens);
            let resolved = Modules::resolve("Main", &root, |n| {
                sources.get(n).cloned().ok_or("missing".into())
            });
            versions.push((reset, budget, resolved));
        };
    for budget in [exact + 20, exact, exact - 1] {
        add_case(true, budget, &[2, 3], &[], &[a, b, c]);
        add_case(false, budget, &[2, 3], &[3], &[a, b, c]);
        let edit = unit(2, &[1], &[], [1, 0, 7, 8]);
        add_case(false, budget, &[2, 3], &[], &[a, edit, c]);
        add_case(false, budget, &[3, 2], &[2], &[a, edit, c]);
        let private = unit(1, &[], &[], [0, 0, 0, 5]);
        add_case(false, budget, &[2, 3], &[], &[private, b, c]);
        for bad in [
            unit(3, &[], &[], [2, 1, 1, 1]),  // hidden reference
            Unit { opens: &[], ..c },         // missing open
            unit(3, &[3], &[], [0, 0, 0, 1]), // cycle
            Unit { export: 2, ..c },          // ambiguous open
        ] {
            add_case(false, budget, &[2, 3], &[2, 3], &[a, b, bad]);
        }
        add_case(false, budget, &[2], &[], &[b]); // missing dependency
        add_case(false, budget, &[2, 3], &[2, 3], &[a, b, c]);
    }
    // A diamond after the changed file. Reversing the roots swaps
    // the two middle segments while the join keeps its own header.
    let join = unit(4, &[2, 3], &[2], [3, 0, 2, 1]);
    let small = unit(5, &[], &[], [0, 0, 0, 7]);
    let large = unit(5, &[], &[], [1, 0, 7, 8]);
    let limit = literal + 4 * add;
    for budget in [limit + 1, limit, limit - 1] {
        add_case(true, budget, &[5, 3, 4], &[], &[small, a, b, c, join]);
        add_case(false, budget, &[5, 2, 4], &[4], &[large, a, b, c, join]);
    }
    let mut old: Option<CheckedImports<'_>> = None;
    for (reset, budget, resolved) in &versions {
        if *reset {
            old = None;
        }
        let result = resolved.as_ref().ok().and_then(|m| {
            let fresh = m.checked(*budget);
            let update = match &old {
                Some(previous) => previous.recheck(m),
                None => m.checked(*budget),
            };
            assert_eq!(
                update.as_ref().map(|c| observed(c, 0)),
                fresh.as_ref().map(|c| observed(c, 0))
            );
            update.ok()
        });
        if let Some(current) = result {
            let prefix = old.as_ref().map_or(0, |previous| {
                previous
                    .history
                    .0
                    .iter()
                    .zip(&current.history.0)
                    .take_while(|(a, b)| Arc::ptr_eq(a, b))
                    .count()
            });
            writeln!(expected, "{}", row(&observed(&current, prefix))).unwrap();
            old = Some(current);
        } else {
            expected.push_str("0\n")
        }
    }
    let mut child = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "RevisionCases.lean",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(inputs.as_bytes())
        .unwrap();
    let actual = child.wait_with_output().unwrap();
    assert!(actual.status.success());
    assert_eq!(String::from_utf8(actual.stdout).unwrap(), expected);
}
