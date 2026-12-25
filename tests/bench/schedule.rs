//! Observe the checked declaration graph before building any schedule.
//! Every frozen rule gets a root, even if the query never uses it.
use super::{evidence, Modules, Node};
use crate::elab::coverage;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

fn observed(source: &str, entry: &str) -> Result<(String, String), String> {
    let (parser, mut k) = Modules::default()
        .checked(1_000_000)?
        .projection(source, None)?;
    let name = parser.resolved(entry.to_owned())?;
    let family = k.lookup(&name)?;
    let group = k.descent_group(family).ok_or("missing descent group")?;
    let mut roots = BTreeSet::new();
    let mut header = name.clone();
    for (&f, order) in group {
        if !k.empty_world(f) {
            return Err("expected empty worlds".into());
        }
        k.final_output(f)?;
        write!(header, "\nmember {}", k.spelling(f).unwrap()).unwrap();
        for i in order {
            write!(header, " {i}").unwrap();
        }
        roots.insert(f);
        let mut ty = k.constant_type(f);
        while let Node::Pi(_, domain, body, _) = k.node(ty) {
            roots.insert(k.rigid_head(domain).ok_or("nonrigid family")?);
            ty = body;
        }
    }
    let mut all = k.frozen_closure(&roots).ok_or("unfrozen dependency")?;
    let decls = k.frozen_members(&all)?;
    all.extend(decls.into_iter().map(|(id, _)| id));
    // Kernel::declare appends a fresh node and declaration together.
    // The dependency-closed set visits every constant before its users.
    let mut graph = evidence::Graph::new(&parser.scope);
    for id in all {
        if k.definition(id).is_some() {
            return Err("expected opaque declarations".into());
        }
        graph.root(&mut k, id)?;
    }

    let schedule = coverage::schedule(&mut k, &name)?;
    Ok((format!("{header}\n\n{}", graph.text), schedule))
}

fn variants(
    input: &mut String,
    source: &str,
    entry: &str,
    edits: &[(&str, &str)],
) -> Result<(), String> {
    let (base, schedule) = observed(source, entry)?;
    write!(input, "yes\n{base}\n{schedule}\n").unwrap();
    for &(from, to) in edits {
        let (actual, typed) = observed(&source.replace(from, to), entry)?;
        assert_ne!(typed, schedule);
        assert_ne!(actual, base);
        write!(input, "yes\n{actual}\n{typed}\nno\n{base}\n{typed}\n").unwrap();
    }
    Ok(())
}

#[test]
#[ignore = "compare checked indexed declarations and schedule rows with Lean"]
fn checked_schedules() -> Result<(), String> {
    let source = include_str!("../../examples/lamp-echo.no");
    let mut input = String::new();
    variants(
        &mut input,
        source,
        "echo",
        &[
            (
                "echoStep : {0 n : depth} ->",
                "echoStep : pi (0 n : depth).",
            ),
            (
                "{0 t : lamp n} ->\n  pulse x p y ->",
                "pulse x p y ->\n  {0 t : lamp n} ->",
            ),
            ("pulse y p t -> echo", "pulse x p t -> echo"),
            ("echo stop green red.", "echo stop green blue."),
            ("echoGreen", "echoMint"),
            ("lamp : depth -> type.", "lamp : depth -o type."),
        ],
    )?;

    // Swapping two overlapping clauses preserves both types. It changes
    // which answer the interpreter is obliged to choose first.
    let early = "echoFast : echo stop red red.";
    let usual = "echoRed : echo stop red blue.";
    let extended = source.replace(usual, &format!("{early}\n{usual}"));
    variants(
        &mut input,
        &extended,
        "echo",
        &[
            (&format!("{early}\n{usual}"), &format!("{usual}\n{early}")),
            (early, ""),
        ],
    )?;

    // The declaration prefix is complete before the synthesis request.
    let (zip, _) = include_str!("../../examples/tree-zip.no")
        .split_once("%synth")
        .unwrap();
    variants(
        &mut input,
        zip,
        "zip",
        &[
            ("red : color.\nblue : color.", "blue : color.\nred : color."),
            ("leaf : color -> tree tip.", "leaf : color -o tree tip."),
            ("%terminates X (zip X _ _).", "%terminates Y (zip _ Y _)."),
        ],
    )?;
    // Changing just one constructor field's visibility keeps all application
    // nodes, grades and names. Only the checked product row distinguishes it.
    let hidden = zip
        .replace("leaf : color ->", "leaf : {w x : color} ->")
        .replace("leaf x", "leaf {x}")
        .replace("leaf y", "leaf {y}");
    let (original, _) = observed(zip, "zip")?;
    let (actual, typed) = observed(&hidden, "zip")?;
    write!(input, "yes\n{actual}\n{typed}\nno\n{original}\n{typed}\n").unwrap();

    let mut child = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--run",
            "ScheduleSourceCases.lean",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let proof = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{proof}");
    let mut claim = Modules::default().statement(source, 1_000_000)?;
    let graph = claim.compile_proof(&proof)?;
    assert_eq!(claim.replay(&graph)?, 1);
    Ok(())
}
