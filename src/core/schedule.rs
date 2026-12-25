//! Indexed clause schedules. A level counts all binders, including proof
//! arguments. Input axes and the result schema share a namespace. Each
//! constructor and each clause gets its own local namespace.
use super::*;
use std::fmt::Write;

fn levels(inst: &Instance) -> HashMap<Id, usize> {
    inst.slots
        .iter()
        .enumerate()
        .map(|(i, s)| (s.variable, i))
        .collect()
}

pub fn export(k: &mut Kernel, name: &str) -> Result<String, String> {
    let m = matrix(k, name, None)?;
    let order = k
        .descent_input(m.family)
        .ok_or("schedule needs a structural descent order")?;
    let last = k.final_output(m.family)?;
    let mut names = Names::Indexed(HashMap::new());
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, &[], None);
    let goal = e.instance(m.family)?;
    let mut text = format!("NO-COVER-1 {} 0\n", m.axes.len());
    let mut axis = input_axes(&mut e, &m, &goal, &mut text, &mut names)?;
    let target = goal.slots[last].domain;
    let family =
        e.k.rigid_head(target)
            .filter(|&h| h != NAT && h != INT)
            .ok_or("expected an indexed result family")?;
    row(
        e.k,
        "output",
        &[target],
        &mut levels(&goal),
        &mut text,
        &mut names,
        true,
    )?;
    for id in e.k.frozen_heads(family)? {
        let choice = e.instance(id)?;
        row(
            e.k,
            "choice",
            &[choice.value, choice.result],
            &mut levels(&choice),
            &mut text,
            &mut names,
            true,
        )?;
    }
    // Project exactly the recursive fields of the frozen input constructors.
    // A hypothetical field keeps its graded telescope. Its local variables
    // are fresh above the shared variables of all constructor axes.
    for field in axis.fields {
        let level = axis.levels[&field.variable];
        writeln!(text, "field {level} {}", field.grade.name()).unwrap();
        let mut ty = field.domain;
        while let Pi(q, dom, body, _) = e.k.node(ty) {
            let i = axis.levels.len();
            row(
                e.k,
                &format!("arg {i} {}", q.name()),
                &[dom],
                &mut axis.levels,
                &mut text,
                &mut names,
                false,
            )?;
            let x = e.fresh(m.family, i);
            axis.levels.insert(x, i);
            ty = e.k.subst(body, x)?;
        }
        row(
            e.k,
            "domain",
            &[ty],
            &mut axis.levels,
            &mut text,
            &mut names,
            false,
        )?;
    }
    for id in m.rules {
        writeln!(text, "clause {}", e.k.spelling(id).ok_or("unnamed rule")?).unwrap();
        let rule = e.instance(id)?;
        let mut vars = levels(&rule);
        for (i, s) in rule.slots.iter().enumerate() {
            match (s.binder, s.grade) {
                (Binder::Implicit, Qty::Zero) => writeln!(text, "implicit {i}").unwrap(),
                (Binder::Named(_), Qty::Zero) => writeln!(text, "named {i}").unwrap(),
                (Binder::Arrow, Qty::Many) => {
                    let (callee, args) = spine(e.k, s.domain);
                    if callee != m.family || args.len() != last + 1 {
                        return Err("schedule requires direct recursive calls".into());
                    }
                    row(
                        e.k,
                        &format!("call {i}"),
                        &args[..last],
                        &mut vars,
                        &mut text,
                        &mut names,
                        false,
                    )?;
                    row(
                        e.k,
                        "match",
                        &args[last..],
                        &mut vars,
                        &mut text,
                        &mut names,
                        true,
                    )?;
                }
                _ => return Err("schedule expects erased parameters and unrestricted calls".into()),
            }
        }
        let (head, args) = spine(e.k, rule.result);
        if head != m.family || args.len() != last + 1 {
            return Err("schedule requires a direct clause head".into());
        }
        row(
            e.k,
            "head",
            &args[..last],
            &mut vars,
            &mut text,
            &mut names,
            true,
        )?;
        row(
            e.k,
            "return",
            &args[last..],
            &mut vars,
            &mut text,
            &mut names,
            true,
        )?;
        text.push_str("end\n");
    }
    let Names::Indexed(ids) = names else {
        unreachable!()
    };
    let mut symbols = vec![""; ids.len()];
    for (t, i) in ids {
        symbols[i] = e.k.spelling(t).ok_or("unnamed coverage constant")?;
    }
    Ok(format!(
        "NO-SCHEDULE-2 {name} {order}\nsymbols {}\n{text}",
        symbols.join(" ")
    ))
}
