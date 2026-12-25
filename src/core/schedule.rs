//! Indexed clause schedules. A level counts all binders, including proof
//! arguments. Input axes and the result schema share a namespace. Each
//! constructor and each clause gets its own local namespace.
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[path = "schedule_types.rs"]
mod types;

fn levels(inst: &Instance) -> HashMap<Id, usize> {
    inst.slots
        .iter()
        .enumerate()
        .map(|(i, s)| (s.variable, i))
        .collect()
}

fn context(
    e: &mut Elab<'_>,
    m: &Matrix,
    goal: &Instance,
    output: Id,
    text: &mut String,
    names: &mut Names,
) -> Result<(), String> {
    let mut axes = vec![output];
    for &i in &m.split {
        axes.push(
            e.k.rigid_head(goal.slots[i].domain)
                .ok_or("expected an indexed input family")?,
        );
    }
    // The hidden input domains share a namespace. Each alternative
    // starts a fresh telescope with parameters before the local fields.
    let indices: Vec<_> = goal
        .slots
        .iter()
        .filter(|s| s.binder == Binder::Implicit)
        .map(|s| s.domain)
        .collect();
    for (name, count, mut telescope) in e.k.schedule_blocks(m.family, &axes)? {
        let tag = format!("world {name} {count}");
        row(e.k, &tag, &indices, &mut levels(goal), text, names, true)?;
        let mut vars = HashMap::new();
        while let Pi(q, domain, body, _) = e.k.node(telescope) {
            let domain = e.k.whnf(domain)?;
            let i = vars.len();
            row(
                e.k,
                &format!("local {i} {}", q.name()),
                &[domain],
                &mut vars,
                text,
                names,
                true,
            )?;
            let x = e.fresh(m.family, i);
            vars.insert(x, i);
            telescope = e.k.subst(body, x)?;
        }
    }
    Ok(())
}

// Prepare all telescopes before looking up constructors. The frozen
// declarations can then be scanned once even when every member has
// different input sorts, arities and result families.
struct Member {
    selection: Selection,
    goal: Instance,
    result: Id,
}

// The compact ground reader recovers one unindexed sort from the
// output choices. Every term argument it prints is visible, and each
// constructor field is an unrestricted subtree of that same sort.
fn compact(
    k: &mut Kernel,
    members: &[Member],
    heads: &HashMap<Id, Vec<Id>>,
) -> Result<bool, String> {
    let Some(first) = members.first() else {
        return Ok(false);
    };
    let sort = first.result;
    if heads.len() != members.len() + 1
        || k.constant_type(sort) != TYPE
        || members.iter().any(|m| {
            m.goal
                .slots
                .iter()
                .any(|s| s.domain != sort || s.binder == Binder::Implicit)
        })
    {
        return Ok(false);
    }
    for &id in &heads[&sort] {
        let constructor = k.clause(k.constant_type(id))?;
        if constructor.result != sort {
            return Ok(false);
        }
        for (q, domain, binder) in constructor.slots {
            if q != Qty::Many || binder == Binder::Implicit || k.whnf(domain)? != sort {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn member(
    e: &mut Elab<'_>,
    member: Member,
    outputs: &BTreeMap<Id, usize>,
    heads: &HashMap<Id, Vec<Id>>,
    names: &mut Names,
    text: &mut String,
) -> Result<(), String> {
    let Member {
        selection,
        goal,
        result,
    } = member;
    let m = selection.resolve(|id| Ok(heads[&id].clone()))?;
    let last = outputs[&m.family];
    writeln!(text, "NO-COVER-1 {} 0", m.axes.len()).unwrap();
    let mut axis = input_axes(e, &m, &goal, text, names)?;
    let target = goal.slots[last].domain;
    row(
        e.k,
        "output",
        &[target],
        &mut levels(&goal),
        text,
        names,
        true,
    )?;
    for &id in &heads[&result] {
        let choice = e.instance(id)?;
        row(
            e.k,
            "choice",
            &[choice.value, choice.result],
            &mut levels(&choice),
            text,
            names,
            true,
        )?;
    }
    context(e, &m, &goal, result, text, names)?;
    // Project exactly the recursive fields of the frozen input constructors.
    // A hypothetical field keeps its graded telescope. Its local variables
    // are fresh above the shared variables of all constructor axes.
    for field in axis.fields {
        let level = axis.levels[&field.variable];
        // Visibility is independent of quantity, even for a reusable
        // constructor field. Ground replay needs the original braces.
        let visibility = if field.binder == Binder::Implicit {
            " implicit"
        } else {
            ""
        };
        writeln!(text, "field {level} {}{visibility}", field.grade.name()).unwrap();
        let mut ty = field.domain;
        while let Pi(q, dom, body, _) = e.k.node(ty) {
            let dom = e.k.whnf(dom)?;
            let i = axis.levels.len();
            row(
                e.k,
                &format!("arg {i} {}", q.name()),
                &[dom],
                &mut axis.levels,
                text,
                names,
                false,
            )?;
            let x = e.fresh(m.family, i);
            axis.levels.insert(x, i);
            ty = e.k.subst(body, x)?;
            ty = e.k.whnf(ty)?;
        }
        row(e.k, "domain", &[ty], &mut axis.levels, text, names, false)?;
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
                    let output = *outputs
                        .get(&callee)
                        .ok_or("schedule requires direct calls in the termination group")?;
                    if args.len() != output + 1 {
                        return Err("wrong recursive premise arity".into());
                    }
                    let mut tag = format!("call {i}");
                    if outputs.len() > 1 {
                        write!(tag, " {}", e.k.spelling(callee).ok_or("unnamed callee")?).unwrap();
                    }
                    row(e.k, &tag, &args[..output], &mut vars, text, names, false)?;
                    row(e.k, "match", &args[output..], &mut vars, text, names, true)?;
                }
                _ => return Err("schedule expects erased parameters and unrestricted calls".into()),
            }
        }
        let (head, args) = spine(e.k, rule.result);
        if head != m.family || args.len() != last + 1 {
            return Err("schedule requires a direct clause head".into());
        }
        row(e.k, "head", &args[..last], &mut vars, text, names, true)?;
        row(e.k, "return", &args[last..], &mut vars, text, names, true)?;
        text.push_str("end\n");
    }
    Ok(())
}

fn symbols(k: &Kernel, ids: HashMap<Id, usize>) -> Result<String, String> {
    let mut labels = vec![""; ids.len()];
    for (t, i) in ids {
        labels[i] = k.spelling(t).ok_or("unnamed coverage constant")?;
    }
    Ok(labels.join(" "))
}

// Block domains can mention indexed sorts and constructors that occur
// nowhere in the rules. Include the sorts of those constructors too.
// Keep the existing smaller projection outside the first-order grammar.
fn open_signature(
    k: &mut Kernel,
    relation: Id,
    families: &BTreeSet<Id>,
) -> Result<Option<BTreeSet<Id>>, String> {
    let blocks = k.schedule_blocks(relation, &[])?;
    let mut roots = families.clone();
    let mut terms = Vec::new();
    for (_, _, mut ty) in blocks {
        while let Pi(_, domain, body, _) = k.node(ty) {
            let domain = k.whnf(domain)?;
            let Some(head) = k.rigid_head(domain) else {
                return Ok(None);
            };
            roots.insert(head);
            terms.push(domain);
            ty = body;
        }
    }
    let mut seen = HashSet::new();
    while let Some(t) = terms.pop() {
        if !seen.insert(t) {
            continue;
        }
        match k.node(t) {
            Var(_) => (),
            App(f, x) => {
                terms.push(f);
                terms.push(x);
            }
            Const if t != relation => {
                let ty = k.clause(k.constant_type(t))?.result;
                if ty == TYPE {
                    roots.insert(t);
                } else if let Some(head) = k.rigid_head(ty) {
                    roots.insert(head);
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        }
    }
    Ok(k.frozen_closure(&roots))
}

// A single global symbol table identifies shared constructors. Member
// bodies keep disjoint lexical levels, including their output schemas.
pub fn export(k: &mut Kernel, name: &str) -> Result<String, String> {
    let relation = k.lookup(name)?;
    let group = k
        .descent_group(relation)
        .ok_or("schedule needs a structural descent order")?;
    let mut outputs = BTreeMap::new();
    for &id in group.keys() {
        if group.len() > 1 && !k.empty_world(id) {
            return Err("group schedules require declared empty worlds".into());
        }
        outputs.insert(id, k.final_output(id)?);
    }
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, &[], None);
    let mut families = BTreeSet::new();
    let mut members = Vec::new();
    for (&family, &last) in &outputs {
        let selection = Selection::new(e.k, family, None)?;
        let goal = e.instance(family)?;
        let result =
            e.k.rigid_head(goal.slots[last].domain)
                .filter(|&h| h != NAT && h != INT)
                .ok_or("expected an indexed result family")?;
        families.extend([family, result]);
        families.extend(selection.axes.iter().copied());
        members.push(Member {
            selection,
            goal,
            result,
        });
    }
    // Reach the sorts of hidden indices and nonrecursive payloads even
    // when all visible axes have the same head. Open dependencies still
    // permit the ordinary coverage projection without a ground table.
    let open = !e.k.empty_world(relation);
    let schemas = if open {
        open_signature(e.k, relation, &families)?
    } else {
        e.k.frozen_closure(&families)
    };
    let selected = schemas.as_ref().unwrap_or(&families);
    let declarations = e.k.frozen_members(selected)?;
    let mut heads: HashMap<_, Vec<_>> = selected.iter().map(|&f| (f, Vec::new())).collect();
    for (id, owner) in declarations {
        heads.get_mut(&owner).unwrap().push(id);
    }
    let schemas = if schemas.is_some() && !open && compact(e.k, &members, &heads)? {
        None
    } else {
        schemas
    };
    let mut names = Names::Indexed(HashMap::new());
    let mut text = String::new();
    let mut header = if outputs.len() > 1 {
        format!("NO-SCHEDULE-GROUP-1 {name}")
    } else {
        format!("NO-SCHEDULE-2 {name}")
    };
    for m in members {
        let family = m.selection.family;
        let order =
            e.k.descent_inputs(family)
                .ok_or("missing schedule order")?
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(" ");
        if outputs.len() > 1 {
            writeln!(
                text,
                "member {} {order}",
                e.k.spelling(family).ok_or("unnamed schedule member")?
            )
            .unwrap();
        } else {
            write!(header, " {order}").unwrap();
        }
        member(&mut e, m, &outputs, &heads, &mut names, &mut text)?;
    }
    let Names::Indexed(ids) = names else {
        unreachable!()
    };
    if let Some(all) = schemas {
        let mut names = Names::Indexed(ids.clone());
        let mut schema = String::new();
        if types::write(&mut e, &all, &heads, &outputs, &mut names, &mut schema)? {
            let Names::Indexed(complete) = names else {
                unreachable!()
            };
            let prefix = format!("{header}\nsymbols {}\n", symbols(k, complete)?);
            if prefix.len() + schema.len() + text.len() <= types::PLAN_BYTES {
                return Ok(prefix + &schema + &text);
            }
        }
    }
    Ok(format!("{header}\nsymbols {}\n{text}", symbols(k, ids)?))
}
