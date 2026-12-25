//! A lossless projection of a first-order structural fold. The grammar fixes
//! the two argument modes, the empty world and descent on the first argument.
//! All identifiers are checked declaration names or lexical levels in a clause.
use super::spine;
use crate::lf::{Binder, Id, Kernel, Node, INT, NAT, TYPE};
use crate::usage::Qty;
use std::fmt::Write;

fn name(k: &Kernel, t: Id) -> Result<&str, String> {
    k.spelling(t)
        .ok_or_else(|| "expected a named declaration".into())
}

fn arrow(k: &Kernel, ty: Id) -> Result<(Id, Id), String> {
    match k.node(ty) {
        Node::Pi(Qty::Many, a, b, Binder::Arrow) => Ok((a, b)),
        _ => Err("expected an unrestricted first-order arrow".into()),
    }
}

fn constructors(k: &mut Kernel, sort: Id, tag: &str, out: &mut String) -> Result<Vec<Id>, String> {
    if sort == NAT
        || sort == INT
        || !matches!(k.node(sort), Node::Const)
        || k.constant_type(sort) != TYPE
    {
        return Err("rule tree requires a free constructor family".into());
    }
    let heads = k.frozen_heads(sort)?;
    for &head in &heads {
        let mut arity = 0;
        let mut ty = k.constant_type(head);
        while ty != sort {
            k.tick()?;
            let (dom, body) = arrow(k, ty)?;
            if dom != sort {
                return Err("constructor argument belongs to another family".into());
            }
            arity += 1;
            ty = body;
        }
        writeln!(out, "{tag} {} {arity}", name(k, head)?).unwrap();
    }
    Ok(heads)
}

fn level(k: &Kernel, x: Id, depth: usize) -> Result<usize, String> {
    match k.node(x) {
        Node::Var(i) if i < depth => Ok(depth - 1 - i),
        _ => Err("expected a direct parameter in a rule tree".into()),
    }
}

fn fields(k: &Kernel, obj: Id, depth: usize, heads: &[Id], out: &mut String) -> Result<(), String> {
    let (head, args) = spine(k, obj);
    if !heads.contains(&head) {
        return Err("expected a frozen constructor in a rule tree".into());
    }
    out.push_str(name(k, head)?);
    for arg in args {
        write!(out, " {}", level(k, arg, depth)?).unwrap();
    }
    out.push('\n');
    Ok(())
}

pub fn export(k: &mut Kernel, family: &str) -> Result<String, String> {
    let relation = k.lookup(family)?;
    let (input, ty) = arrow(k, k.constant_type(relation))?;
    let (output, kind) = arrow(k, ty)?;
    if kind != TYPE
        || k.final_output(relation)? != 1
        || !k.empty_world(relation)
        || k.descent_input(relation) != Some(0)
    {
        return Err("rule tree needs an empty world and descent on its explicit input".into());
    }
    let rules = k.frozen_heads(relation)?;
    let mut text = format!(
        "NO-RULE-TREE-1 {family} {} {}\n",
        name(k, input)?,
        name(k, output)?
    );
    let ins = constructors(k, input, "input", &mut text)?;
    let outs = constructors(k, output, "output", &mut text)?;
    for rule in rules {
        writeln!(text, "clause {}", name(k, rule)?).unwrap();
        let mut ty = k.constant_type(rule);
        let mut depth = 0;
        while let Node::Pi(grade, dom, body, visibility) = k.node(ty) {
            k.tick()?;
            match (grade, visibility) {
                (Qty::Zero, Binder::Implicit | Binder::Named(_))
                    if dom == input || dom == output =>
                {
                    let tag = if visibility == Binder::Implicit {
                        "implicit"
                    } else {
                        "named"
                    };
                    writeln!(text, "{tag} {depth} 0 {}", name(k, dom)?).unwrap();
                }
                (Qty::Many, Binder::Arrow) => {
                    let (callee, args) = spine(k, dom);
                    if callee != relation || args.len() != 2 {
                        return Err("expected a direct recursive premise".into());
                    }
                    writeln!(
                        text,
                        "call {depth} w {family} {} {}",
                        level(k, args[0], depth)?,
                        level(k, args[1], depth)?
                    )
                    .unwrap();
                }
                _ => {
                    return Err("rule tree expects erased parameters and unrestricted calls".into())
                }
            }
            depth += 1;
            ty = body;
        }
        let (head, args) = spine(k, ty);
        if head != relation || args.len() != 2 {
            return Err("expected a direct family head".into());
        }
        write!(text, "head {family} ").unwrap();
        fields(k, args[0], depth, &ins, &mut text)?;
        if let Node::Var(_) = k.node(args[1]) {
            writeln!(text, "alias {}", level(k, args[1], depth)?).unwrap();
        } else {
            text.push_str("return ");
            fields(k, args[1], depth, &outs, &mut text)?;
        }
        text.push_str("end\n");
    }
    Ok(text)
}
