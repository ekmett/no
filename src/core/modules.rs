//! A module is a sibling .no file. Resolve a snapshot first. Each
//! fresh kernel (including replay) checks that same snapshot in dependency
//! order. Certificates supply terms only, never paths or dependencies.
use super::{ident, Id, Kernel, Parser, Token};
use crate::frontend::Program;
use std::collections::{HashMap, HashSet};

#[derive(Default)]
struct Header {
    imports: Vec<String>,
    opens: Vec<String>,
}

impl Token {
    pub fn is_module_directive(&self) -> bool {
        matches!(self.text.as_str(), "%import" | "%open")
    }
}

fn header(p: &mut Parser) -> Result<Header, String> {
    let mut h = Header::default();
    while p.tokens[p.at].is_module_directive() {
        let open = p.peek() == "%open";
        p.at += 1;
        let name = p.name()?;
        p.expect(".")?;
        if open && !h.imports.contains(&name) {
            return Err(format!("import {} before opening it", name));
        }
        let names = if open { &mut h.opens } else { &mut h.imports };
        if names.contains(&name) {
            return Err(format!("duplicate module directive for {}", name));
        }
        names.push(name);
    }
    Ok(h)
}

#[derive(Clone, Default)]
pub struct Modules {
    files: Vec<(String, String)>,
}
struct Exports {
    names: Vec<String>,
    objects: Vec<Id>,
    program: Program,
}
impl Modules {
    pub fn load(path: &str, text: &str) -> Result<Self, String> {
        let file = std::path::Path::new(path);
        let dir = file
            .parent()
            .ok_or("missing source directory".to_string())?;
        let root = file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        Self::resolve(root, text, |name| {
            let path = dir.join(format!("{}.no", name));
            std::fs::read_to_string(&path)
                .map_err(|_| format!("cannot read module {}", path.display()))
        })
    }
    pub fn resolve(
        root: &str,
        text: &str,
        mut read: impl FnMut(&str) -> Result<String, String>,
    ) -> Result<Self, String> {
        let mut graph = Self::default();
        if !text.contains("%import") && !text.contains("%open") {
            return Ok(graph);
        }
        let mut visiting = vec![root.to_string()];
        let mut done = HashSet::new();
        graph.visit(text, &mut visiting, &mut done, &mut read)?;
        Ok(graph)
    }
    fn visit(
        &mut self,
        text: &str,
        visiting: &mut Vec<String>,
        done: &mut HashSet<String>,
        read: &mut impl FnMut(&str) -> Result<String, String>,
    ) -> Result<(), String> {
        let h = header(&mut Parser::new(text)?)?;
        for name in h.imports {
            if done.contains(&name) {
                continue;
            }
            if visiting.contains(&name) {
                visiting.push(name);
                return Err(format!("import cycle {}", visiting.join(" -> ")));
            }
            let body = read(&name)?;
            visiting.push(name.clone());
            self.visit(&body, visiting, done, read)
                .map_err(|e| format!("{}: {}", name, e))?;
            visiting.pop();
            done.insert(name.clone());
            self.files.push((name, body));
        }
        Ok(())
    }

    pub fn prepare(&self, p: &mut Parser, k: &mut Kernel) -> Result<(), String> {
        let mut checked = HashMap::new();
        for (name, text) in &self.files {
            let mut unit = Parser::new(text)?;
            unit.discovery = p.discovery;
            unit.prefix = format!("{}::", name);
            let h = header(&mut unit)?;
            bind(&mut unit, &h, &checked, k)?;
            let mut names = Vec::new();
            while !unit.peek().is_empty() {
                let line = unit.tokens[unit.at].line;
                if !ident(unit.peek())
                    && !matches!(
                        unit.peek(),
                        "%check"
                            | "%data"
                            | "%mode"
                            | "%terminates"
                            | "%block"
                            | "%worlds"
                            | "%apply"
                            | "%freeze"
                            | "%covers"
                    )
                {
                    return Err(format!(
                        "{} line {}: imported files accept LF declarations, modes, orders, context schemas and %check",
                        name, line
                    ));
                }
                unit.decl(k)
                    .map_err(|e| format!("{} line {}: {}", name, line, e))?;
            }
            for (key, value) in &unit.scope {
                if !key.contains("::") && value.starts_with(&unit.prefix) {
                    names.push(key.clone());
                }
            }
            names.sort();
            checked.insert(
                name.clone(),
                Exports {
                    names,
                    objects: unit.objects,
                    program: unit.program,
                },
            );
        }
        let h = header(p)?;
        bind(p, &h, &checked, k)?;
        for name in h.opens {
            let unit = checked.remove(&name).unwrap();
            p.objects.extend(unit.objects);
            let offset = p.program.clauses.len();
            p.program.clauses.extend(unit.program.clauses);
            for mut candidate in unit.program.candidates {
                candidate.clause += offset;
                p.program.candidates.push(candidate);
            }
        }
        Ok(())
    }
}

fn bind(
    p: &mut Parser,
    h: &Header,
    checked: &HashMap<String, Exports>,
    k: &mut Kernel,
) -> Result<(), String> {
    for name in &h.imports {
        let unit = checked
            .get(name)
            .ok_or_else(|| format!("unresolved import {}", name))?;
        for short in &unit.names {
            let full = format!("{}::{}", name, short);
            p.scope.insert(full.clone(), full);
        }
    }
    for name in &h.opens {
        for short in &checked[name].names {
            let full = format!("{}::{}", name, short);
            if k.lookup(short).is_ok() || p.scope.contains_key(short) {
                return Err(format!("ambiguous open name {} from {}", short, name));
            }
            p.scope.insert(short.clone(), full);
        }
    }
    Ok(())
}
