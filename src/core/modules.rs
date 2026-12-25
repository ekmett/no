//! A module is a sibling .no file. Resolve an immutable snapshot first.
//! Only the checker can turn it into an in-process checked interface.
//! Certificates supply terms only, never paths, dependencies or imports.
use super::{ident, Id, Kernel, Parser, Token};
use crate::frontend::Program;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Default, PartialEq)]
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
    entry: Header,
    files: Vec<(String, String)>,
}

/// A revision belongs to one resolved source graph and this checker. Forks
/// start with the same arena and remaining fuel, with no discovery state.
/// Only the imports are checked here. Each entry body and proof is new.
#[derive(Clone)]
pub struct CheckedImports<'a> {
    source: &'a Modules,
    kernel: Kernel,
    scope: HashMap<String, String>,
}

impl CheckedImports<'_> {
    pub(super) fn enter(self, source: &str) -> Result<(Parser, Kernel), String> {
        let mut input = Parser::new(source)?;
        self.source.check_header(&mut input)?;
        input.scope = self.scope;
        Ok((input, self.kernel))
    }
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
        graph.entry = graph.visit(text, &mut visiting, &mut done, &mut read)?;
        Ok(graph)
    }
    fn visit(
        &mut self,
        text: &str,
        visiting: &mut Vec<String>,
        done: &mut HashSet<String>,
        read: &mut impl FnMut(&str) -> Result<String, String>,
    ) -> Result<Header, String> {
        let h = header(&mut Parser::new(text)?)?;
        for name in &h.imports {
            if done.contains(name) {
                continue;
            }
            if visiting.contains(name) {
                visiting.push(name.clone());
                return Err(format!("import cycle {}", visiting.join(" -> ")));
            }
            let body = read(name)?;
            visiting.push(name.clone());
            self.visit(&body, visiting, done, read)
                .map_err(|e| format!("{}: {}", name, e))?;
            visiting.pop();
            done.insert(name.clone());
            self.files.push((name.clone(), body));
        }
        Ok(h)
    }

    fn check_header(&self, p: &mut Parser) -> Result<(), String> {
        if header(p)? != self.entry {
            return Err("module header differs from resolved imports".into());
        }
        Ok(())
    }

    fn check(
        &self,
        k: &mut Kernel,
        discovery: Option<super::Discovery>,
    ) -> Result<(HashMap<String, Exports>, usize), String> {
        let mut checked = HashMap::new();
        let mut projection = 0;
        for (name, text) in &self.files {
            let mut unit = Parser::new(text)?;
            unit.discovery = discovery;
            unit.prefix = format!("{}::", name);
            let h = header(&mut unit)?;
            unit.scope = bind(&h, &checked, k)?;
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
            projection += unit.projection;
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
        Ok((checked, projection))
    }

    pub fn checked(&self, budget: usize) -> Result<CheckedImports<'_>, String> {
        let mut kernel = Kernel::new(budget);
        let (checked, _) = self.check(&mut kernel, None)?;
        let scope = bind(&self.entry, &checked, &mut kernel)?;
        Ok(CheckedImports {
            source: self,
            kernel,
            scope,
        })
    }

    // Start only from a fresh kernel. Never capture a caller-supplied
    // signature, or a program, a producer or a declaration from the entry.
    pub fn for_proof(
        &self,
        p: &mut Parser,
        budget: usize,
    ) -> Result<(Kernel, CheckedImports<'_>), String> {
        let mut k = Kernel::new(budget);
        let projection = self.install(p, &mut k)?;
        let checked = CheckedImports {
            source: self,
            kernel: k.replay_fork(projection),
            scope: p.scope.clone(),
        };
        Ok((k, checked))
    }

    pub fn prepare(&self, p: &mut Parser, k: &mut Kernel) -> Result<(), String> {
        self.install(p, k).map(drop)
    }

    fn install(&self, p: &mut Parser, k: &mut Kernel) -> Result<usize, String> {
        let (mut checked, projection) = self.check(k, p.discovery)?;
        self.check_header(p)?;
        p.scope = bind(&self.entry, &checked, k)?;
        for name in &self.entry.opens {
            let unit = checked.remove(name).unwrap();
            p.objects.extend(unit.objects);
            let offset = p.program.clauses.len();
            p.program.clauses.extend(unit.program.clauses);
            for mut candidate in unit.program.candidates {
                candidate.clause += offset;
                p.program.candidates.push(candidate);
            }
        }
        Ok(projection)
    }
}

fn bind(
    h: &Header,
    checked: &HashMap<String, Exports>,
    k: &mut Kernel,
) -> Result<HashMap<String, String>, String> {
    let mut scope = HashMap::new();
    for name in &h.imports {
        let unit = checked
            .get(name)
            .ok_or_else(|| format!("unresolved import {}", name))?;
        for short in &unit.names {
            let full = format!("{}::{}", name, short);
            scope.insert(full.clone(), full);
        }
    }
    for name in &h.opens {
        for short in &checked[name].names {
            let full = format!("{}::{}", name, short);
            if k.lookup(short).is_ok() || scope.contains_key(short) {
                return Err(format!("ambiguous open name {} from {}", short, name));
            }
            scope.insert(short.clone(), full);
        }
    }
    Ok(scope)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf_parse::Discovery;

    fn discovery(src: &str) -> Parser {
        Parser::new(src).unwrap().with_discovery(Discovery {
            produce: |_, _, _| panic!("replay invoked a producer"),
            lower: |_, _, _, _, _, _| (),
        })
    }

    #[test]
    fn a_resolved_snapshot_cannot_be_rebound_to_a_different_header() {
        let source = "%import Lib. %synth goal : nat.";
        let modules = Modules::resolve("Main", source, |file| match file {
            "Base" => Ok("hidden = 7.".into()),
            "Lib" => Ok("%import Base. public = Base::hidden.".into()),
            _ => unreachable!(),
        })
        .unwrap();
        let replay = |src, proof| super::super::replay(&modules, src, proof, 100_000);
        assert_eq!(replay(source, "goal = Lib::public."), Ok(1));
        assert!(replay(source, "goal = Base::hidden.").is_err());
        assert!(replay("%import Base. %synth goal : nat.", "goal = Base::hidden.").is_err());
        assert!(replay(
            "%import Lib. %open Lib. %synth goal : nat.",
            "goal = public."
        )
        .is_err());
    }

    #[test]
    fn private_dependencies_and_entry_declarations_stay_scoped() {
        let source = "%import Lib. %synth goal : nat.";
        let load = |index: &str| {
            Modules::resolve("Main", source, |file| match file {
            "Base" => Ok(format!("k = {index}.")),
            "Lib" => Ok("%import Base. sized : nat -> type. entry : sized Base::k. forget : {0 n : nat} -> sized n -o nat.".into()),
            _ => unreachable!(),
        }).unwrap()
        };
        let modules = load("1");
        let mut p = discovery(source);
        p.scope.insert("Base::k".into(), "Base::k".into());
        let (mut k, imports) = modules.for_proof(&mut p, 100_000).unwrap();
        k.declare("extra", crate::lf::NAT, None).unwrap();
        for name in ["Base::k", "extra", "goal"] {
            let proof = format!("goal = {name}.");
            assert!(imports.clone().replay(source, &proof).is_err());
        }

        let proof = "goal = Lib::forget Lib::entry.";
        let graph = imports.clone().compile_proof(source, proof).unwrap();
        assert!(graph.contains("Base::k"));
        assert_eq!(imports.clone().replay(source, &graph), Ok(1));
        assert_eq!(
            imports.clone().compile_proof(source, &graph),
            Ok(graph.clone())
        );
        // A new revision changes the private definition but preserves its
        // type. It still accepts the text and rejects the old graph.
        let other = load("2");
        let revised = other.checked(100_000).unwrap();
        assert_eq!(revised.clone().replay(source, proof), Ok(1));
        assert!(revised.replay(source, &graph).is_err());
        assert_eq!(imports.replay(source, &graph), Ok(1));
    }

    #[test]
    fn imported_projection_preserves_the_standalone_fuel_boundary() {
        // Discovery normalizes alias domains to emit natural-number
        // guards. Verification never pays for this projection.
        let source = "%import A. %import B. %open B. %open A. %synth goal : nat.";
        let modules = Modules::resolve("Main", source, |file| match file {
            "Types" => Ok("alias : type = nat. p : nat -> type.".into()),
            "A" => Ok("%import Types. a : pi (w n : Types::alias). Types::p n.".into()),
            "B" => Ok("%import Types. b : pi (w n : Types::alias). Types::p n.".into()),
            _ => unreachable!(),
        })
        .unwrap();
        let proof = "goal = add 1 (mul 2 3).";
        let mut p = discovery(source);
        let (_, checked) = modules.for_proof(&mut p, 100_000).unwrap();
        let labels: Vec<_> = p.program.clauses.iter().map(|c| c.label.as_str()).collect();
        assert_eq!(labels, ["B::b", "A::a"]);
        let graph = checked.compile_proof(source, proof).unwrap();
        for certificate in [proof, &graph] {
            let mut failed = 0;
            let mut enough = 100_000;
            while enough - failed > 1 {
                let budget = (enough + failed) / 2;
                let verify = |imports: CheckedImports| imports.replay(source, certificate);
                let fresh = modules.checked(budget).and_then(verify);
                if let Ok((_, warm)) = modules.for_proof(&mut discovery(source), budget) {
                    assert_eq!(verify(warm), fresh, "budget {budget}");
                } else {
                    assert!(fresh.is_err());
                }
                if fresh.is_ok() {
                    enough = budget;
                } else {
                    failed = budget;
                }
            }
            assert!(enough < 100_000);
        }
    }
}
