//! Build a public signature by checking ordinary source declarations.
//! A library has no discovery callbacks or permission to open imports.
use super::{HashMap, Id, Kernel, Node, Parser, TYPE};
use crate::frontend::{Clause, Term};
pub(super) use crate::lf::Library;

fn bootstrap(units: &str, fuel: usize) -> Result<Kernel, String> {
    let mut k = Kernel::primitives();
    Parser::new(units)?.run(&mut k, false)?;
    Ok(k.begin(fuel))
}

impl Kernel {
    /// A checked declaration of the constraints library in this source scope.
    /// An unrelated declaration with the same spelling has no such identity.
    pub fn constraint(&self, short: &str) -> Option<Id> {
        if !self.using(Library::Constraints) {
            return None;
        }
        self.library(Library::Constraints)?.get(short).copied()
    }

    pub fn new(fuel: usize) -> Self {
        bootstrap(include_str!("units.no"), fuel).expect("invalid bundled units")
    }
}

fn names(clause: &mut Clause, mut visit: impl FnMut(Option<usize>, &mut String)) {
    visit(None, &mut clause.name);
    for (i, term) in clause.nodes.iter_mut().enumerate() {
        if let Term::Call(name, _) | Term::Atom(_, name) = term {
            visit(Some(i), name);
        }
    }
}

// Opening an imported library can shorten a call in an earlier clause.
pub(super) struct Rename {
    index: usize,
    node: Option<usize>,
    lib: Library,
}

impl Rename {
    pub(super) fn undo(self, clauses: &mut [Clause]) {
        let clause = &mut clauses[self.index];
        let name = match self.node {
            None => &mut clause.name,
            Some(i) => match &mut clause.nodes[i] {
                Term::Call(name, _) | Term::Atom(_, name) => name,
                _ => unreachable!("library name was projected before rollback"),
            },
        };
        name.insert_str(0, self.lib.prefix());
    }
}

impl Parser {
    // A module's aliases disappear when that file closes. Keep their
    // declaration identities until the entry opens the same bundle.
    pub(super) fn qualify(&mut self, k: &Kernel) {
        if !self.prefix.is_empty() {
            names(self.program.clauses.last_mut().unwrap(), |_, name| {
                if let Some(full) = k.projected_name(name) {
                    *name = full.to_owned();
                }
            });
        }
    }

    // Install privately once. Reopening checks the caller's own scope,
    // including generated eliminators and reserved search names.
    pub(super) fn load(&mut self, k: &mut Kernel, lib: Library) -> Result<(), String> {
        if k.using(lib) {
            return Ok(());
        }
        let mark = k.mark();
        let clauses = self.program.clauses.len();
        let offers = self.program.offers.len();
        let objects = self.objects.len();
        let result = (|| {
            if lib.projects() {
                self.load(k, Library::Lists)?;
            }
            if k.library(lib).is_none() {
                let text = match lib {
                    Library::Lists => include_str!("lists.no"),
                    Library::Foundation => include_str!("foundation.no"),
                    Library::Constraints => include_str!("constraints.no"),
                    Library::Relations => include_str!("relations.no"),
                };
                let mut parser = Self::new(text)?;
                parser.prefix = lib.prefix().into();
                parser.run(k, false)?;
                let aliases = parser
                    .scope
                    .iter()
                    .map(|(short, full)| Ok((short.clone(), k.lookup(full)?)))
                    .collect::<Result<HashMap<_, _>, String>>()?;
                let checked = |name: &str| {
                    aliases
                        .get(name)
                        .copied()
                        .ok_or_else(|| format!("missing bundled declaration {name}"))
                };
                match lib {
                    Library::Lists => k.install_lists(checked("nil")?, checked("cons")?),
                    Library::Foundation => {
                        k.install_quotient(checked("lift")?, checked("classOf")?)
                    }
                    Library::Constraints | Library::Relations => (),
                }
                k.register_library(lib, aliases);
            }
            let aliases = k.library(lib).unwrap();
            if let Some(name) = aliases
                .keys()
                .filter(|name| {
                    k.declared(name) || self.scope.contains_key(*name) || self.rules.contains(*name)
                })
                .min()
            {
                return Err(format!("duplicate LF name {name}"));
            }
            k.activate(lib);
            self.check_heads(k)?;
            if lib.projects() && self.discovery.is_some() && self.prefix.is_empty() {
                self.project_library(k, lib)?;
            }
            Ok(())
        })();
        if result.is_err() {
            let rejected = &self.objects[objects..];
            self.program.resolution.retain(|_, ids| {
                ids.retain(|id| !rejected.contains(id));
                !ids.is_empty()
            });
            self.objects.truncate(objects);
            self.program.clauses.truncate(clauses);
            self.program.offers.truncate(offers);
            k.discard_failed(mark);
        }
        result
    }

    // Project once at the entry, in declaration order, even when
    // several imported modules depend on the same checked signature.
    fn project_library(&mut self, k: &mut Kernel, lib: Library) -> Result<(), String> {
        let start = self.program.clauses.len();
        let mut ids: Vec<_> = k.library(lib).unwrap().values().copied().collect();
        ids.sort_unstable();
        for id in ids {
            let ty = k.constant_type(id);
            let mut result = ty;
            while let Node::Pi(_, _, body, _) = k.node(result) {
                result = body;
            }
            if result != TYPE {
                let label = k.spelling(id).unwrap().to_owned();
                self.register(k, &label, ty, id, 0)?;
            }
        }
        let aliases = k.library(lib).unwrap();
        for (index, clause) in self.program.clauses[..start].iter_mut().enumerate() {
            names(clause, |node, name| {
                if let Some(short) = name.strip_prefix(lib.prefix()) {
                    if aliases
                        .get(short)
                        .is_some_and(|&id| k.lookup(name) == Ok(id))
                    {
                        self.journal.renames.push(Rename { index, node, lib });
                        name.drain(..lib.prefix().len());
                    }
                }
            });
        }
        if lib == Library::Constraints {
            self.program.constraint_clauses = start..self.program.clauses.len();
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf_parse::{compile_proof, replay, Modules};

    #[test]
    fn bootstrap_checks_definition_bodies() {
        let good = "copy : nat -o nat = x => x";
        let mut k = bootstrap(good, 1).unwrap();
        assert!(k.declared("copy"));
        k.tick().unwrap();
        assert!(k.tick().is_err());
        let bad = "copy : nat -o nat = x => 0";
        assert!(bootstrap(bad, 1).is_err());
    }

    #[test]
    fn failed_installation_spends_its_budget() {
        let mut k = Kernel::new(1);
        let mut p = Parser::new("%use lists").unwrap();
        assert!(p.run(&mut k, false).is_err());
        assert!(!k.declared("list"));
        assert!(k.tick().is_err());
    }

    #[test]
    fn failed_dependency_open_is_atomic() {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new("apart : nat\n%use constraints").unwrap();
        assert!(p.run(&mut k, false).is_err());
        assert!(!k.declared("list"));
        assert!(k.list_ops().is_none() && k.constraint("apart").is_none());
        assert!(k.declared("apart"));
    }

    #[test]
    fn replay_uses_the_checked_library_signature() {
        let modules = Modules::default();
        let source = "%use lists\n%use foundation\n%synth proof : eq (list ()) [unit] [unit]";
        let proof = "proof = refl (list ()) [unit]";
        let graph = compile_proof(&modules, source, proof, 100_000).unwrap();
        let reordered =
            "%use foundation\n%use lists\n%use lists\n%synth proof : eq (list ()) [unit] [unit]";
        assert_eq!(
            compile_proof(&modules, reordered, &graph, 100_000),
            Ok(graph.clone())
        );
        let changed = "%use lists\n%use foundation\n%synth proof : eq (list ()) [unit] []";
        assert!(replay(&modules, changed, &graph, 100_000).is_err());
    }
}
