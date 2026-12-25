//! Build a public signature by checking ordinary source declarations.
//! A library has no discovery callbacks or permission to open imports.
use super::{HashMap, Kernel, Parser};
pub(super) use crate::lf::Library;

fn bootstrap(units: &str, fuel: usize) -> Result<Kernel, String> {
    let mut k = Kernel::primitives();
    Parser::new(units)?.run(&mut k, false)?;
    Ok(k.begin(fuel))
}

impl Kernel {
    pub fn new(fuel: usize) -> Self {
        bootstrap(include_str!("units.no"), fuel).expect("invalid bundled units")
    }
}

impl Parser {
    // Install privately once. Reopening checks the caller's own scope,
    // including generated eliminators and reserved search names.
    pub(super) fn load(&self, k: &mut Kernel, lib: Library) -> Result<(), String> {
        if k.using(lib) {
            return Ok(());
        }
        let mark = k.mark();
        let result = (|| {
            if k.library(lib).is_none() {
                let text = match lib {
                    Library::Lists => include_str!("lists.no"),
                    Library::Foundation => include_str!("foundation.no"),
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
            self.check_heads(k)
        })();
        if result.is_err() {
            k.discard_failed(mark);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf_parse::{compile_proof, replay, Modules};

    #[test]
    fn bootstrap_checks_definition_bodies() {
        let good = "copy : nat -o nat = x => x.";
        let mut k = bootstrap(good, 1).unwrap();
        assert!(k.declared("copy"));
        k.tick().unwrap();
        assert!(k.tick().is_err());
        let bad = "copy : nat -o nat = x => 0.";
        assert!(bootstrap(bad, 1).is_err());
    }

    #[test]
    fn failed_installation_spends_its_budget() {
        let mut k = Kernel::new(1);
        let mut p = Parser::new("%use lists.").unwrap();
        assert!(p.run(&mut k, false).is_err());
        assert!(!k.declared("list"));
        assert!(k.tick().is_err());
    }

    #[test]
    fn replay_uses_the_checked_library_signature() {
        let modules = Modules::default();
        let source = "%use lists. %use foundation. %synth proof : eq (list ()) [unit] [unit].";
        let proof = "proof = refl (list ()) [unit].";
        let graph = compile_proof(&modules, source, proof, 100_000).unwrap();
        let reordered =
            "%use foundation. %use lists. %use lists. %synth proof : eq (list ()) [unit] [unit].";
        assert_eq!(
            compile_proof(&modules, reordered, &graph, 100_000),
            Ok(graph.clone())
        );
        let changed = "%use lists. %use foundation. %synth proof : eq (list ()) [unit] [].";
        assert!(replay(&modules, changed, &graph, 100_000).is_err());
    }
}
