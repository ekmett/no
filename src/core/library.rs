//! Build a public signature by checking ordinary source declarations.
//! A library has no discovery callbacks or permission to open imports.
use super::{Kernel, Parser};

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

pub(super) enum Library {
    Lists,
    Foundation,
}

impl Parser {
    // Use the caller's opened names and reserved rule labels. Grant
    // notation or a reduction rule only after the whole file checks.
    pub(super) fn load(&self, k: &mut Kernel, lib: Library) -> Result<(), String> {
        let text = match lib {
            Library::Lists if k.list_ops().is_some() => return Ok(()),
            Library::Foundation if k.has_quotient() => return Ok(()),
            Library::Lists => include_str!("lists.no"),
            Library::Foundation => include_str!("foundation.no"),
        };
        let mut parser = Self::new(text)?;
        parser.scope = self.scope.clone();
        parser.rules = self.rules.clone();
        parser.search_heads = self.search_heads.clone();
        let mark = k.mark();
        let result = parser.run(k, false).and_then(|()| {
            match lib {
                Library::Lists => k.install_lists(k.lookup("nil")?, k.lookup("cons")?),
                Library::Foundation => k.install_quotient(k.lookup("lift")?, k.lookup("classOf")?),
            }
            Ok(())
        });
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
