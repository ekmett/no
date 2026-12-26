use std::collections::{HashMap, HashSet};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

// Source declarations, generated queries and optimization laws resolve
// names through the same snapshot, including only direct imports.
pub type Scope = Arc<Symbols>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Symbols {
    names: HashMap<String, String>,
    // An instance-only file has no declarations to put in names. Keep
    // module visibility separate from every source and graph spelling.
    modules: HashSet<String>,
}

impl Symbols {
    pub(crate) fn include(&mut self, name: &str) {
        self.modules.insert(format!("{name}::"));
    }
}

impl Deref for Symbols {
    type Target = HashMap<String, String>;

    fn deref(&self) -> &Self::Target {
        &self.names
    }
}

impl DerefMut for Symbols {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.names
    }
}

pub(crate) fn module_visible(scope: &Scope, prefix: &str) -> bool {
    prefix.is_empty() || scope.modules.contains(prefix)
}

pub(crate) fn resolve<'a>(scope: &'a Scope, name: &'a str) -> Option<&'a str> {
    match scope.get(name) {
        Some(full) => Some(full),
        None if name.contains("::") => None,
        None => Some(name),
    }
}

pub(crate) fn visible(scope: &Scope, name: &str) -> bool {
    resolve(scope, name) == Some(name)
}

// Graph constants are declaration identities. A private dependency can
// occur under a public declaration, but a short alias is never an identity.
pub(crate) fn graph_visible(scope: &Scope, name: &str) -> Result<bool, String> {
    match resolve(scope, name) {
        Some(full) if full != name => Err(format!("expected qualified LF graph name {full}")),
        resolved => Ok(resolved.is_some()),
    }
}
