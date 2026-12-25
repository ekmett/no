use std::collections::HashMap;
use std::sync::Arc;

// Source declarations, generated queries and optimization laws resolve
// names through the same snapshot, including only direct imports.
pub type Scope = Arc<HashMap<String, String>>;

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
