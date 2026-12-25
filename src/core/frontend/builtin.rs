//! Search primitives are fallbacks. Resolve them once, including bare
//! names used as callbacks. A declared LF name stays a regular call in
//! every consumer, and generated guards refer directly to the primitive.
use super::Kernel;

// Internal connectives never participate in source name resolution.
pub const NEGATE: &str = "$not";
pub const BOTH: &str = "$both";
pub const INPUT_DOMAIN: &str = "$input_domain";

// '$' cannot occur in a source identifier. Keep the internal identity and
// the original spelling for answers and evidence in the same table.
macro_rules! primitives {
    ($($id:ident = $name:literal),* $(,)?) => {
        $(pub const $id: &str = concat!("$", $name);)*

        pub(super) fn resolve<'a>(k: &Kernel, name: &'a str) -> &'a str {
            match name {
                $($name if !k.declared(name) => $id,)*
                _ => name,
            }
        }

        pub fn spelling(name: &str) -> &str {
            match name {
                $($id => $name,)*
                _ => name,
            }
        }
    }
}

primitives! {
    REIFY = "reify",
    OFFER = "offer",
    NATURAL = "natural",
    BETWEEN = "between",
    NEQ = "neq",
    LABEL = "label",
    MOD = "mod",
    PERMUTATION = "permutation",
    ALL_DISTINCT = "all_distinct",
    COLUMN = "column",
    BOXES = "boxes",
    LENGTH = "length",
    ARRAY = "array",
    NTH = "nth",
}
