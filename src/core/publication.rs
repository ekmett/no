//! Export only marked LF implementations. The verifier supplies a separate
//! statement whose %synth slots fix each name, type and binding order.
use super::{evidence, ident, Declaration, HashSet, Kernel, Modules, Parser, Token};

// A declaration named public is still an ordinary constant, including
// the equation immediately following its own type signature.
pub(super) fn mark(tokens: &mut [Token]) {
    let mut first = 0;
    let mut named_public = false;
    let mut depth = 0;
    let mut equation = false;
    for end in 0..tokens.len() {
        let token = &tokens[end];
        if token.starts_locals() {
            depth += 1;
        } else if token.ends_locals() {
            depth -= 1;
        } else if depth == 0 && token.text == "=" {
            equation = true;
        }
        if !token.ends_declaration() {
            continue;
        }
        if first + 1 < end && tokens[first].text == "public" {
            let next = &tokens[first + 1].text;
            tokens[first].public_marker = next == "%synth"
                || (ident(next) && (!named_public || tokens[first + 2].text == ":"));
        }
        let site = first + usize::from(tokens[first].public_marker);
        named_public = site + 1 < end
            && tokens[site].text == "public"
            && tokens[site + 1].text == ":"
            && !equation;
        equation = false;
        first = end + 1;
    }
}

impl Parser {
    // A split equation can mark either its signature or its body.
    pub(super) fn publishes(&self, first: usize) -> bool {
        self.tokens[first].public_marker
            || self.tokens[first..self.at]
                .windows(2)
                .any(|ts| ts[0].ends_declaration() && ts[1].public_marker)
    }

    /// Produce a checked graph for a *different* source, owned by the
    /// recipient. Private searches do not install new assumptions.
    pub fn publish(
        mut self,
        mut k: Kernel,
        verifier: &Modules,
        signature: &str,
        budget: usize,
    ) -> Result<String, String> {
        let mut graph = evidence::Graph::new(&self.scope);
        let mut skipped = HashSet::new();
        let mut count = 0;
        while !self.peek().is_empty() {
            let first = self.at;
            let declaration = self.start(&mut k)?;
            if !self.publishes(first) {
                if let Declaration::Await(b) = declaration {
                    // Keep the name reserved but never make an unproved
                    // request available to the kernel or to synthesis.
                    if !skipped.insert(b.name.clone()) {
                        return Err(format!("duplicate LF name {}", b.name));
                    }
                }
                continue;
            }
            let name = match declaration {
                Declaration::Checked(name) => name,
                Declaration::Await(b) => {
                    let (term, text) = self.discover(&mut k, &b, None)?;
                    self.finish(&mut k, &b, term, &text)?;
                    b.name
                }
            };
            let id = k.lookup(&name)?;
            let ty = k.constant_type(id);
            let term = k.definition(id).ok_or("missing public implementation")?;
            graph.binding(&mut k, &format!("bind {name}"), ty, term)?;
            count += 1;
        }
        if let Some(name) = skipped
            .iter()
            .filter(|s| k.declared(s) || self.rules.contains(*s))
            .min()
        {
            return Err(format!("duplicate LF name {name}"));
        }
        self.lower_search(&mut k)?;
        if count == 0 {
            return Err("no public implementations".into());
        }
        // Graph::root records transitive definition bodies. Resolve
        // every dependency independently against the recipient's files
        // and compare the complete canonical encoding before any output.
        super::replay(verifier, signature, &graph.text, budget)
            .map_err(|_| "public implementations do not match supplied signature")?;
        Ok(graph.text)
    }
}
