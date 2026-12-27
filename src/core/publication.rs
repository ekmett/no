//! Export only marked LF implementations. The verifier supplies a separate
//! statement whose %synth slots fix each name, type and binding order.
use super::{evidence, ident, CheckedStatement, Declaration, HashSet, Kernel, Parser, Token};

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
}

// The selection follows source order. No graph node is allocated until
// every public implementation and the rest of the producer have checked.
pub(super) struct Publication {
    recipient: CheckedStatement,
    names: Vec<String>,
    skipped: Vec<String>,
}

impl Publication {
    pub(super) fn new(recipient: CheckedStatement) -> Self {
        Self {
            recipient,
            names: Vec::new(),
            skipped: Vec::new(),
        }
    }

    pub(super) fn mark(&self) -> (usize, usize) {
        (self.names.len(), self.skipped.len())
    }

    pub(super) fn restore(&mut self, (names, skipped): (usize, usize)) {
        self.names.truncate(names);
        self.skipped.truncate(skipped);
    }

    // An unmarked request reserves its spelling but never becomes an
    // assumption, a candidate, or a choice on the public search path.
    pub(super) fn select(&mut self, public: bool, declaration: &Declaration) -> bool {
        if public {
            self.names.push(match declaration {
                Declaration::Checked(name) => name.clone(),
                Declaration::Await(b) => b.name.clone(),
            });
        } else if let Declaration::Await(b) = declaration {
            self.skipped.push(b.name.clone());
        }
        public
    }

    pub(super) fn finish(&mut self, input: &mut Parser, k: &mut Kernel) -> Result<String, String> {
        let mut reserved = HashSet::new();
        for name in &self.skipped {
            k.tick()?;
            if !reserved.insert(name) || k.declared(name) || input.rules.contains(name) {
                return Err(format!("duplicate LF name {name}"));
            }
        }
        input.lower_search(k)?;
        if self.names.is_empty() {
            return Err("no public implementations".into());
        }
        let mut graph = evidence::Graph::new(&input.scope);
        for name in &self.names {
            k.tick()?;
            let id = k.lookup(name)?;
            let ty = k.constant_type(id);
            let term = k.definition(id).ok_or("missing public implementation")?;
            graph.binding(k, &format!("bind {name}"), ty, term)?;
        }
        // Every transitive dependency must resolve in the independently
        // checked recipient. A mismatch rejects this complete path.
        self.recipient.check_publication(&graph.text, k)?;
        Ok(graph.text)
    }
}
