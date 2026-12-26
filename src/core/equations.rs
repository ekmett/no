//! Adjacent equations and lexically scoped, transparent local definitions.
use super::{ident, Comma, HashMap, HashSet, Id, Kernel, Parser, Token};
use std::ops::Range;

impl Parser {
    pub(super) fn continues_signature(&self, first: usize, next: usize) -> bool {
        let first = first + usize::from(self.tokens[first].public_marker);
        let next = next + usize::from(self.tokens[next].public_marker);
        ident(&self.tokens[first].text)
            && self.tokens[first + 1].text == ":"
            && self.tokens[first].text == self.tokens[next].text
            && self.tokens[next + 1].text != ":"
    }

    // The signature is already parsed. Do not declare its name before
    // reading the equation, even when the proposed body is ill typed.
    pub(super) fn equation(&mut self, site: usize) -> Result<Option<Range<usize>>, String> {
        if self.eat("=") {
            return Ok(Some(self.at..self.at));
        }
        if self.peek() != "."
            || !self.tokens[self.at].is_virtual()
            || !self.continues_signature(site, self.at + 1)
        {
            return Ok(None);
        }
        self.at += 1;
        if self.tokens[self.at].public_marker {
            if site > 0 && self.tokens[site - 1].public_marker {
                return Err("duplicate public modifier".into());
            }
            self.at += 1;
        }
        self.tokens[self.at].local = Some(site);
        self.at += 1;
        self.equation_args().map(Some)
    }

    pub(super) fn equation_args(&mut self) -> Result<Range<usize>, String> {
        let first = self.at;
        let mut names = HashSet::new();
        while self.peek() != "=" {
            let name = self.name()?;
            if !names.insert(name.clone()) {
                return Err(format!("duplicate equation argument {name}"));
            }
            self.tokens[self.at - 1].local = Some(self.at - 1);
        }
        let end = self.at;
        self.expect("=")?;
        Ok(first..end)
    }

    pub(super) fn rhs(
        &mut self,
        k: &mut Kernel,
        args: Range<usize>,
        outer: bool,
    ) -> Result<Id, String> {
        let base = self.locals.len();
        let inferred = self
            .inferred
            .iter()
            .filter(|_| self.blocks.scopes.is_empty());
        for site in inferred.map(|&(i, _)| i).chain(args) {
            self.locals
                .push((self.tokens[site].text.clone(), Some(site)));
        }
        let mut t = self.equation_body(k, outer)?;
        while self.locals.len() > base {
            let (name, _) = self.locals.pop().unwrap();
            t = k.lambda(name, t);
        }
        Ok(t)
    }
}

impl Token {
    pub fn starts_locals(&self) -> bool {
        self.is_virtual() && self.text == "%locals"
    }

    pub fn ends_locals(&self) -> bool {
        self.is_virtual() && self.text == "%done"
    }
}

struct Scope {
    depth: usize,
    names: HashMap<String, (usize, Id)>,
}

// Index layout once, including when resuming an unparsed statement
// suffix. A nested let cannot steal the enclosing equation's where.
#[derive(Default)]
pub(super) struct Blocks {
    heads: HashMap<usize, Vec<usize>>,
    clauses: HashMap<usize, usize>,
    scopes: Vec<Scope>,
}

impl Blocks {
    // A local named public can have its own split signature. Only an
    // unfinished signature consumes the following equation in that case.
    fn head(tokens: &mut [Token], site: usize, continuation: bool) -> usize {
        if !continuation && tokens[site].text == "public" && ident(&tokens[site + 1].text) {
            tokens[site].public_marker = true;
            site + 1
        } else {
            site
        }
    }

    pub(super) fn index(tokens: &mut [Token]) -> Self {
        let mut result = Self::default();
        let mut stack = Vec::new();
        let mut equals = None;
        for i in 0..tokens.len() {
            let t = &tokens[i];
            if t.starts_locals() {
                let keyword = i - 1;
                if tokens[keyword].text == "where" {
                    if let Some(eq) = equals {
                        result.clauses.insert(eq, keyword);
                    }
                }
                result
                    .heads
                    .insert(keyword, vec![Self::head(tokens, i + 1, false)]);
                stack.push((keyword, equals.take()));
            } else if t.ends_locals() {
                equals = stack.pop().and_then(|(_, outer)| outer);
            } else if t.is_virtual() && t.text == "." {
                if let Some(&(keyword, _)) = stack.last() {
                    if !tokens[i + 1].ends_locals() {
                        let group = result.heads.get_mut(&keyword).unwrap();
                        let last = *group.last().unwrap();
                        let split = equals.is_none()
                            && tokens[last].text == "public"
                            && tokens[last + 1].text == ":";
                        group.push(Self::head(tokens, i + 1, split));
                    }
                }
                equals = None;
            } else if t.text == "=" {
                equals = Some(i);
            }
        }
        result
    }

    pub(super) fn clear_scopes(&mut self) {
        self.scopes.clear();
    }
}

impl Parser {
    // An alias introduces no de Bruijn level. A lambda or case binder
    // introduced since the alias takes priority on a spelling collision.
    pub(super) fn alias(&self, name: &str) -> Option<(usize, Id)> {
        for scope in self.blocks.scopes.iter().rev() {
            if let Some(&binding) = scope.names.get(name) {
                return (!self.locals[scope.depth..].iter().any(|(n, _)| n == name))
                    .then_some(binding);
            }
        }
        None
    }

    pub(super) fn equation_body(&mut self, k: &mut Kernel, outer: bool) -> Result<Id, String> {
        match self.blocks.clauses.get(&(self.at - 1)) {
            Some(&keyword) => self.local_group(k, keyword, outer, Comma::Free),
            None => self.expr(k),
        }
    }

    pub(super) fn local_group(
        &mut self,
        k: &mut Kernel,
        keyword: usize,
        outer: bool,
        enclosing: Comma,
    ) -> Result<Id, String> {
        if self.blocks.scopes.len() >= crate::lf::MAX_CHECK_DEPTH {
            return Err("local definitions nested too deeply".into());
        }
        let mut scope = Scope {
            depth: self.locals.len(),
            names: HashMap::new(),
        };
        let mut signature = None;
        for &site in &self.blocks.heads[&keyword] {
            k.tick()?;
            if signature
                .take()
                .is_some_and(|first| self.continues_signature(first, site))
            {
                continue;
            }
            let name = &self.tokens[site].text;
            if !ident(name) || !name.as_bytes()[0].is_ascii_lowercase() {
                self.at = site;
                return Err(format!(
                    "expected a local name, found {}",
                    self.tokens[site].describe()
                ));
            }
            if self.tokens[site + 1].text == ":" {
                signature = Some(site);
            }
            let key = k.symbol(name.clone());
            if self.tokens[site - 1].public_marker {
                if !outer || !self.prefix.is_empty() || self.prelude {
                    self.at = site - 1;
                    return Err("public local requires a queried family's trailing where".into());
                }
                self.bindings.public.insert(key, site);
            }
            if scope.names.insert(name.clone(), (site, key)).is_some() {
                self.at = site + 1;
                return Err(format!("duplicate local definition {name}"));
            }
            self.tokens[site].local = Some(site);
        }
        self.blocks.scopes.push(scope);

        // For where, parse the RHS first with every alias in scope.
        // Its lambda binders have been popped before parsing the group.
        let rhs = if self.tokens[keyword].text == "where" {
            Some(self.expr(k)?)
        } else {
            None
        };
        if outer && !self.bindings.public.is_empty() {
            let conflict = |name: &str| {
                if self
                    .alias(name)
                    .is_some_and(|(_, key)| self.bindings.public.contains_key(&key))
                {
                    Err(format!("public local {name} shadows an equation parameter"))
                } else {
                    Ok(())
                }
            };
            for (name, _) in &self.locals {
                k.tick()?;
                conflict(name)?;
            }
            let mut t = rhs.unwrap();
            while let super::Node::Lam(i, body) = k.node(t) {
                k.tick()?;
                conflict(k.binder_name(i))?;
                t = body;
            }
        }
        if self.at != keyword {
            return Err("expected local definition block".into());
        }
        self.at += 2; // keyword and the layout opener
        let mut defs = Vec::new();
        while !self.tokens[self.at].ends_locals() {
            if self.tokens[self.at].public_marker {
                self.at += 1;
            }
            let site = self.at;
            let name = self.constant_name()?;
            let Some(&(owner, key)) = self.blocks.scopes.last().unwrap().names.get(&name) else {
                return Err("expected a local declaration boundary".into());
            };
            if owner != site {
                return Err(format!("duplicate local definition {name}"));
            }
            let (ty, args) = if self.eat(":") {
                let ty = self.expr(k)?;
                let args = self
                    .equation(site)?
                    .ok_or_else(|| format!("missing local equation for {name}"))?;
                (Some(ty), args)
            } else {
                if !self.eat("=") {
                    return Err(format!(
                        "named equation arguments require a signature for {name}"
                    ));
                }
                (None, self.at..self.at)
            };
            let value = self.rhs(k, args, false)?;
            self.expect(".")?;
            defs.push(crate::elab::LocalDef { key, ty, value });
        }
        self.at += 1;
        let body = match rhs {
            Some(value) => value,
            None => {
                self.expect("in")?;
                // The body continues the enclosing expression. Definitions
                // above are separate statements with their own boundaries.
                self.expr_until(k, enclosing)?
            }
        };
        self.blocks.scopes.pop();
        Ok(self.bindings.group(k, defs, body))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf::Interrupt;
    use crate::lf_parse::{Modules, Prefix};

    #[test]
    fn public_where_retains_lexical_sites_and_graph() -> Result<(), String> {
        let source = "digit : nat -> type\ndigit x = lt square cap\n  where\n    public square : nat\n    square = mul x x\n    public cap = let square = 10 in square\n%query digit public 2";
        let mut p = Parser::new(source)?;
        p.run(&mut Kernel::new(100_000), false)?;
        let q = &p.program.queries[0];
        assert_eq!(q.public_positions(), &[0]);
        let locals = p.program.public_locals(q);
        assert_eq!(locals.len(), 2);
        for (field, name) in locals.iter().zip(["square", "cap"]) {
            assert_eq!(field.name, name);
            assert_eq!(&source[field.span.clone()], name);
            assert_eq!(
                field.span.start,
                source.find(&format!("public {name}")).unwrap() + 7
            );
        }
        let names: Vec<_> = p.tokens.iter().filter(|t| t.text == "square").collect();
        assert_eq!(names[0].local, names[1].local);
        assert_eq!(names[1].local, names[2].local);
        assert_ne!(names[1].local, names[3].local);
        assert_eq!(names[3].local, names[4].local);
        let bare = source.replace("public ", "");
        let proof = "%check decide : digit 2";
        let modules = Modules::default();
        let graph = super::super::compile_proof(&modules, &bare, proof, 100_000)?;
        assert_eq!(
            super::super::compile_proof(&modules, source, proof, 100_000)?,
            graph
        );
        assert_eq!(super::super::replay(&modules, source, &graph, 100_000)?, 1);
        Ok(())
    }

    #[test]
    fn public_where_is_contextual_and_checked() -> Result<(), String> {
        for source in [
            "p : nat -> type\np x = lt x k\n  where public k = 3\n%query p X",
            "p : int -> type\np x = int_lt k x\n  where public k : int = -2\n%query p 1",
            "p : nat -> type\np x = lt x k\n  where\n    public : nat = 1\n    public k = add public public\n%query p X",
            "p : nat -> type\np x = lt x public\n  where public = 2\n%query p X",
            "p : nat -> type\np x = lt (public x) 2\n  where\n    public : nat -> nat\n    public n = n\n%query p X",
        ] {
            Parser::new(source)?.run(&mut Kernel::new(100_000), false)?;
        }
        for source in [
            "p : nat -> type\np x = lt x 3\n  where public x = 2\n%query p 1",
            "p : nat -> type = x => lt x 3\n  where public x = 2\n%query p 1",
            "p : nat -> type\np x = let public y = x in lt y 3\n%query p 1",
            "p : nat -> type\np x = lt y 3\n  where\n    y = z\n      where public z = x\n%query p 1",
            "p : nat -> type\np x = lt (f x) 3\n  where public f : nat -> nat = n => n\n%query p 1",
            "p : nat -> type\np x = lt x 3\n  where public t = nat\n%query p 1",
            "p : nat -> type\np x = lt x y\n  where\n    public y : nat\n    public y = 3\n%query p 1",
            "p : nat -> type\np x = lt x y\n  where public y = 3\nq : nat -> type = p\n%query q 1",
            "p : nat -> type\np x = lt x 3\n  where public y = let f : nat -o nat = n => 0 in 2\n%query p 1",
        ] {
            assert!(Parser::new(source)?.run(&mut Kernel::new(100_000),false).is_err(),"{source}");
        }
        Ok(())
    }

    #[test]
    fn adjacent_equation_checks_before_registration() -> Result<(), String> {
        for source in [
            "bad : nat\nbad = bad",
            "bad : nat -> nat\nbad x = bad x",
            "bad : nat -o nat\nbad x = 0",
            "bad : nat -> nat -> nat\nbad x x = x",
            "bad : void\nbad = 0",
            "bad : nat\nbad x",
            "bad : Missing\nbad = 1",
        ] {
            let mut k = Kernel::new(10000);
            let mut p = Parser::new(&format!("{source}\nlater = 1"))?;
            assert!(p.decl(&mut k).is_err(), "{source}");
            assert!(!k.declared("bad"));
            p.recover(0);
            assert_eq!(p.peek(), "later");
        }
        Ok(())
    }

    #[test]
    fn signatures_inline_and_split() -> Result<(), String> {
        let mut k = Kernel::new(10000);
        let mut p = Parser::new("opaque : type\nplus : nat -> nat -> nat\n# equation\nplus x y = add x y\n\
            id : A -> A\nid x = x\nanswer : nat\nanswer = plus 40 (id 2)\ninline : nat = answer\n%norm inline : nat")?;
        assert_eq!(p.decl(&mut k)?, "opaque");
        let first = p.at;
        assert_eq!(p.decl(&mut k)?, "plus");
        let equation = p.tokens.iter().position(|t| t.line == 4).unwrap();
        assert_eq!(p.tokens[equation].local, Some(first));
        assert_eq!(p.tokens[equation + 5].local, Some(equation + 1));
        assert_eq!(p.tokens[equation + 6].local, Some(equation + 2));
        assert_eq!(p.decl(&mut k)?, "id");
        assert_eq!(p.decl(&mut k)?, "answer");
        assert_eq!(p.decl(&mut k)?, "inline");
        assert_eq!(p.decl(&mut k)?, "%norm = 42");
        Ok(())
    }

    #[test]
    fn where_sees_the_argument_but_not_the_rhs_lambda() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new(
            "both : nat -> nat -> nat\nboth x = x => let inner = x in add outer inner\n  where\n    outer = add x 1\n%norm both 3 7 : nat"
        )?;
        p.decl(&mut k)?;
        assert_eq!(p.decl(&mut k)?, "%norm = 11");
        let xs: Vec<_> = p
            .tokens
            .iter()
            .enumerate()
            .filter(|(_, t)| t.text == "x")
            .collect();
        assert_eq!(xs[2].1.local, Some(xs[1].0));
        assert_eq!(xs[3].1.local, Some(xs[0].0));
        assert!(!k.declared("outer") && !k.declared("inner"));
        let mut bad = Parser::new("bad : nat -> nat = x => y\n  where\n    y = x")?;
        assert!(bad.decl(&mut k).unwrap_err().contains("unknown LF name x"));
        Ok(())
    }

    #[test]
    fn local_functions_and_forward_references_share_their_definition_site() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new(
            "s : nat -> nat -> nat\ns a b = sum\n  where\n    sum = add (sq a) (sq b)\n    sq : nat -> nat\n    sq x = mul x x\n%norm s 3 4 : nat"
        )?;
        p.decl(&mut k)?;
        assert_eq!(p.decl(&mut k)?, "%norm = 25");
        let site = p.tokens.iter().position(|t| t.line == 5).unwrap();
        assert!(p
            .tokens
            .iter()
            .filter(|t| t.text == "sq")
            .all(|t| t.local == Some(site)));
        Ok(())
    }

    #[test]
    fn reject_invalid_local_groups_even_if_unused() -> Result<(), String> {
        for source in [
            "f = let y = y in 1",
            "f = let x : void in 1",
            "f = let x = y\n        y = x\n    in 1",
            "f = let x : nat = 1\n        x = 2\n    in 1",
            "f = let x = 1\n        x = 2\n    in 1",
            "f = 1\n  where\n    x : void = 0",
        ] {
            let mut k = Kernel::new(100_000);
            let mut p = Parser::new(source)?;
            assert!(p.decl(&mut k).is_err(), "{source}");
            assert!(!k.declared("f"));
        }
        Ok(())
    }

    #[test]
    fn appending_an_equation_invalidates_the_old_signature() -> Result<(), String> {
        let mut p = Parser::new("keep = 1\nf : nat")?;
        let stop = Interrupt::default();
        let mut prefix = Prefix::prepare(&mut p, &Modules::default(), &stop)?;
        prefix.check(&mut p)?;
        prefix.check(&mut p)?;
        let prefix = prefix.finish(&mut p);
        let mut q = Parser::new("keep = 1\nf : nat\nf = f")?;
        let mut resumed = prefix.resume(&mut q, p.at);
        assert!(resumed.kernel().declared("keep"));
        assert!(!resumed.kernel().declared("f"));
        resumed.check(&mut q)?;
        assert!(resumed.check(&mut q).is_err());
        assert!(!resumed.kernel().declared("f"));
        Ok(())
    }
}
