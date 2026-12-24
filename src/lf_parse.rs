//! Surface LF. Resolve binders to de Bruijn indices during parsing.
use crate::lf::{Id, Kernel, Node, KIND, TYPE};
use crate::usage::Qty;

struct Token {
    text: String,
    line: usize,
}
pub struct Parser {
    tokens: Vec<Token>,
    at: usize,
    locals: Vec<String>,
}
fn ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && (b[0].is_ascii_alphabetic() || b[0] == b'_')
        && !matches!(
            s,
            "type"
                | "pi"
                | "fn"
                | "Not"
                | "cut"
                | "fst"
                | "snd"
                | "sig"
                | "def"
                | "check"
                | "counter"
                | "decide"
                | "find"
        )
}
impl Parser {
    pub fn new(src: &str) -> Result<Self, String> {
        let mut tokens = Vec::new();
        let mut line = 1;
        for (offset, s) in src.lines().enumerate() {
            line = offset + 1;
            let bytes = s.as_bytes();
            let mut i = 0;
            while i < bytes.len() {
                let start = i;
                let c = bytes[i];
                if c == b'#' {
                    break;
                }
                i += 1;
                if c.is_ascii_whitespace() {
                    continue;
                }
                if c.is_ascii_alphanumeric() || c == b'_' {
                    while i < bytes.len()
                        && (bytes[i].is_ascii_alphanumeric()
                            || bytes[i] == b'_'
                            || bytes[i] == b'\'')
                    {
                        i += 1;
                    }
                } else if s[start..].starts_with("->")
                    || s[start..].starts_with("-o")
                    || s[start..].starts_with("=>")
                {
                    i += 1;
                } else if !b"();:&<>,.=".contains(&c) {
                    return Err(format!("line {}: invalid LF character at byte {}", line, i));
                }
                tokens.push(Token {
                    text: s[start..i].to_string(),
                    line,
                });
            }
        }
        tokens.push(Token {
            text: String::new(),
            line,
        });
        Ok(Self {
            tokens,
            at: 0,
            locals: Vec::new(),
        })
    }
    fn peek(&self) -> &str {
        &self.tokens[self.at].text
    }
    fn eat(&mut self, t: &str) -> bool {
        if self.peek() == t {
            self.at += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, t: &str) -> Result<(), String> {
        if self.eat(t) {
            Ok(())
        } else {
            Err(format!("expected '{}', found '{}'", t, self.peek()))
        }
    }
    fn name(&mut self) -> Result<String, String> {
        if !ident(self.peek()) {
            return Err(format!("expected name, found '{}'", self.peek()));
        }
        let s = self.peek().to_string();
        self.at += 1;
        Ok(s)
    }
    fn atom(&mut self, k: &mut Kernel) -> Result<Id, String> {
        if self.eat("(") {
            let a = self.expr(k)?;
            self.expect(")")?;
            return Ok(a);
        }
        if self.eat("<") {
            let a = self.expr(k)?;
            self.expect(",")?;
            let b = self.expr(k)?;
            self.expect(">")?;
            return Ok(k.push(Node::Pair(a, b)));
        }
        if self.eat("type") {
            return Ok(TYPE);
        }
        if self.eat("Not") {
            let a = self.atom(k)?;
            return Ok(k.push(Node::Not(a)));
        }
        if self.eat("decide") {
            return Ok(k.push(Node::Decide));
        }
        if self.eat("counter") {
            let x = self.atom(k)?;
            let n = self.atom(k)?;
            return Ok(k.push(Node::Counter(x, n)));
        }
        if self.eat("cut") {
            let x = self.atom(k)?;
            let y = self.atom(k)?;
            return Ok(k.push(Node::Cut(x, y)));
        }
        if self.peek() == "fst" || self.peek() == "snd" {
            let left = self.peek() == "fst";
            self.at += 1;
            let a = self.atom(k)?;
            return Ok(k.push(Node::Proj(left, a)));
        }
        if !self.peek().is_empty() && self.peek().bytes().all(|c| c.is_ascii_digit()) {
            let n = k.pool.integer(self.peek());
            self.at += 1;
            return Ok(k.push(Node::Num(n)));
        }
        let name = self.name()?;
        for (i, n) in self.locals.iter().rev().enumerate() {
            if *n == name {
                return Ok(k.push(Node::Var(i)));
            }
        }
        k.lookup(&name)
    }
    fn app(&mut self, k: &mut Kernel) -> Result<Id, String> {
        let mut f = self.atom(k)?;
        while !matches!(
            self.peek(),
            "" | ";" | ":" | "." | "," | ">" | ")" | "->" | "-o" | "&" | "=" | "=>"
        ) {
            let a = self.atom(k)?;
            f = k.push(Node::App(f, a));
        }
        Ok(f)
    }
    fn expr(&mut self, k: &mut Kernel) -> Result<Id, String> {
        k.tick()?;
        if self.eat("pi") {
            let mut bs = Vec::new();
            loop {
                self.expect("(")?;
                let q = if self.eat("0") {
                    Qty::Zero
                } else if self.eat("1") {
                    Qty::One
                } else if self.eat("w") {
                    Qty::Many
                } else {
                    return Err("expected quantity 0, 1 or w".to_string());
                };
                let name = self.name()?;
                self.expect(":")?;
                let ty = self.expr(k)?;
                self.expect(")")?;
                self.locals.push(name);
                bs.push((q, ty));
                if self.peek() != "(" {
                    break;
                }
            }
            self.expect(".")?;
            let mut body = self.expr(k)?;
            while let Some((q, a)) = bs.pop() {
                self.locals.pop();
                body = k.push(Node::Pi(q, a, body));
            }
            return Ok(body);
        }
        if self.eat("fn") {
            let base = self.locals.len();
            loop {
                let n = self.name()?;
                self.locals.push(n);
                if self.eat("=>") {
                    break;
                }
            }
            let mut body = self.expr(k)?;
            while self.locals.len() > base {
                let name = self.locals.pop().unwrap();
                body = k.lambda(name, body);
            }
            return Ok(body);
        }
        let mut a = self.app(k)?;
        while self.eat("&") {
            let b = self.app(k)?;
            a = k.push(Node::With(a, b));
        }
        if self.peek() == "->" || self.peek() == "-o" {
            let q = if self.peek() == "->" {
                Qty::Many
            } else {
                Qty::One
            };
            self.at += 1;
            self.locals.push(String::new());
            let b = self.expr(k)?;
            self.locals.pop();
            return Ok(k.push(Node::Pi(q, a, b)));
        }
        Ok(a)
    }
    fn decl(&mut self, k: &mut Kernel) -> Result<String, String> {
        if self.eat("find") {
            let name = self.name()?;
            self.expect("through")?;
            let bound = self
                .peek()
                .parse::<usize>()
                .map_err(|_| "expected a natural search bound".to_string())?;
            self.at += 1;
            self.expect(":")?;
            let a = self.expr(k)?;
            self.expect(";")?;
            k.check(a, TYPE, false)?;
            let v = k.find(a, bound)?;
            k.check(v, a, true)?;
            k.declare(&name, a, Some(v))?;
            return Ok(format!("find {} = {}", name, k.render(v, 8)));
        }
        if self.eat("check") {
            let v = self.expr(k)?;
            self.expect(":")?;
            let a = self.expr(k)?;
            self.expect(";")?;
            k.classify(a)?;
            k.check(v, a, true)?;
            return Ok("check".to_string());
        }
        let def = self.eat("def");
        if !def {
            self.expect("sig")?;
        }
        let name = self.name()?;
        self.expect(":")?;
        let a = self.expr(k)?;
        let sort = k.classify(a)?;
        let mut value = None;
        if def {
            self.expect("=")?;
            let v = self.expr(k)?;
            k.check(v, a, sort != KIND)?;
            value = Some(v);
        }
        self.expect(";")?;
        k.declare(&name, a, value)?;
        Ok(if def {
            format!("def {}", name)
        } else {
            format!("sig {}", name)
        })
    }
    pub fn run(&mut self, k: &mut Kernel, verbose: bool) -> Result<(), String> {
        if self.peek().is_empty() {
            return Err("empty LF source".to_string());
        }
        while !self.peek().is_empty() {
            let start = self.tokens[self.at].line;
            match self.decl(k) {
                Ok(msg) => {
                    if verbose {
                        println!("ok {}", msg);
                    }
                }
                Err(e) => {
                    return Err(format!(
                        "LF declaration at line {} (near line {}): {}",
                        start, self.tokens[self.at].line, e
                    ))
                }
            }
        }
        Ok(())
    }
}
