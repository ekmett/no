// Source -> flat clause templates. Occurrences of the same variable in one
// clause share an ID. Every call instantiates the local IDs at a fresh offset.
use crate::number::{Pool, Word};
pub type Id = usize;
#[derive(Clone)]
pub enum Term {
    Free,
    Link(Id),
    Num(Word),
    Nil,
    Cons(Id, Id),
    Call(String, Vec<Id>),
    Apply(Id, Vec<Id>),
    Define(Id, Id),
}
impl Term {
    pub fn shift(&self, off: usize) -> Term {
        match self {
            Self::Free => Self::Free,
            Self::Nil => Self::Nil,
            Self::Num(v) => Self::Num(*v),
            Self::Link(i) => Self::Link(i + off),
            Self::Define(x, e) => Self::Define(x + off, e + off),
            Self::Cons(h, t) => Self::Cons(h + off, t + off),
            Self::Call(name, args) => {
                Self::Call(name.clone(), args.iter().map(|i| i + off).collect())
            }
            Self::Apply(f, args) => Self::Apply(f + off, args.iter().map(|i| i + off).collect()),
        }
    }
}

pub struct Clause {
    pub name: String,
    pub head: Vec<Id>,
    pub body: Vec<Id>,
    pub nodes: Vec<Term>,
    pub line: usize,
}
pub struct Query {
    pub setup: Vec<Id>,
    pub nodes: Vec<Term>,
    pub root: Id,
    pub all: bool,
}
pub struct Program {
    pub clauses: Vec<Clause>,
    pub queries: Vec<Query>,
}
struct Token {
    text: String,
    line: usize,
}
fn tokens(src: &str) -> Result<Vec<Token>, String> {
    let mut t = Vec::new();
    for (idx, line) in src.lines().enumerate() {
        let bytes = line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let start = i;
            let c = bytes[i];
            i += 1;
            if c == b'#' {
                break;
            }
            if c.is_ascii_whitespace() {
                continue;
            }
            if c == b'"' {
                while i < bytes.len() && bytes[i] != b'"' {
                    i += 1;
                }
                if i == bytes.len() {
                    return Err(format!("line {}: unterminated string", idx + 1));
                }
                i += 1;
            } else if c.is_ascii_alphanumeric() || c == b'_' {
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            } else if c == b'?' && i < bytes.len() && bytes[i].is_ascii() {
                i += 1;
            } else if b"()+-*%/[],|;=!<>".contains(&c) {
                if i < bytes.len()
                    && ((bytes[i] == b'=' && b"<>!=".contains(&c))
                        || (c == b'*' && bytes[i] == b'*'))
                {
                    i += 1;
                }
            } else {
                return Err(format!(
                    "line {}: unexpected character at byte {}",
                    idx + 1,
                    start + 1
                ));
            }
            t.push(Token {
                text: line[start..i].to_string(),
                line: idx + 1,
            });
        }
    }
    t.push(Token {
        text: String::new(),
        line: src.lines().count() + 1,
    });
    Ok(t)
}
struct Parser<'a> {
    toks: Vec<Token>,
    pos: usize,
    vars: Vec<(String, Id)>,
    nodes: Vec<Term>,
    pool: &'a mut Pool,
}
impl Parser<'_> {
    fn peek(&self) -> &str {
        &self.toks[self.pos].text
    }
    fn line(&self) -> usize {
        self.toks[self.pos].line
    }
    fn error(&self, msg: &str) -> String {
        format!("line {}: {} near '{}'", self.line(), msg, self.peek())
    }
    fn pop(&mut self) -> String {
        let v = self.peek().to_owned();
        if !v.is_empty() {
            self.pos += 1;
        }
        v
    }
    fn eat(&mut self, w: &str) -> bool {
        if self.peek() == w {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn need(&mut self, w: &str) -> Result<(), String> {
        if self.eat(w) {
            Ok(())
        } else {
            Err(self.error(&format!("expected {}", w)))
        }
    }
    fn put(&mut self, t: Term) -> Id {
        let id = self.nodes.len();
        self.nodes.push(t);
        id
    }
    fn var(&self, name: &str) -> Option<Id> {
        for (s, id) in &self.vars {
            if s == name {
                return Some(*id);
            }
        }
        None
    }
    fn args(&mut self) -> Result<Vec<Id>, String> {
        self.need("(")?;
        let mut args = Vec::new();
        if !self.eat(")") {
            loop {
                args.push(self.expr(0)?);
                if self.eat(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(args)
    }
    fn cons(&mut self, mut items: Vec<Id>, mut tail: Id) -> Id {
        while let Some(h) = items.pop() {
            tail = self.put(Term::Cons(h, tail));
        }
        tail
    }
    fn atom(&mut self) -> Result<Id, String> {
        if self.eat("(") {
            let i = self.expr(0)?;
            self.need(")")?;
            return Ok(i);
        }
        if self.eat("[") {
            let mut items = Vec::new();
            let mut tail = self.put(Term::Nil);
            if !self.eat("]") {
                loop {
                    items.push(self.expr(0)?);
                    if self.eat("|") {
                        tail = self.expr(0)?;
                        self.need("]")?;
                        break;
                    }
                    if self.eat("]") {
                        break;
                    }
                    self.need(",")?;
                }
            }
            return Ok(self.cons(items, tail));
        }
        if self.eat("-") {
            let rhs = self.expr(7)?;
            let z = self.put(Term::Num(crate::number::zero()));
            return Ok(self.put(Term::Call("-".to_string(), vec![z, rhs])));
        }
        let name = self.pop();
        if name.starts_with('"') {
            let mut chars = Vec::new();
            for c in name[1..name.len() - 1].chars() {
                chars.push(self.put(Term::Num(Word::small(c as usize))));
            }
            let nil = self.put(Term::Nil);
            return Ok(self.cons(chars, nil));
        }
        if name.starts_with('?') {
            return Ok(self.put(Term::Num(Word::small(name.as_bytes()[1] as usize))));
        }
        if name.is_empty() {
            return Err(self.error("expected term"));
        }
        if name.as_bytes()[0].is_ascii_digit() {
            if !name.bytes().all(|b| b.is_ascii_digit()) {
                return Err(self.error("invalid integer"));
            }
            let n = self.pool.integer(&name);
            return Ok(self.put(Term::Num(n)));
        }
        if !name.as_bytes()[0].is_ascii_alphabetic() && !name.starts_with('_') {
            return Err(self.error(&format!("unexpected token '{}'", name)));
        }
        if self.peek() == "(" {
            let args = self.args()?;
            if let Some(f) = self.var(&name) {
                return Ok(self.put(Term::Apply(f, args)));
            }
            return Ok(self.put(Term::Call(name, args)));
        }
        if let Some(id) = self.var(&name) {
            return Ok(id);
        }
        let id = self.put(Term::Free);
        if name != "_" {
            self.vars.push((name, id));
        }
        Ok(id)
    }
    fn expr(&mut self, prec: u8) -> Result<Id, String> {
        let mut left = self.atom()?;
        loop {
            let bp = match self.peek() {
                "=" | "==" | "!=" | "<" | ">" | "<=" | ">=" => 1,
                "+" | "-" => 3,
                "*" | "/" | "%" => 5,
                "**" => 7,
                _ => break,
            };
            if bp < prec {
                break;
            }
            let mut op = self.pop();
            if op == "==" {
                op = "=".to_string();
            }
            let right = self.expr(if bp == 7 { bp } else { bp + 1 })?;
            left = self.put(Term::Call(op, vec![left, right]));
        }
        Ok(left)
    }
    fn start(&mut self) -> Result<Program, String> {
        let mut program = Program {
            clauses: Vec::new(),
            queries: Vec::new(),
        };
        while !self.peek().is_empty() {
            self.vars.clear();
            let line = self.line();
            if self.eat("defrel") {
                let name = self.pop();
                if name.is_empty() || !name.as_bytes()[0].is_ascii_alphabetic() {
                    return Err(self.error("expected relation name"));
                }
                let mut head = self.args()?;
                let mut body = Vec::new();
                if self.eat("do") {
                    while !self.eat("end") {
                        if self.peek().is_empty()
                            || self.peek() == "defrel"
                            || self.peek() == "query"
                        {
                            return Err(self.error("missing end"));
                        }
                        let goal = self.expr(0)?;
                        if !matches!(self.nodes[goal], Term::Call(_, _) | Term::Apply(_, _)) {
                            return Err(self.error("expected a relation or equation"));
                        }
                        body.push(goal);
                        self.eat(";");
                        self.eat(",");
                    }
                }
                // A local closure can be bound later in the body. Resolve
                // operator-position names after reading the whole clause.
                for &g in &body {
                    if let Term::Call(f, a) = self.nodes[g].clone() {
                        if let Some(var) = self.var(&f) {
                            self.nodes[g] = Term::Apply(var, a);
                        }
                    }
                }
                crate::anf::normalize(&mut self.nodes, &mut head, &mut body);
                let nodes = std::mem::take(&mut self.nodes);
                program.clauses.push(Clause {
                    name,
                    head,
                    body,
                    nodes,
                    line,
                });
            } else if self.eat("query") {
                let all = self.eat("all");
                let call = self.expr(0)?;
                if !matches!(self.nodes[call], Term::Call(_, _) | Term::Apply(_, _)) {
                    return Err(self.error("expected a query goal"));
                }
                let mut setup = vec![call];
                crate::anf::normalize(&mut self.nodes, &mut [], &mut setup);
                let root = setup.pop().ok_or(self.error("expected a query goal"))?;
                let nodes = std::mem::take(&mut self.nodes);
                program.queries.push(Query {
                    nodes,
                    root,
                    setup,
                    all,
                });
            } else {
                return Err(self.error("expected defrel or query"));
            }
            self.eat(";");
        }
        Ok(program)
    }
}

pub fn parse(src: &str, pool: &mut Pool) -> Result<Program, String> {
    let mut p = Parser {
        toks: tokens(src)?,
        pos: 0,
        vars: Vec::new(),
        nodes: Vec::new(),
        pool,
    };
    p.start()
}
