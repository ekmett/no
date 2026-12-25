//! Surface LF. Resolve binders to de Bruijn indices during parsing.
pub use crate::contra::Contraposition;
use crate::frontend::{builtin, Program};
use crate::lf::{evidence, Binder, Id, Kernel, Node, KIND, TYPE};
use crate::number::{zero, Word};
use crate::scope::resolve;
pub(crate) use crate::scope::visible;
pub use crate::scope::Scope;
use crate::usage::Qty;
use std::collections::HashSet;
use std::fmt::Write;
use std::sync::Arc;
#[path = "events.rs"]
pub mod events;
#[path = "library.rs"]
mod library;
#[path = "modules.rs"]
mod modules;
pub use modules::{CheckedImports, Modules};

// Only a parser explicitly opened for discovery has either capability.
// For fixed source and evidence, replay must make the same decision with
// or without search code linked. Neither source nor proof can opt in.
pub enum Request {
    Synthesize(Id),
    Contrapose(Contraposition),
    Find { body: Id, bound: usize },
}

type Producer = fn(&mut Kernel, &[Id], Request) -> Result<String, String>;

#[derive(Clone, Copy)]
pub struct Discovery {
    pub produce: Producer,
    pub lower: fn(&mut Program, &Kernel, &str, Id, Id, usize),
}

/// The raw declaration is only a proposal. Each edit is elaborated and
/// checked in the same signature as the original incomplete definition.
pub struct Incomplete<'a> {
    pub raw: Id,
    pub ty: Id,
    pub markers: Vec<(usize, Id)>,
    pub written: &'a HashSet<Id>,
    pub objects: &'a [Id],
    pub end: usize,
}

pub enum Signature {
    General,
    Opaque,
}

pub struct Token {
    pub text: String,
    pub line: usize,
    pub start: usize,
    // References point to a declaration or a binder token in this document.
    pub local: Option<usize>,
}
// The editor discards relational execution plans after each analysis.
// Reuse only the checked LF signature, search objects, and raw binder
// links. Rebuild all cross-declaration links against the current tokens.
type Member = (usize, usize, Vec<(usize, Id)>);
struct Checked {
    search_head: Option<String>,
    members: Vec<Member>,
    end: usize,
    kernel: crate::lf::Mark,
    objects: usize,
    binders: Vec<Option<usize>>,
    report: String,
    inferred: Vec<(usize, Id)>,
}
pub struct Prefix {
    pub kernel: Kernel,
    header: (crate::lf::Mark, usize),
    objects: Vec<Id>,
    declarations: Vec<Checked>,
    cursor: usize,
    valid: bool,
}
impl Prefix {
    pub fn prepare(
        parser: &mut Parser,
        modules: &Modules,
        stop: &crate::lf::Interrupt,
    ) -> Result<Self, String> {
        let mut kernel = Kernel::new(1_000_000);
        kernel.set_interrupt(stop);
        modules.prepare(parser, &mut kernel)?;
        Ok(Self {
            header: (kernel.mark(), parser.objects.len()),
            kernel,
            objects: Vec::new(),
            declarations: Vec::new(),
            cursor: 0,
            valid: true,
        })
    }
    pub fn resume(mut self, parser: &mut Parser, shared: usize) -> Self {
        let n = self.declarations.partition_point(|d| d.end <= shared);
        self.declarations.truncate(n);
        // Editing the first local declaration keeps the exact imported
        // signature, opened synthesis objects and remaining step budget.
        let (mark, objects) = self
            .declarations
            .last()
            .map_or(self.header, |d| (d.kernel, d.objects));
        self.kernel.rewind(mark);
        self.objects.truncate(objects);
        parser.objects = std::mem::take(&mut self.objects);
        self.cursor = 0;
        self.valid = true;
        self
    }
    pub fn check(&mut self, parser: &mut Parser) -> Result<String, String> {
        let first = parser.at;
        if let Some(hit) = self.declarations.get(self.cursor) {
            if let Some(head) = &hit.search_head {
                parser.rules.insert(parser.tokens[first + 1].text.clone());
                parser.search_heads.insert(head.clone());
            }
            for (t, local) in parser.tokens[first..hit.end].iter_mut().zip(&hit.binders) {
                t.local = *local;
            }
            parser.at = hit.end;
            parser.inferred = hit.inferred.clone();
            parser.members = hit.members.clone();
            self.cursor += 1;
            return Ok(hit.report.clone());
        }
        let mark = self.kernel.mark();
        let report = match parser.decl(&mut self.kernel) {
            Ok(report) => report,
            Err(e) => {
                self.valid = false;
                self.kernel.discard_failed(mark);
                parser.locals.clear();
                parser.case_depth = 0;
                parser.before_where = false;
                parser.search = false;
                parser.written.clear();
                return Err(e);
            }
        };
        if !self.valid {
            return Ok(report);
        }

        let search_head = if parser.tokens[first].text == "%rule" {
            parser
                .program
                .clauses
                .last()
                .map(|c| builtin::spelling(&c.name).to_owned())
        } else {
            None
        };
        self.declarations.push(Checked {
            search_head,
            end: parser.at,
            kernel: self.kernel.mark(),
            objects: parser.objects.len(),
            binders: parser.tokens[first..parser.at]
                .iter()
                .map(|t| t.local)
                .collect(),
            report: report.clone(),
            inferred: parser.inferred.clone(),
            members: parser.members.clone(),
        });
        self.cursor += 1;
        Ok(report)
    }
    pub fn finish(mut self, parser: &mut Parser) -> Self {
        self.objects = std::mem::take(&mut parser.objects);
        self
    }
}

enum Search {
    Rule(String),
    Query { all: bool },
}

pub struct Parser {
    discovery: Option<Discovery>,
    projection: usize,
    pub members: Vec<Member>,
    before_where: bool,
    case_depth: usize,
    prefix: String,
    free: Option<Vec<(Id, usize)>>,
    pub inferred: Vec<(usize, Id)>,
    pub scope: Scope,
    pub tokens: Vec<Token>,
    pub at: usize,
    locals: Vec<(String, Option<usize>)>,
    search: bool,
    query: bool,
    markers: Option<Vec<(usize, Id)>>,
    written: HashSet<Id>,
    rules: HashSet<String>,
    search_heads: HashSet<String>,
    prelude: bool,
    // Retain declaration results and source lines for in-memory clients.
    pub reports: Vec<(usize, String)>,
    pub certificates: String,
    pending_search: Vec<(usize, Id, Search)>,
    pub program: Program,
    objects: Vec<Id>,
}
// A qualified name always denotes a module member. Its qualifier
// can start with an uppercase letter.
pub fn variable(s: &str) -> bool {
    s.as_bytes().first().is_some_and(u8::is_ascii_uppercase) && !s.contains("::")
}
pub fn ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && !s.contains("::")
        && (b[0].is_ascii_alphabetic() || b[0] == b'_')
        && !matches!(
            s,
            "type"
                | "pi"
                | "not"
                | "inl"
                | "inr"
                | "case"
                | "cases"
                | "cut"
                | "fst"
                | "snd"
                | "counter"
                | "unpack"
                | "decide"
        )
}
impl Parser {
    pub fn new(src: &str) -> Result<Self, String> {
        let mut tokens: Vec<Token> = Vec::new();
        let mut mode_labels = false;
        let mut line = 1;
        let mut base = 0;
        for (offset, s) in src.split('\n').enumerate() {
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
                if c == b'?' {
                    return Err(format!(
                        "line {}: use an uppercase variable such as X, or _ for a fresh variable",
                        line
                    ));
                }
                if c == b'"' {
                    while i < bytes.len() && bytes[i] != b'"' {
                        i += 1;
                    }
                    if i == bytes.len() {
                        return Err(format!("line {}: unterminated string", line));
                    }
                    i += 1;
                } else if c.is_ascii_alphanumeric()
                    || c == b'_'
                    || (c == b'%'
                        && matches!(
                            tokens.last().map(|t| t.text.as_str()).unwrap_or("."),
                            "." | "where"
                        ))
                {
                    while i < bytes.len()
                        && (bytes[i].is_ascii_alphanumeric()
                            || bytes[i] == b'_'
                            || bytes[i] == b'\'')
                    {
                        i += 1;
                    }
                    if s[i..].starts_with("::") && (c.is_ascii_alphabetic() || c == b'_') {
                        i += 2;
                        while i < bytes.len()
                            && (bytes[i].is_ascii_alphanumeric()
                                || bytes[i] == b'_'
                                || bytes[i] == 39)
                        {
                            i += 1;
                        }
                        let (module, item) = s[start..i].split_once("::").unwrap();
                        if !ident(module) || !ident(item) {
                            return Err(format!("line {}: invalid qualified name", line));
                        }
                    }
                } else if s[start..].starts_with("->")
                    || (!mode_labels && s[start..].starts_with("-o"))
                    || s[start..].starts_with("=>")
                    || s[start..].starts_with("**")
                    || s[start..].starts_with("!=")
                    || s[start..].starts_with("<=")
                    || s[start..].starts_with(">=")
                {
                    i += 1;
                } else if !b"(){}:&<>,.=[]|+-*/%".contains(&c) {
                    return Err(format!("line {}: invalid LF character at byte {}", line, i));
                }
                // In a mode declaration -out is a minus followed by
                // the label out, not the start of a linear arrow.
                match &s[start..i] {
                    "%mode" | "%covers" => mode_labels = true,
                    "." => mode_labels = false,
                    _ => (),
                }
                tokens.push(Token {
                    start: base + start,
                    local: None,
                    text: s[start..i].to_string(),
                    line,
                });
            }
            base += s.len() + 1;
        }
        tokens.push(Token {
            start: src.len(),
            local: None,
            text: String::new(),
            line,
        });
        Ok(Self {
            discovery: None,
            projection: 0,
            members: Vec::new(),
            before_where: false,
            case_depth: 0,
            prefix: String::new(),
            free: None,
            inferred: Vec::new(),
            scope: Scope::default(),
            tokens,
            at: 0,
            locals: Vec::new(),
            search: false,
            query: false,
            markers: None,
            written: HashSet::new(),
            rules: HashSet::new(),
            search_heads: HashSet::new(),
            prelude: false,
            reports: Vec::new(),
            certificates: String::new(),
            pending_search: Vec::new(),
            program: Program::default(),
            objects: Vec::new(),
        })
    }
    // Periods also separate a pi telescope from its body. Synchronize
    // only at a plausible declaration start and always make progress.
    pub fn recover(&mut self, first: usize) {
        let eof = self.tokens.len() - 1;
        let start = self.at.saturating_sub(1).max(first);
        for i in start..eof {
            if self.tokens[i].text != "." {
                continue;
            }
            let next = &self.tokens[i + 1].text;
            if next.is_empty()
                || next.starts_with('%')
                || (ident(next) && matches!(self.tokens[i + 2].text.as_str(), ":" | "="))
            {
                self.at = i + 1;
                return;
            }
        }
        self.at = eof;
    }
    pub fn has_queries(&self) -> bool {
        self.tokens.iter().any(|t| t.text == "%query")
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
    /// Resolve an LF name in this source's scope before kernel lookup.
    /// The kernel can also contain declarations from private dependencies.
    pub fn resolved(&self, name: String) -> Result<String, String> {
        match resolve(&self.scope, &name) {
            Some(full) if full != name => Ok(full.to_owned()),
            Some(_) => Ok(name),
            None => Err(format!("unknown LF name {}", name)),
        }
    }
    fn reference(&mut self) -> Result<String, String> {
        if self.peek().contains("::") {
            let t = self.peek().to_string();
            self.at += 1;
            self.resolved(t)
        } else {
            self.name()
        }
    }
    fn constant_name(&mut self) -> Result<String, String> {
        if ident(self.peek()) && !self.peek().as_bytes()[0].is_ascii_lowercase() {
            return Err(format!(
                "constant names must start lowercase, found '{}'",
                self.peek()
            ));
        }
        self.name()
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
        if self.markers.is_some()
            && self.peek() == "_"
            && !self.locals.iter().any(|(n, _)| n == "_")
        {
            let id = k.symbol("_".to_string());
            self.markers.as_mut().unwrap().push((self.at, id));
            self.at += 1;
            return Ok(id);
        }
        if self.eat("(") {
            if self.eat(")") {
                k.has_implicits = true;
                return Ok(k.one);
            }
            let a = self.expr(k)?;
            self.expect(")")?;
            return Ok(a);
        }
        if self.eat("[") {
            let mut items = Vec::new();
            let constructors = if self.search {
                None
            } else {
                Some(k.list_ops().ok_or("LF list literals require %use lists.")?)
            };
            let mut tail = if let Some((nil, _)) = constructors {
                nil
            } else {
                k.symbol("[]".to_string())
            };
            if !self.eat("]") {
                loop {
                    items.push(self.expr(k)?);
                    if self.eat("|") {
                        tail = self.expr(k)?;
                        self.expect("]")?;
                        break;
                    }
                    if self.eat("]") {
                        break;
                    }
                    self.expect(",")?;
                }
            }
            if let Some((_, cons)) = constructors {
                while let Some(h) = items.pop() {
                    let cell = k.push(Node::App(cons, h));
                    tail = k.push(Node::App(cell, tail));
                }
                return Ok(tail);
            }
            return Ok(Self::list(k, items, tail));
        }
        if self.search {
            if self.peek().starts_with('"') {
                let s = self.peek();
                let xs = s[1..s.len() - 1]
                    .chars()
                    .map(|c| k.push(Node::Num(Word::small(c as usize))))
                    .collect();
                self.at += 1;
                let nil = k.symbol("[]".to_string());
                return Ok(Self::list(k, xs, nil));
            }
            if self.eat("-") {
                let n = self.infix(k, 7)?;
                if let Node::Num(v) = k.node(n) {
                    // Preserve a literal as a literal for typed query replay.
                    let mut negative = zero();
                    k.pool.sub(&mut negative, v);
                    return Ok(k.push(Node::Integer(negative)));
                }
                let z = k.push(Node::Num(zero()));
                return Ok(Self::op(k, "-", z, n));
            }
            if ident(self.peek())
                || self.peek().contains("::")
                || matches!(
                    self.peek(),
                    "not" | "decide" | "counter" | "inl" | "inr" | "cases" | "cut" | "fst" | "snd"
                )
            {
                let name = self.peek().to_string();
                self.at += 1;
                for (i, (n, location)) in self.locals.iter().rev().enumerate() {
                    if *n == name {
                        self.tokens[self.at - 1].local = *location;
                        return Ok(k.push(Node::Var(i)));
                    }
                }
                return Ok(k.symbol(if variable(&name) {
                    name
                } else {
                    self.resolved(name)?
                }));
            }
        }
        if self.eat("<") {
            let a = self.expr(k)?;
            self.expect(",")?;
            let b = self.expr(k)?;
            self.expect(">")?;
            return Ok(k.push(Node::Pair(a, b)));
        }
        if self.eat("case") {
            return self.case_of(k);
        }
        if self.eat("type") {
            return Ok(TYPE);
        }
        if self.eat("not") {
            let a = self.atom(k)?;
            return Ok(k.push(Node::Not(a)));
        }
        if self.eat("decide") {
            return Ok(k.push(Node::Decide));
        }
        if self.eat("unpack") {
            let s = self.atom(k)?;
            let h = self.atom(k)?;
            return Ok(k.push(Node::Unpack(s, h)));
        }
        if self.eat("counter") {
            let x = self.atom(k)?;
            let n = self.atom(k)?;
            return Ok(k.push(Node::Counter(x, n)));
        }
        if self.peek() == "inl" || self.peek() == "inr" {
            let left = self.peek() == "inl";
            self.at += 1;
            let x = self.atom(k)?;
            return Ok(k.push(Node::Inj(left, x)));
        }
        if self.eat("cases") {
            let x = self.atom(k)?;
            let l = self.atom(k)?;
            let r = self.atom(k)?;
            return Ok(k.push(Node::Cases(x, l, r)));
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
        if !self.search && self.eat("-") {
            if self.peek().is_empty() || !self.peek().bytes().all(|c| c.is_ascii_digit()) {
                return Err("expected digits in a negative integer".into());
            }
            let n = k.pool.integer(&format!("-{}", self.peek()));
            self.at += 1;
            k.signed = true;
            return Ok(k.push(Node::Integer(n)));
        }
        if !self.peek().is_empty() && self.peek().bytes().all(|c| c.is_ascii_digit()) {
            let n = k.pool.integer(self.peek());
            self.at += 1;
            return Ok(k.push(Node::Num(n)));
        }
        let name = self.reference()?;
        for (i, (n, location)) in self.locals.iter().rev().enumerate() {
            if *n == name {
                self.tokens[self.at - 1].local = *location;
                return Ok(k.push(Node::Var(i)));
            }
        }
        // A named inferred parameter is a binder even if a global has
        // the same spelling. Lexically nearer binders still win above.
        if let Some(free) = &self.free {
            if let Some(&(m, site)) = free.iter().find(|&&(_, i)| self.tokens[i].text == name) {
                self.tokens[self.at - 1].local = Some(site);
                return Ok(m);
            }
        }
        let resolved = self.resolved(name)?;
        if let Ok(id) = k.lookup(&resolved) {
            // Preserve the fast path for files with no omitted arguments.
            k.signed |= k.integer_head(id);
            k.has_implicits |= matches!(
                k.node(k.constant_type(id)),
                Node::Pi(_, _, _, Binder::Implicit)
            );
            return Ok(id);
        }
        if variable(&resolved) {
            if let Some(free) = &mut self.free {
                let at = self.at - 1;
                let m = k.symbol(resolved);
                free.push((m, at));
                self.tokens[at].local = Some(at);
                return Ok(m);
            }
        }
        Err(format!("unknown LF name {}", resolved))
    }
    fn op(k: &mut Kernel, op: &str, x: Id, y: Id) -> Id {
        let f = k.symbol(op.to_string());
        let a = k.push(Node::App(f, x));
        k.push(Node::App(a, y))
    }
    fn list(k: &mut Kernel, mut items: Vec<Id>, mut tail: Id) -> Id {
        while let Some(h) = items.pop() {
            tail = Self::op(k, "::", h, tail);
        }
        tail
    }
    fn precedence(&self) -> u8 {
        match self.peek() {
            "=" | "!=" | "<" | ">" | "<=" | ">=" => 1,
            "+" | "-" => 3,
            "*" | "/" | "%" => 5,
            "**" => 7,
            _ => 0,
        }
    }
    fn infix(&mut self, k: &mut Kernel, min: u8) -> Result<Id, String> {
        let mut left = self.app(k)?;
        while self.search && self.precedence() >= min {
            let prec = self.precedence();
            let op = self.peek().to_string();
            self.at += 1;
            let right = self.infix(k, if prec == 7 { prec } else { prec + 1 })?;
            left = Self::op(k, &op, left, right);
        }
        Ok(left)
    }
    fn app(&mut self, k: &mut Kernel) -> Result<Id, String> {
        let mut f = self.atom(k)?;
        while !matches!(
            self.peek(),
            "" | "}" | "]" | "|" | ":" | "." | "," | ">" | ")" | "->" | "-o" | "&" | "=" | "=>"
        ) {
            if self.before_where && self.peek() == "where"
                || self.case_depth > 0 && self.peek() == "end"
            {
                break;
            }
            if self.peek() == "+" || self.search && self.precedence() > 0 {
                break;
            }
            if (!self.search || self.query) && self.eat("{") {
                let x = self.expr(k)?;
                self.expect("}")?;
                f = k.push(Node::App(f, x));
                self.written.insert(f);
            } else {
                let a = self.atom(k)?;
                f = k.push(Node::App(f, a));
            }
        }
        Ok(f)
    }
    // Only look for binders at the start of a whole expression.
    // Do not resolve a name until we know whether it introduces a
    // variable. Application arguments still use atom(), so a lambda
    // passed to a function must be enclosed in parentheses.
    fn lambda_head(&self) -> bool {
        let mut i = self.at;
        while let Some(token) = self.tokens.get(i) {
            let s = token.text.as_str();
            if !ident(s) {
                return i > self.at && s == "=>";
            }
            i += 1;
        }
        false
    }
    fn expr(&mut self, k: &mut Kernel) -> Result<Id, String> {
        k.tick()?;
        let lambda = self.lambda_head();
        if self.search && (self.peek() == "pi" || lambda) {
            return Err("use a typed declaration for explicit LF binders".to_string());
        }
        let implicit = !self.search && self.peek() == "{";
        if implicit || self.eat("pi") {
            let mut bs = Vec::new();
            loop {
                self.expect(if implicit { "{" } else { "(" })?;
                let q = if self.eat("0") {
                    Qty::Zero
                } else if self.eat("1") {
                    Qty::One
                } else if self.peek() == "w" && self.tokens[self.at + 1].text != ":" {
                    self.at += 1;
                    Qty::Many
                } else if !implicit && ident(self.peek()) {
                    // A named object binder defaults to the grade of ->.
                    // In (w : nat), w itself is the parameter name.
                    Qty::Many
                } else {
                    return Err("expected quantity 0, 1 or w".to_string());
                };
                let first = self.at;
                let mut names = vec![self.name()?];
                while ident(self.peek()) {
                    names.push(self.name()?);
                }
                self.expect(":")?;
                let ty = self.expr(k)?;
                self.expect(if implicit { "}" } else { ")" })?;
                // The shared domain was parsed before any sibling was in scope.
                for (i, name) in names.into_iter().enumerate() {
                    self.tokens[first + i].local = Some(first + i);
                    self.locals.push((name, Some(first + i)));
                    bs.push((q, k.weaken(ty, i)?));
                }
                if implicit || self.peek() != "(" {
                    break;
                }
            }
            self.expect(if implicit { "->" } else { "." })?;
            if implicit {
                k.has_implicits = true;
            }
            let mut body = self.expr(k)?;
            while let Some((q, a)) = bs.pop() {
                let (name, _) = self.locals.pop().unwrap();
                let binder = if implicit {
                    Binder::Implicit
                } else {
                    Binder::Named(k.remember_name(name))
                };
                body = k.push(Node::Pi(q, a, body, binder));
            }
            return Ok(body);
        }
        if lambda {
            let base = self.locals.len();
            loop {
                let n = self.name()?;
                self.tokens[self.at - 1].local = Some(self.at - 1);
                self.locals.push((n, Some(self.at - 1)));
                if self.eat("=>") {
                    break;
                }
            }
            let mut body = self.expr(k)?;
            while self.locals.len() > base {
                let (name, _) = self.locals.pop().unwrap();
                body = k.lambda(name, body);
            }
            return Ok(body);
        }
        let mut a = self.infix(k, 1)?;
        while self.eat("&") {
            let b = self.app(k)?;
            a = k.push(Node::With(a, b));
        }
        while !self.search && self.eat("+") {
            let mut b = self.app(k)?;
            while self.eat("&") {
                let c = self.app(k)?;
                b = k.push(Node::With(b, c));
            }
            let l = k.push(Node::Not(a));
            let r = k.push(Node::Not(b));
            let w = k.push(Node::With(l, r));
            a = k.push(Node::Not(w));
        }
        if self.peek() == "->" || self.peek() == "-o" {
            let q = if self.peek() == "-o" {
                Qty::One
            } else if a == TYPE {
                Qty::Zero
            } else {
                Qty::Many
            };
            self.at += 1;
            self.locals.push((String::new(), None));
            let b = self.expr(k)?;
            self.locals.pop();
            return Ok(k.push(Node::Pi(q, a, b, Binder::Arrow)));
        }
        Ok(a)
    }
    fn data_name(&mut self, k: &mut Kernel, short: &str, ty: Id) -> Result<Id, String> {
        if self.scope.contains_key(short) || self.rules.contains(short) || k.lookup(short).is_ok() {
            return Err(format!("duplicate LF name {}", short));
        }
        let full = format!("{}{}", self.prefix, short);
        let id = k.declare(&full, ty, None)?;
        if !self.prefix.is_empty() {
            Arc::make_mut(&mut self.scope).insert(short.to_string(), full);
        }
        Ok(id)
    }
    fn data(&mut self, k: &mut Kernel) -> Result<String, String> {
        let name = self.constant_name()?;
        self.expect(":")?;
        self.before_where = true;
        let kind = self.expr(k);
        self.before_where = false;
        let kind = self.elaborate(k, kind?, None)?;
        if k.classify(kind)? != KIND {
            return Err("expected data family kind".to_string());
        }
        self.expect("where")?;
        let family = self.data_name(k, &name, kind)?;
        let mut ctors = Vec::new();
        while self.peek() != "%end" {
            if self.peek().is_empty() {
                return Err("expected %end after constructors".to_string());
            }
            let site = self.at;
            let short = self.constant_name()?;
            self.expect(":")?;
            self.inferred.clear();
            let ty = self.signature(k)?;
            k.check_closed(ty, TYPE, false)?;
            self.expect(".")?;
            let id = self.data_name(k, &short, ty)?;
            self.members
                .push((site, self.at - 1, self.inferred.clone()));
            ctors.push(id);
        }
        self.expect("%end")?;
        self.expect(".")?;
        for suffix in ["case", "caseDep", "ind"] {
            let short = format!("{}_{}", name, suffix);
            if self.scope.contains_key(&short) || self.rules.contains(&short) {
                return Err(format!("duplicate LF name {}", short));
            }
        }
        k.close_data(family, &ctors)?;
        if !self.prefix.is_empty() {
            for suffix in ["case", "caseDep", "ind"] {
                let short = format!("{}_{}", name, suffix);
                Arc::make_mut(&mut self.scope)
                    .insert(short.clone(), format!("{}{}", self.prefix, short));
            }
        }
        for (i, &c) in ctors.iter().enumerate() {
            self.objects.push(c);
            let full = k.spelling(c).unwrap().to_string();
            self.program.clause(
                k,
                k.constant_type(c),
                self.tokens[self.members[i].0].line,
                &full,
                true,
            )?;
        }
        self.inferred.clear();
        Ok(format!("%data {}", name))
    }
    // Constructor spelling selects a declared eliminator. The rest of
    // the kernel sees ordinary applications, lambdas and additive pairs.
    fn case_of(&mut self, k: &mut Kernel) -> Result<Id, String> {
        let scrutinee = self.atom(k)?;
        let motive = if self.eat("return") {
            Some(self.atom(k)?)
        } else {
            None
        };
        self.expect("of")?;
        self.eat("|");
        let mut elim = None;
        let mut arms = Vec::new();
        loop {
            let label = self.reference()?;
            let name = self.resolved(label)?;
            let c = k.lookup(&name)?;
            let info = k.constructor(c)?;
            let chosen = info.cases[usize::from(motive.is_some())];
            if let Some(previous) = elim {
                if previous != chosen {
                    return Err("case mixes constructors of different families".to_string());
                }
            } else {
                elim = Some(chosen);
                arms.resize(info.count, None);
            }
            if arms[info.position].is_some() {
                return Err(format!("duplicate case arm {}", name));
            }
            let base = self.locals.len();
            for hidden in info.implicit {
                if hidden && !self.eat("{") {
                    self.locals.push((String::new(), None));
                    continue;
                }
                let site = self.at;
                let n = self.name()?;
                self.tokens[site].local = Some(site);
                self.locals.push((n, Some(site)));
                if hidden {
                    self.expect("}")?;
                }
            }
            self.expect("=>")?;
            self.case_depth += 1;
            let branch = self.expr(k);
            self.case_depth -= 1;
            let mut body = branch?;
            while self.locals.len() > base {
                let (n, _) = self.locals.pop().unwrap();
                body = k.lambda(if n.is_empty() { "_".to_string() } else { n }, body);
            }
            arms[info.position] = Some(body);
            if !self.eat("|") {
                break;
            }
        }
        self.expect("end")?;
        let mut handlers = None;
        for arm in arms.into_iter().rev() {
            let body = arm.ok_or("non-exhaustive case".to_string())?;
            handlers = Some(match handlers {
                None => body,
                Some(t) => k.push(Node::Pair(body, t)),
            });
        }
        let mut f = elim.unwrap();
        if let Some(m) = motive {
            f = k.push(Node::App(f, m));
        }
        f = k.push(Node::App(f, scrutinee));
        Ok(k.push(Node::App(f, handlers.unwrap())))
    }
    fn signature(&mut self, k: &mut Kernel) -> Result<Id, String> {
        // A leading pi {X Y}. fixes the order of erased implicit
        // parameters. Elaborate their domains from occurrences in the
        // signature, just as for free uppercase names.
        let mut listed = Vec::new();
        let mut seen = HashSet::new();
        while self.peek() == "pi" && self.tokens[self.at + 1].text == "{" {
            self.at += 2;
            if self.peek() == "}" {
                return Err("expected a name in inferred pi binder".into());
            }
            while self.peek() != "}" {
                let site = self.at;
                let name = self.name()?;
                if name == "_" {
                    return Err("inferred pi binder needs a name".into());
                }
                if !seen.insert(name.clone()) {
                    return Err(format!("duplicate inferred pi parameter {}", name));
                }
                self.tokens[site].local = Some(site);
                listed.push((k.symbol(name), site));
            }
            self.expect("}")?;
            self.expect(".")?;
        }
        let ordered = listed.len();
        self.free = Some(listed);
        let raw = self.expr(k);
        let free = self.free.take().unwrap();
        let t = raw?;
        if free.is_empty() {
            return self.elaborate(k, t, None);
        }
        let (ty, inferred) =
            crate::elab::generalize(k, &self.written, t, &free, ordered, &self.scope)?;
        self.inferred = inferred;
        Ok(ty)
    }
    fn rhs(&mut self, k: &mut Kernel) -> Result<Id, String> {
        let base = self.locals.len();
        for &(token, _) in &self.inferred {
            self.locals
                .push((self.tokens[token].text.clone(), Some(token)));
        }
        let mut t = self.expr(k)?;
        while self.locals.len() > base {
            let (name, _) = self.locals.pop().unwrap();
            t = k.lambda(name, t);
        }
        Ok(t)
    }
    fn elaborate(&self, k: &mut Kernel, t: Id, expected: Option<Id>) -> Result<Id, String> {
        if !k.has_implicits && !k.signed && self.written.is_empty() {
            return Ok(t);
        }
        crate::elab::in_source(k, &self.written, t, expected, &self.scope)
    }
    pub fn objects(&self) -> &[Id] {
        &self.objects
    }

    pub fn into_program(self) -> (Program, Vec<Id>, String) {
        (self.program, self.objects, self.certificates)
    }

    pub fn with_discovery(mut self, driver: Discovery) -> Self {
        self.discovery = Some(driver);
        self
    }

    pub fn prelude(text: &str, k: &mut Kernel) -> Result<Program, String> {
        let mut p = Self::new(text)?;
        p.prelude = true;
        p.run(k, false)?;
        Ok(p.program)
    }

    pub fn incomplete(
        &mut self,
        first: usize,
        hole: usize,
        k: &mut Kernel,
    ) -> Result<Option<Incomplete<'_>>, String> {
        while self.at < first {
            self.decl(k)?;
        }
        if self.at != first {
            return Err("bad declaration boundary".to_string());
        }
        self.name()?;
        self.expect(":")?;
        self.inferred.clear();
        let ty = self.signature(k)?;
        k.check_closed(ty, TYPE, false)?;
        self.expect("=")?;
        self.markers = Some(Vec::new());
        let raw = self.rhs(k)?;
        self.expect(".")?;
        let end = self.tokens[self.at - 1].start + 1;
        let markers = self.markers.take().unwrap();
        if markers.first().map(|m| m.0) != Some(hole) {
            return Ok(None);
        }
        Ok(Some(Incomplete {
            raw,
            ty,
            markers,
            end,
            written: &self.written,
            objects: &self.objects,
        }))
    }

    /// Read a signature ending in a single synthesis request without
    /// executing it. Exporters can require an opaque signature.
    pub fn synthesis_goal(
        &mut self,
        k: &mut Kernel,
        syntax: Signature,
    ) -> Result<(String, Id), String> {
        self.read_synthesis_goal(k, syntax, None)
    }

    // Event signatures with local data blocks also check the unused
    // declarations. Record the ordinary names alongside the constructors
    // already collected by data(), in the same checked signature.
    fn read_synthesis_goal(
        &mut self,
        k: &mut Kernel,
        syntax: Signature,
        mut declarations: Option<&mut Vec<Id>>,
    ) -> Result<(String, Id), String> {
        let simple = matches!(syntax, Signature::Opaque);
        while self.peek() != "%synth" {
            let data = declarations.is_some() && self.peek() == "%data";
            if !data && !ident(self.peek()) {
                if simple {
                    return Err("expected a simple signature and one %synth".to_string());
                }
                if !matches!(self.peek(), "%data" | "%use" | "%check") {
                    return Err("bit search expects one query or a single final %synth".to_string());
                }
            }
            let start = self.at;
            let name = self.decl(k)?;
            if simple && self.tokens[start..self.at].iter().any(|t| t.text == "=") {
                return Err("search AIR expects opaque declarations".to_string());
            }
            if let Some(ids) = &mut declarations {
                if !data {
                    ids.push(k.lookup(&name)?);
                }
            }
        }
        self.expect("%synth")?;
        let name = self.constant_name()?;
        if self.scope.contains_key(&name) || k.lookup(&name).is_ok() {
            return Err("expected a fresh synthesis name".to_string());
        }
        self.expect(":")?;
        let goal = if simple {
            self.expr(k)?
        } else {
            self.signature(k)?
        };
        self.expect(".")?;
        if !self.peek().is_empty() {
            return Err("expected a single final synthesis directive".to_string());
        }
        k.check_closed(goal, TYPE, false)?;
        Ok((name, goal))
    }

    pub fn witness(&self, k: &mut Kernel, name: &str, goal: Id, text: &str) -> Result<Id, String> {
        let mut proof = Self::new(text)?;
        proof.scope = self.scope.clone();
        let term = proof.assignment(k, name, goal)?;
        if !proof.peek().is_empty() {
            return Err("extra witness material".to_string());
        }
        Ok(term)
    }

    // Read only the proposed right hand side. The binding, expected type
    // and initial signature come from the verifier's source, never the proof.
    fn assignment(&mut self, k: &mut Kernel, name: &str, ty: Id) -> Result<Id, String> {
        self.expect(name)?;
        self.expect("=")?;
        let t = self.expr(k)?;
        self.expect(".")?;
        let v = self.elaborate(k, t, Some(ty))?;
        k.check_closed(v, ty, true)?;
        Ok(v)
    }
    fn evidence(
        &mut self,
        k: &mut Kernel,
        proof: Option<&mut Certificate>,
        name: &str,
        ty: Id,
        request: Request,
    ) -> Result<(Id, String), String> {
        if let Some(proof) = proof {
            return Ok((proof.assignment(k, name, ty, request)?, "replayed".into()));
        }
        let driver = self.discovery.ok_or("expected supplied LF evidence")?;
        let text = k.propose(|worker| (driver.produce)(worker, &self.objects, request))?;
        let assignment = format!("{} = {}.\n", name, text);
        let term = self.witness(k, name, ty, &assignment)?;
        self.certificates.push_str(&assignment);
        Ok((term, text))
    }
    fn register(
        &mut self,
        k: &mut Kernel,
        name: &str,
        ty: Id,
        id: Id,
        line: usize,
    ) -> Result<(), String> {
        if self.discovery.is_some() {
            self.objects.push(id);
            k.project(&mut self.projection, |k| {
                self.program.clause(k, ty, line, name, true)
            })?;
        }
        Ok(())
    }
    pub fn decl(&mut self, k: &mut Kernel) -> Result<String, String> {
        let report = self.declaration(k, None)?;
        self.lower_search(k)?;
        Ok(report)
    }

    // Search uses the completed signature. Delay ANF until a later LF
    // declaration can own a fallback name in either a rule or a query.
    // Rule heads and LF families are disjoint, so appending search rules
    // in source order preserves the order of alternatives for every goal.
    fn lower_search(&mut self, k: &mut Kernel) -> Result<(), String> {
        for (line, t, form) in self.pending_search.drain(..) {
            match form {
                Search::Query { all } => self
                    .program
                    .query(k, t, all, &self.written)
                    .map_err(|e| format!("query at line {line}: {e}"))?,
                Search::Rule(name) => {
                    if !self.program.clause(k, t, line, &name, false)? {
                        return Err(format!(
                            "expected a relation in a first-order rule at line {line}"
                        ));
                    }
                }
            }
        }
        Ok(())
    }
    fn declaration(
        &mut self,
        k: &mut Kernel,
        replay: Option<&mut Certificate>,
    ) -> Result<String, String> {
        let solver_form = matches!(self.peek(), "%rule" | "%query");
        let report = self.declaration_body(k, replay)?;
        if solver_form || self.search_heads.is_empty() {
            return Ok(report);
        }
        // The editor, certificate verifier and ordinary checker all enter
        // here. Include names generated by %data and %use, in either order.
        if let Some(head) = self.search_heads.iter().filter(|s| k.declared(s)).min() {
            return Err(format!("LF name {} already has a search-only %rule", head));
        }
        Ok(report)
    }
    fn context_block(&mut self, k: &mut Kernel) -> Result<String, String> {
        let name = self.constant_name()?;
        if self.scope.contains_key(&name) {
            return Err(format!("duplicate LF name {}", name));
        }
        let full = format!("{}{}", self.prefix, name);
        self.expect(":")?;
        let has_params = self.eat("some");
        let mut fields = Vec::new();
        let mut parameters = 0;
        for params in [true, false] {
            if params && !has_params {
                continue;
            }
            if !params {
                self.expect("block")?;
            }
            let start = fields.len();
            while self.eat("{") {
                let q = if params || self.eat("0") {
                    Qty::Zero
                } else if self.eat("1") {
                    Qty::One
                } else {
                    if self.peek() == "w" && self.tokens[self.at + 1].text != ":" {
                        self.at += 1;
                    }
                    Qty::Many
                };
                let at = self.at;
                let label = self.name()?;
                self.expect(":")?;
                let domain = self.expr(k)?;
                self.expect("}")?;
                self.tokens[at].local = Some(at);
                self.locals.push((label.clone(), Some(at)));
                fields.push((q, domain, k.remember_name(label)));
            }
            if start == fields.len() {
                return Err("expected a nonempty context telescope".into());
            }
            if params {
                parameters = fields.len();
            }
        }
        self.expect(".")?;
        let length = fields.len() - parameters;
        let mut ty = crate::lf::NAT;
        while let Some((q, a, label)) = fields.pop() {
            self.locals.pop();
            ty = k.push(Node::Pi(q, a, ty, Binder::Named(label)));
        }
        let ty = self.elaborate(k, ty, None)?;
        k.block(full.clone(), ty, parameters, length)?;
        if !self.prefix.is_empty() {
            Arc::make_mut(&mut self.scope).insert(name, full.clone());
        }
        Ok(format!("%block {}", full))
    }
    fn declaration_body(
        &mut self,
        k: &mut Kernel,
        replay: Option<&mut Certificate>,
    ) -> Result<String, String> {
        self.inferred.clear();
        let line = self.tokens[self.at].line;
        self.members.clear();
        if self.eat("%data") {
            return self.data(k);
        }
        if self.eat("%use") {
            if self.eat("lists") {
                self.expect(".")?;
                self.load(k, library::Library::Lists)?;
                return Ok("%use lists".to_string());
            }
            self.expect("foundation")?;
            self.expect(".")?;
            self.load(k, library::Library::Foundation)?;
            return Ok("%use foundation".to_string());
        }
        if self.eat("%apply") {
            let short = self.constant_name()?;
            let owner = format!("{}{}", self.prefix, short);
            let id = k
                .lookup(&owner)
                .map_err(|_| "%apply requires a local family")?;
            self.expect("=")?;
            let mut path = Vec::new();
            while !self.eat(".") {
                if self.eat("fst") {
                    path.push(true);
                } else {
                    self.expect("snd")?;
                    path.push(false);
                }
            }
            k.register_application(id, path)?;
            return Ok(format!("%apply {}", short));
        }
        if self.eat("%freeze") {
            let mut families = Vec::new();
            while !self.eat(".") {
                let input = self.reference()?;
                families.push(self.resolved(input)?);
            }
            k.freeze(&families)?;
            return Ok("%freeze".into());
        }
        if self.eat("%block") {
            return self.context_block(k);
        }
        if self.eat("%worlds") {
            self.expect("(")?;
            let mut blocks = Vec::new();
            if !self.eat(")") {
                loop {
                    let input = self.reference()?;
                    blocks.push(self.resolved(input)?);
                    if self.eat(")") {
                        break;
                    }
                    self.expect("|")?;
                }
            }
            let mut families = Vec::new();
            while self.eat("(") {
                let input = self.reference()?;
                let name = self.resolved(input)?;
                let mut arity = 0;
                while self.eat("_") {
                    arity += 1;
                }
                self.expect(")")?;
                families.push((name, arity));
            }
            self.expect(".")?;
            k.worlds(&blocks, &families)?;
            return Ok("%worlds".into());
        }
        if self.eat("%terminates") {
            let key = self.name()?;
            if key == "_" {
                return Err("expected a named termination argument".into());
            }
            self.expect("(")?;
            let input = self.reference()?;
            let name = self.resolved(input)?;
            let mut pos = None;
            let mut arity = 0;
            while !self.eat(")") {
                let arg = self.name()?;
                if arg == key && pos.is_none() {
                    pos = Some(arity);
                } else if arg != "_" {
                    return Err("expected one termination argument and underscores".into());
                }
                arity += 1;
            }
            self.expect(".")?;
            k.order(&name, arity, pos.ok_or("missing termination argument")?)?;
            return Ok(format!("%terminates {}", name));
        }
        let coverage = self.eat("%covers");
        if coverage || self.eat("%mode") {
            use crate::lf::modes::Direction;
            let input = self.reference()?;
            let name = self.resolved(input)?;
            let mut args = Vec::new();
            let mut labels = HashSet::new();
            while !self.eat(".") {
                let dir = if self.eat("+") {
                    Direction::Input
                } else if self.eat("-") {
                    Direction::Output
                } else if self.eat("*") {
                    Direction::Any
                } else {
                    return Err("expected +, - or * in mode".into());
                };
                let label = self.name()?;
                if !labels.insert(label) {
                    return Err("mode argument names must be distinct".into());
                }
                args.push(dir);
            }
            if coverage {
                return crate::elab::coverage::covers(k, &name, &args);
            }
            k.mode(&name, &args)?;
            return Ok(format!("%mode {}", name));
        }
        if self.eat("%query") {
            let all = self.eat("all");
            self.search = true;
            self.query = true;
            let t = self.expr(k);
            self.query = false;
            self.search = false;
            let t = t?;
            self.expect(".")?;
            self.pending_search.push((line, t, Search::Query { all }));
            return Ok("query".to_string());
        }
        if self.eat("%rule") {
            let name = self.constant_name()?;
            if self.scope.contains_key(&name)
                || self.rules.contains(&name)
                || (!self.prelude && k.declared(&name))
            {
                return Err(format!("duplicate LF name {}", name));
            }
            self.expect(":")?;
            self.search = true;
            let t = self.expr(k)?;
            self.search = false;
            self.expect(".")?;
            // A rule supplies no LF evidence. Never install it as a way
            // to solve a declared family, including an opened import.
            let mut head = t;
            while let Node::Pi(_, _, body, _) = k.node(head) {
                head = body;
            }
            while let Node::App(f, _) = k.node(head) {
                head = f;
            }
            let head = k
                .spelling(head)
                .ok_or("expected a relation in a first-order rule")?;
            if k.declared(head) {
                if self.prelude {
                    return Ok(format!("%rule {}", name));
                }
                return Err(format!(
                    "%rule cannot conclude LF name {}. Use a typed constructor or a separate search predicate",
                    head
                ));
            }
            self.search_heads.insert(head.to_owned());
            self.pending_search
                .push((line, t, Search::Rule(name.clone())));
            self.rules.insert(name.clone());
            return Ok(format!("%rule {}", name));
        }
        if self.eat("%contra") {
            let name = self.constant_name()?;
            if self.scope.contains_key(&name)
                || self.rules.contains(&name)
                || k.lookup(&name).is_ok()
            {
                return Err(format!("duplicate LF name {}", name));
            }
            self.expect("=")?;
            let source = self.reference()?;
            let f = k.lookup(&self.resolved(source)?)?;
            let goal = Contraposition::new(k, f)?;
            let ty = goal.ty;
            let (term, text) = if self.eat("by") {
                let v = self.expr(k)?;
                let term = self.elaborate(k, v, Some(ty))?;
                (term, "checked".to_string())
            } else {
                self.evidence(k, replay, &name, ty, Request::Contrapose(goal))?
            };
            self.expect(".")?;
            goal.validate(k, term)?;
            let id = k.declare(&name, ty, Some(term))?;
            self.register(k, &name, ty, id, line)?;
            return Ok(format!("%contra {} = {}", name, text));
        }
        if self.eat("%synth") {
            let name = self.constant_name()?;
            if self.scope.contains_key(&name)
                || self.rules.contains(&name)
                || k.lookup(&name).is_ok()
            {
                return Err(format!("duplicate LF name {}", name));
            }
            self.expect(":")?;
            let a = self.signature(k)?;
            self.expect(".")?;
            k.check_closed(a, TYPE, false)?;
            let (v, text) = self.evidence(k, replay, &name, a, Request::Synthesize(a))?;
            let id = k.declare(&name, a, Some(v))?;
            self.register(k, &name, a, id, line)?;
            return Ok(format!("%synth {} = {}", name, text));
        }
        if self.eat("%find") {
            let name = self.constant_name()?;
            if self.scope.contains_key(&name) || self.rules.contains(&name) {
                return Err(format!("duplicate LF name {}", name));
            }
            self.expect("through")?;
            let bound = self
                .peek()
                .parse::<usize>()
                .map_err(|_| "expected a natural search bound".to_string())?;
            self.at += 1;
            self.expect(":")?;
            let a = self.expr(k)?;
            self.expect(".")?;
            let a = self.elaborate(k, a, Some(TYPE))?;
            k.check_closed(a, TYPE, false)?;
            let body = k.find_body(a)?;
            let (v, _) = self.evidence(k, replay, &name, a, Request::Find { body, bound })?;
            let Node::Counter(n, _) = k.node(v) else {
                return Err("expected a counterexample".to_string());
            };
            let raw = k.whnf(n)?;
            if !matches!(k.node(raw),Node::Num(w) if w.index_value().is_some_and(|x|x<=bound)) {
                return Err("counterexample outside search bound".to_string());
            }
            k.check_closed(v, a, true)?;
            k.declare(&name, a, Some(v))?;
            return Ok(format!("%find {} = {}", name, k.render(v, 8)));
        }
        let normalize = self.eat("%norm");
        if normalize || self.eat("%check") {
            let v = self.expr(k)?;
            self.expect(":")?;
            let a = self.expr(k)?;
            self.expect(".")?;
            let a = self.elaborate(k, a, None)?;
            let sort = k.classify(a)?;
            let v = self.elaborate(k, v, Some(a))?;
            if normalize {
                let nf = k.normal(v, a, sort != KIND)?;
                return Ok(format!("%norm = {}", k.render_normal(&nf, 128)));
            }
            k.check_closed(v, a, sort != KIND)?;
            return Ok("%check".to_string());
        }
        let name = self.constant_name()?;
        if self.scope.contains_key(&name) || self.rules.contains(&name) {
            return Err(format!("duplicate LF name {}", name));
        }
        let (a, sort, value) = if self.eat(":") {
            let a = self.signature(k)?;
            let sort = k.classify(a)?;
            let value = if self.eat("=") {
                let v = self.rhs(k)?;
                let v = self.elaborate(k, v, Some(a))?;
                k.check_closed(v, a, sort != KIND)?;
                Some(v)
            } else {
                None
            };
            (a, sort, value)
        } else {
            self.expect("=")?;
            let v = self.expr(k)?;
            let v = self.elaborate(k, v, None)?;
            let (a, sort) = k.infer_definition(v)?;
            (a, sort, Some(v))
        };
        self.expect(".")?;
        let name = if self.prefix.is_empty() {
            name
        } else {
            if k.lookup(&name).is_ok() {
                return Err(format!("duplicate LF name {}", name));
            }
            let full = format!("{}{}", self.prefix, name);
            Arc::make_mut(&mut self.scope).insert(name, full.clone());
            full
        };
        let id = k.declare(&name, a, value)?;
        if sort == TYPE {
            self.register(k, &name, a, id, line)?;
        } else if let (Some(driver), Some(rhs)) = (self.discovery, value) {
            (driver.lower)(&mut self.program, k, &name, a, rhs, line);
        }
        Ok(name)
    }
    pub fn run(&mut self, k: &mut Kernel, verbose: bool) -> Result<(), String> {
        if self.peek().is_empty() && self.at == 0 {
            return Err("empty LF source".to_string());
        }
        let verbose = verbose && !self.has_queries();
        while !self.peek().is_empty() {
            let start = self.tokens[self.at].line;
            match self.declaration(k, None) {
                Ok(msg) => {
                    if verbose {
                        self.reports.push((start, msg));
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
        self.lower_search(k)?;
        if let Some(discovery) = self.discovery {
            self.program.scope = self.scope.clone();
            self.program.resolve_aliases(k, discovery)?;
            if !self.program.queries.is_empty() {
                for query in &mut self.program.queries {
                    query.scope = self.scope.clone();
                }
                self.program.resolve_heads(k)?;
            }
        }
        Ok(())
    }
}

fn query_evidence(
    proof: &mut Parser,
    k: &mut Kernel,
    q: &crate::frontend::Query,
) -> Result<(Id, Id, Vec<Word>), String> {
    proof.expect("%check")?;
    let v = proof.expr(k)?;
    proof.expect(":")?;
    let claim = proof.expr(k)?;
    proof.expect(".")?;
    let goal = proof.elaborate(k, claim, None)?;
    k.check_closed(goal, TYPE, false)?;
    let mut inputs = Vec::new();
    if !q.inputs().is_empty() {
        proof.expect("%inputs")?;
        for _ in q.inputs() {
            let minus = proof.eat("-");
            let digits = proof.peek();
            if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
                return Err("expected integer query input".into());
            }
            for _ in digits.bytes() {
                k.tick()?;
            }
            inputs.push(if minus {
                k.pool.integer(&format!("-{digits}"))
            } else {
                k.pool.integer(digits)
            });
            proof.at += 1;
        }
        proof.expect(".")?;
    }
    q.matches_claim(k, goal, &inputs)?;
    let term = proof.elaborate(k, v, Some(goal))?;
    k.check_closed(term, goal, true)?;
    Ok((goal, term, inputs))
}

// A generated optimization law can consume its own allowance, but
// cannot supply declarations, change imports or spend the caller's fuel.
pub fn check_law(k: &mut Kernel, text: &str, scope: &Scope) -> Result<(), String> {
    let mut parser = Parser::new(text)?;
    parser.scope = scope.clone();
    k.isolated(&mut 1_000_000, |k| {
        if parser.peek() != "%check" {
            return Err("expected a single %check".into());
        }
        parser.decl(k)?;
        if !parser.peek().is_empty() {
            return Err("extra material after %check".into());
        }
        Ok(())
    })
}

// Normal typed answers discharge the same source obligations as certificates.
pub fn check_answer(k: &mut Kernel, q: &crate::frontend::Query, text: &str) -> Result<(), String> {
    read_answer(k, q, text, |_, _| Ok(()))
}

/// Read a checked ground claim before trial allocations are reclaimed.
/// Only owned values may escape, never kernel IDs or pooled words.
pub fn read_answer<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    read: impl FnOnce(&mut Kernel, Id) -> Result<T, String>,
) -> Result<T, String> {
    let mut left = 1_000_000;
    let result = k.isolated(&mut left, |k| {
        let mut proof = Parser::new(text)?;
        proof.scope = q.scope.clone();
        let (goal, ..) = query_evidence(&mut proof, k, q)?;
        if !proof.peek().is_empty() {
            return Err("extra answer material".into());
        }
        read(k, goal)
    });
    if left == 0 {
        return Err("LF answer budget exhausted".into());
    }
    result
}

enum Input<'a> {
    Text(Box<Parser>),
    Explicit(evidence::Reader<'a>),
}

// All formats obey the same source-driven order of declarations and queries.
// A graph supplies syntax where the text reader would have elaborated a term.
struct Certificate<'a> {
    input: Input<'a>,
    graph: Option<evidence::Graph>,
    total: usize,
}

impl Certificate<'_> {
    fn assignment(
        &mut self,
        k: &mut Kernel,
        name: &str,
        ty: Id,
        request: Request,
    ) -> Result<Id, String> {
        let term = match &mut self.input {
            Input::Text(proof) => proof.assignment(k, name, ty)?,
            Input::Explicit(reader) => {
                let (_, term) = reader.judgment(k)?;
                // Only the verifier's expected type may direct this check.
                k.check_closed(term, ty, true)?;
                term
            }
        };
        if let Some(g) = &mut self.graph {
            let kind = match request {
                Request::Synthesize(_) => format!("bind {name}"),
                Request::Find { bound, .. } => format!("find {name} {bound}"),
                Request::Contrapose(c) => format!("contra {name} {}", g.root(k, c.forward)?),
            };
            let goal = g.root(k, ty)?;
            let evidence = g.root(k, term)?;
            writeln!(g.text, "{kind} {goal} {evidence}").unwrap();
        }
        self.total += 1;
        Ok(term)
    }

    fn query(&mut self, k: &mut Kernel, q: &crate::frontend::Query) -> Result<(), String> {
        let (goal, term, inputs) = match &mut self.input {
            Input::Text(proof) => query_evidence(proof, k, q)?,
            Input::Explicit(reader) => {
                let (goal, term) = reader.judgment(k)?;
                k.check_closed(goal, TYPE, false)?;
                let inputs = reader.inputs(k, q.inputs().len())?;
                q.matches_claim(k, goal, &inputs)?;
                k.check_closed(term, goal, true)?;
                (goal, term, inputs)
            }
        };
        if let Some(g) = &mut self.graph {
            let goal = g.root(k, goal)?;
            let evidence = g.root(k, term)?;
            for decl in q.constants() {
                g.root(k, decl)?;
            }
            let mut roots = Vec::new();
            for n in inputs {
                let input = k.push(Node::Integer(n));
                roots.push(g.root(k, input)?);
            }
            for &def in &q.setup {
                writeln!(
                    g.text,
                    "query {}",
                    crate::anf::term(&q.nodes, def, k.pool())
                )
                .unwrap();
            }
            let pattern = crate::anf::term(q.pattern(), q.root, k.pool());
            writeln!(g.text, "query {pattern}\ncheck {goal} {evidence}").unwrap();
            for root in roots {
                writeln!(g.text, "input {root}").unwrap();
            }
        }
        self.total += 1;
        Ok(())
    }
}

fn check_certificate(
    mut input: Parser,
    mut k: Kernel,
    certificate: &str,
    compile: bool,
) -> Result<CertificateResult, String> {
    let body = certificate.strip_prefix(evidence::HEADER);
    let mut proof = Certificate {
        input: if let Some(body) = body {
            Input::Explicit(evidence::Reader::new(body, &input.scope))
        } else {
            let mut p = Parser::new(certificate)?;
            p.scope = input.scope.clone();
            Input::Text(Box::new(p))
        },
        graph: (compile || body.is_some()).then(|| evidence::Graph::new(&input.scope)),
        total: 0,
    };
    while !input.peek().is_empty() {
        let line = input.tokens[input.at].line;
        input
            .declaration(&mut k, Some(&mut proof))
            .map_err(|e| format!("replay at line {}: {}", line, e))?;
    }
    input.lower_search(&mut k)?;
    for q in &input.program.queries {
        if q.all {
            return Err("an answer cannot establish exhaustive enumeration".to_string());
        }
        proof.query(&mut k, q)?;
    }
    if let Input::Text(p) = &proof.input {
        if !p.peek().is_empty() {
            return Err("extra certificate material".into());
        }
    }
    if proof.total == 0 {
        return Err("no proof obligations".into());
    }
    let graph = proof.graph.map(|g| g.text);
    if body.is_some() && graph.as_deref() != Some(certificate) {
        return Err("noncanonical or mismatched LF evidence graph".into());
    }
    Ok(CertificateResult {
        total: proof.total,
        graph,
    })
}

struct CertificateResult {
    total: usize,
    graph: Option<String>,
}

impl CheckedImports<'_> {
    pub fn replay(self, source: &str, certificate: &str) -> Result<usize, String> {
        let (input, k) = self.enter(source)?;
        Ok(check_certificate(input, k, certificate, false)?.total)
    }
    pub fn compile_proof(self, source: &str, certificate: &str) -> Result<String, String> {
        let (input, k) = self.enter(source)?;
        Ok(check_certificate(input, k, certificate, true)?
            .graph
            .unwrap())
    }
}

pub fn replay(
    modules: &Modules,
    source: &str,
    certificate: &str,
    budget: usize,
) -> Result<usize, String> {
    modules.checked(budget)?.replay(source, certificate)
}

pub fn compile_proof(
    modules: &Modules,
    source: &str,
    certificate: &str,
    budget: usize,
) -> Result<String, String> {
    modules.checked(budget)?.compile_proof(source, certificate)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn propose(produce: Producer) {
        let mut k = Kernel::new(100_000);
        let mut source = Parser::new("%synth bad : void.")
            .unwrap()
            .with_discovery(Discovery {
                produce,
                lower: |_, _, _, _, _, _| (),
            });
        assert!(source.run(&mut k, false).is_err());
        assert!(!k.declared("injected"));
        assert!(!k.declared("bad"));
    }

    #[test]
    fn discovery_binds_only_replayable_evidence() {
        propose(|_, _, _| Ok("0".into()));
    }

    #[test]
    fn a_proposal_cannot_extend_its_own_signature() {
        propose(|k, _, _| {
            Parser::new("injected : void.")?.run(k, false)?;
            Ok("injected".into())
        });
    }

    #[test]
    fn law_requires_one_check_in_the_given_signature() {
        let mut k = Kernel::new(1);
        let scope = Scope::default();
        let result = check_law(&mut k, "invented : void. %check invented : void.", &scope);
        assert!(!k.declared("invented"));
        assert!(result.is_err());
        assert!(check_law(&mut k, "%check 1 : nat. %check 2 : nat.", &scope).is_err());
        assert!(check_law(&mut k, "%check 1 : void.", &scope).is_err());
    }

    #[test]
    fn law_checks_do_not_spend_the_callers_arena_or_fuel() {
        let mut k = Kernel::new(1);
        let words = k.pool().mark();
        let scope = Scope::default();
        let law = &format!("%check 1{} : nat.", "0".repeat(200));
        check_law(&mut k, law, &scope).unwrap();
        assert_eq!(words, k.pool().mark());
        k.tick().unwrap();
        assert!(k.tick().is_err());
        let stop = crate::lf::Interrupt::default();
        k.set_interrupt(&stop);
        stop.cancel();
        assert!(check_law(&mut k, law, &scope)
            .unwrap_err()
            .contains("cancelled"));
    }

    #[test]
    fn failed_library_keeps_only_prior_declarations() {
        for (kit, first, conflict) in [("foundation", "eq", "lift"), ("lists", "list", "cons")] {
            let mut k = Kernel::new(100_000);
            let text = format!("{conflict} : nat. %use {kit}.");
            let failure = Parser::new(&text).unwrap().run(&mut k, false).unwrap_err();
            assert!(failure.contains("duplicate LF"), "{failure}");
            assert!(k.declared(conflict));
            assert!(!k.declared(first), "{first} leaked from {kit}");
        }
    }

    #[test]
    fn trial_restores_the_signature() {
        let mut k = Kernel::new(100_000);
        k.trial(&mut 1_000, |k| {
            Parser::new("injected : void.")?.run(k, false)?;
            Ok(String::new())
        })
        .unwrap();
        assert!(!k.declared("injected"));
    }
}
