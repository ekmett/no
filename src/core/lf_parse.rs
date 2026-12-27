//! Surface LF. Resolve binders to de Bruijn indices during parsing.
pub use crate::contra::Contraposition;
use crate::frontend::{builtin, Program};
#[cfg(all(test, feature = "bench"))]
use crate::lf::answer_trace::Phase;
use crate::lf::evidence::GraphError;
use crate::lf::{evidence, Binder, CheckError, Id, Kernel, Node, KIND, TYPE};
use crate::number::{zero, Word};
use crate::scope::resolve;
pub(crate) use crate::scope::visible;
pub use crate::scope::Scope;
use crate::usage::Qty;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write;
use std::sync::Arc;
#[path = "class_declaration.rs"]
mod class_declaration;
#[path = "cursor.rs"]
mod cursor;
#[path = "equations.rs"]
mod equations;
#[path = "events.rs"]
pub mod events;
#[path = "expression.rs"]
mod expression;
#[path = "instance_declaration.rs"]
mod instance_declaration;
#[path = "layout.rs"]
mod layout;
#[path = "library.rs"]
mod library;
#[path = "modules.rs"]
mod modules;
#[path = "publication.rs"]
mod publication;
#[cfg(all(test, feature = "bench"))]
#[path = "../../tests/bench/schedule.rs"]
mod schedule_cases;
pub use modules::{CheckedImports, ImportFailure, Modules};

// Only a parser explicitly opened for discovery has either capability.
// For fixed source and evidence, replay must make the same decision with
// or without search code linked. Neither source nor proof can opt in.
#[derive(Clone, Copy)]
pub enum Request {
    Synthesize { ty: Id, written: Id },
    Contrapose(Contraposition),
    Find { body: Id, bound: usize },
}

// Opening a module contributes candidates. Direct imports separately
// determine which dictionaries those candidates may use.
#[derive(Clone, Copy)]
pub struct Candidates<'a> {
    pub objects: &'a [Id],
    pub scope: &'a Scope,
}

impl Candidates<'_> {
    // One declaration identity comparison. A checked binding can
    // mention an earlier object directly, without resolving its text
    // again or normalizing arbitrary terms during a proposal.
    pub fn binds(self, k: &Kernel, slot: usize, earlier: usize) -> bool {
        earlier < slot
            && self
                .objects
                .get(slot)
                .is_some_and(|&id| k.definition(id) == Some(self.objects[earlier]))
    }

    // Test the spelling in this scope without unfolding a definition
    // or traversing its private dependencies.
    pub fn visible_name(self, k: &Kernel, id: Id) -> bool {
        k.spelling(id).is_some_and(|name| visible(self.scope, name))
    }

    // A fixed operand or an abstracted motive may have been exposed by
    // unfolding a public definition. Inspect only its written syntax.
    pub fn visible(self, k: &mut Kernel, term: Id) -> Result<bool, String> {
        let mut pending = vec![term];
        while let Some(id) = pending.pop() {
            k.tick()?;
            let mut node = k.node(id);
            if matches!(node, Node::Const) && !self.visible_name(k, id) {
                return Ok(false);
            }
            let mut i = 0;
            while let Some((child, _)) = node.child(i) {
                pending.push(*child);
                i += 1;
            }
        }
        Ok(true)
    }
}

type Producer = fn(&mut Kernel, Candidates<'_>, Request) -> Result<String, String>;
type Propose<'a> = dyn FnMut(&mut Kernel, Candidates<'_>, Request) -> Result<String, String> + 'a;
type EditorSearch<'a> = dyn FnMut(Synthesis<'_>) -> Result<(), String> + 'a;
type Lower = fn(&mut Program, &Kernel, &str, &[Option<Id>], Id, usize);

#[derive(Clone, Copy)]
pub struct Discovery {
    pub produce: Producer,
    pub lower: Lower,
}

/// The raw declaration is only a proposal. Each edit is elaborated and
/// checked in the same signature as the original incomplete definition.
pub struct Incomplete<'a> {
    pub raw: Id,
    pub ty: Id,
    pub markers: Vec<(usize, Id)>,
    pub written: &'a HashSet<Id>,
    pub bindings: &'a crate::elab::Locals,
    pub candidates: Candidates<'a>,
    pub end: usize,
}

pub enum Signature {
    General,
    Opaque,
}

#[derive(Clone)]
pub struct Token {
    pub text: String,
    pub line: usize,
    pub start: usize,
    pub end: usize,
    separator: Option<layout::Separator>,
    case_keyword: bool,
    public_marker: bool,
    // References point to a declaration or a binder token in this document.
    pub local: Option<usize>,
}
impl Token {
    pub fn is_virtual(&self) -> bool {
        self.separator.is_some()
    }

    // "of" and "return" can also be user-defined names.
    pub fn is_case_keyword(&self) -> bool {
        self.case_keyword
    }

    pub fn is_contextual_keyword(&self) -> bool {
        self.case_keyword || self.public_marker
    }

    pub fn same_syntax(&self, other: &Self) -> bool {
        self.separator == other.separator
            && self.case_keyword == other.case_keyword
            && self.public_marker == other.public_marker
            && self.text == other.text
    }

    pub fn ends_declaration(&self) -> bool {
        self.separator == Some(layout::Separator::Declaration)
    }

    fn describe(&self) -> String {
        match self.separator {
            Some(separator) => separator.description().into(),
            None if self.text.is_empty() => "end of file".into(),
            None => format!("'{}'", self.text),
        }
    }
}

// The editor discards relational execution plans after each analysis.
// Reuse only the checked LF signature, search objects, and raw binder
// links. Rebuild all cross-declaration links against the current tokens.
type Member = (usize, usize, Vec<(usize, Id)>);

/// Editor metadata for a successful imported declaration. Its LF addresses
/// are relative to the kernel borrowed for this notification.
pub struct ImportedDecl {
    pub print_scope: crate::lf::PrintScope,
    pub end: usize,
    pub members: Vec<Member>,
    pub method_family: Option<Id>,
    pub inferred: Vec<(usize, Id)>,
}

pub type ImportObserver<'a> = dyn FnMut(&str, &Kernel, Parser, Vec<ImportedDecl>) + 'a;

struct Checked {
    rule: Option<(String, String)>,
    members: Vec<Member>,
    method_family: Option<Id>,
    end: usize,
    kernel: crate::lf::Mark,
    objects: usize,
    binders: Vec<Option<usize>>,
    report: String,
    inferred: Vec<(usize, Id)>,
}
pub struct Prefix {
    kernel: Kernel,
    history: modules::History,
    discovery: bool,
    header: (crate::lf::Mark, usize),
    start: usize,
    scope: Scope,
    objects: Vec<Id>,
    declarations: Vec<Checked>,
    // A choice depends on every remaining declaration. A changed
    // continuation must reopen it even if its own text is unchanged.
    choice: Option<usize>,
    recovery: Option<VecDeque<String>>,
    cursor: usize,
    valid: bool,
}
impl Prefix {
    // Callers may inspect the checked declarations, but cannot replace
    // the kernel while the module and declaration marks still refer to it.
    pub fn kernel(&self) -> &Kernel {
        &self.kernel
    }

    pub fn set_interrupt(&mut self, stop: &crate::lf::Interrupt) {
        self.kernel.set_interrupt(stop);
    }

    pub fn prepare(
        parser: &mut Parser,
        modules: &Modules,
        stop: &crate::lf::Interrupt,
    ) -> Result<Self, String> {
        Self::prepare_after(parser, modules, stop, None)
    }

    pub fn prepare_after(
        parser: &mut Parser,
        modules: &Modules,
        stop: &crate::lf::Interrupt,
        previous: Option<&Self>,
    ) -> Result<Self, String> {
        Self::prepare_recording(parser, modules, stop, previous, None).map_err(String::from)
    }

    /// Visit each freshly checked module before leaving its lexical scope.
    /// The parser owns the annotated tokens and starts at the module body.
    /// Reused and relocated imports are silent. No editor data is read back.
    pub fn prepare_observed(
        parser: &mut Parser,
        modules: &Modules,
        stop: &crate::lf::Interrupt,
        previous: Option<&Self>,
        observe: &mut ImportObserver<'_>,
    ) -> Result<Self, String> {
        Self::prepare_recording(parser, modules, stop, previous, Some(observe))
            .map_err(String::from)
    }

    /// Like prepare_observed, with attribution for sharing editor diagnostics.
    pub fn prepare_recording<'a>(
        parser: &mut Parser,
        modules: &'a Modules,
        stop: &crate::lf::Interrupt,
        previous: Option<&Self>,
        observe: Option<&mut ImportObserver<'_>>,
    ) -> Result<Self, ImportFailure<'a>> {
        let (kernel, history) = modules.editor(parser, stop, previous, observe)?;
        Ok(Self {
            history,
            discovery: parser.discovery.is_some(),
            header: (kernel.mark(), parser.objects.len()),
            start: parser.at,
            scope: parser.scope.clone(),
            kernel,
            objects: Vec::new(),
            declarations: Vec::new(),
            choice: None,
            recovery: None,
            cursor: 0,
            valid: true,
        })
    }
    pub fn resume(mut self, parser: &mut Parser, shared: usize) -> Self {
        let mut n = self.declarations.partition_point(|d| d.end <= shared);
        if shared < parser.tokens.len() || !self.valid {
            if let Some(choice) = self.choice.take() {
                n = n.min(choice);
            }
        }
        self.declarations.truncate(n);
        // An appended equation turns the preceding standalone signature
        // into a definition. Never keep that signature in its own scope.
        if self
            .declarations
            .last()
            .is_some_and(|d| parser.continues_signature(d.end - d.binders.len(), d.end))
        {
            self.declarations.pop();
        }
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
        self.check_inner(parser, None)
    }

    pub fn check_entry(
        &mut self,
        parser: &mut Parser,
        mut search: impl FnMut(Synthesis<'_>) -> Result<(), String>,
    ) -> Result<String, String> {
        self.check_inner(parser, Some(&mut search))
    }

    fn hit(&mut self, parser: &mut Parser) -> Option<String> {
        let first = parser.at;
        if let Some(hit) = self.declarations.get(self.cursor) {
            if let Some((name, head)) = &hit.rule {
                parser.rules.insert(name.clone());
                parser.search_heads.insert(head.clone());
            }
            for (t, local) in parser.tokens[first..hit.end].iter_mut().zip(&hit.binders) {
                t.local = *local;
            }
            parser.at = hit.end;
            parser.inferred = hit.inferred.clone();
            parser.members = hit.members.clone();
            parser.method_family = hit.method_family;
            self.cursor += 1;
            return Some(hit.report.clone());
        }
        None
    }

    fn check_inner(
        &mut self,
        parser: &mut Parser,
        search: Option<&mut EditorSearch<'_>>,
    ) -> Result<String, String> {
        if let Some(report) = self.hit(parser) {
            return Ok(report);
        }
        let first = parser.at;
        let mark = self.kernel.mark();
        let next = match search {
            Some(search) if self.valid && self.discovery && parser.discovery.is_some() => {
                self.check_suffix(parser, search)
            }
            _ => parser.decl(&mut self.kernel).map(Some),
        };
        let report = match next {
            Ok(Some(report)) => report,
            Ok(None) => return Ok(self.hit(parser).expect("completed editor branch")),
            Err(e) => {
                self.valid = false;
                self.kernel.discard_failed(mark);
                parser.locals.clear();
                parser.blocks.clear_scopes();
                parser.bindings.clear();
                parser.search = false;
                parser.written.clear();
                return Err(e);
            }
        };
        if !self.valid {
            return Ok(report);
        }

        self.declarations.push(Checked::capture(
            parser,
            &self.kernel,
            first,
            report.clone(),
        ));
        self.cursor += 1;
        Ok(report)
    }
    pub fn finish(mut self, parser: &mut Parser) -> Self {
        self.objects = std::mem::take(&mut parser.objects);
        if self.recovery.take().is_some() {
            self.valid = false;
        }
        self
    }
}

impl Checked {
    fn capture(parser: &Parser, k: &Kernel, first: usize, report: String) -> Self {
        let rule = if parser.tokens[first].text == "%rule" {
            let head = match parser.pending_search.last() {
                Some((_, _, Search::Rule(_, head))) => k.spelling(*head),
                _ => parser
                    .program
                    .clauses
                    .last()
                    .map(|c| builtin::spelling(&c.name)),
            };
            head.map(|head| (parser.tokens[first + 1].text.clone(), head.to_owned()))
        } else {
            None
        };
        Self {
            rule,
            end: parser.at,
            kernel: k.mark(),
            objects: parser.objects.len(),
            binders: parser.tokens[first..parser.at]
                .iter()
                .map(|t| t.local)
                .collect(),
            report,
            inferred: parser.inferred.clone(),
            members: parser.members.clone(),
            method_family: parser.method_family,
        }
    }
}

// This cursor is a disposable copy of an editor prefix. It never
// constructs a verifier-owned statement or extends the live document.
pub struct Previews<'a> {
    prefix: &'a Prefix,
    stop: &'a crate::lf::Interrupt,
    remaining: usize,
    kernel: Option<Kernel>,
    objects: Vec<Id>,
    rules: Vec<(usize, &'a (String, String))>,
}

impl Prefix {
    pub fn previews<'a>(&'a self, stop: &'a crate::lf::Interrupt) -> Previews<'a> {
        Previews {
            prefix: self,
            stop,
            remaining: self.declarations.len(),
            kernel: None,
            objects: Vec::new(),
            rules: Vec::new(),
        }
    }
}

impl Previews<'_> {
    /// Run one editor trial strictly before its first token. None means
    /// the cursor has no exact prefix for it. Trials must return owned
    /// results; every allocation made by the candidate will be discarded.
    pub fn at<T>(
        &mut self,
        first: usize,
        parser: &mut Parser,
        trial: impl FnOnce(&mut Parser, &mut Kernel) -> T,
    ) -> Option<T> {
        let p = self.prefix;
        let n = p.declarations[..self.remaining].partition_point(|d| d.end <= first);
        let saved = &p.declarations[..n];
        if first != saved.last().map_or(p.start, |d| d.end) {
            return None;
        }
        let (mark, limit) = saved.last().map_or(p.header, |d| (d.kernel, d.objects));
        if self.kernel.is_none() {
            self.kernel = Some(p.kernel.fork_at(mark, Some(self.stop)));
            self.objects.extend_from_slice(&p.objects[..limit]);
            self.rules = saved
                .iter()
                .filter_map(|d| Some((d.end, d.rule.as_ref()?)))
                .collect();
        }
        let kernel = self.kernel.as_mut()?;
        kernel.rewind(mark);
        self.remaining = n;
        parser.scope.clone_from(&p.scope);
        self.objects.truncate(limit);
        parser.objects = std::mem::take(&mut self.objects);
        self.rules
            .truncate(self.rules.partition_point(|(end, _)| *end <= first));
        for (_, (name, head)) in &self.rules {
            parser.rules.insert(name.clone());
            parser.search_heads.insert(head.clone());
        }
        let result = trial(parser, kernel);
        self.objects = std::mem::take(&mut parser.objects);
        Some(result)
    }
}

#[derive(Clone)]
enum Search {
    Rule(String, Id),
    Query { all: bool, public: Vec<usize> },
}

// Only the source can suspend checking to request an inhabitant.
// The selected name, goal, rule and source site are already fixed.
#[derive(Clone)]
struct Binding {
    name: String,
    ty: Id,
    request: Request,
    line: usize,
}
enum Declaration {
    Checked(String),
    Await(Binding),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Telescope {
    Open,
    Arrow,
}

// A bare square group can start a dotted telescope at a written dot.
// At a comma, a surrounding sequence gets priority. Explicit Π already
// commits to a telescope and never needs this disambiguation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Comma {
    Free,
    Reserved,
}

pub struct Parser {
    journal: cursor::Journal,
    // For [ its matching ]. For binder candidates the matched dot or first blocker.
    ends: Vec<usize>,
    #[cfg(test)]
    scanned: usize,
    discovery: Option<Discovery>,
    projection: usize,
    pub members: Vec<Member>,
    pub method_family: Option<Id>,
    prefix: String,
    free: Option<Vec<(Id, usize)>>,
    pub inferred: Vec<(usize, Id)>,
    pub scope: Scope,
    pub tokens: Vec<Token>,
    pub at: usize,
    locals: Vec<(String, Option<usize>)>,
    blocks: equations::Blocks,
    bindings: crate::elab::Locals,
    search: bool,
    // Application nodes marked at the source, before ANF or insertion.
    query: Option<(usize, Vec<Id>)>,
    markers: Option<Vec<(usize, Id)>>,
    // Explicit brace applications and anonymous constraint products.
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
// Mode, coverage and termination labels refer to coordinates. They
// do not bind LF terms and can use words such as +in and -out.
fn label(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty() && !s.contains("::") && (b[0].is_ascii_alphabetic() || b[0] == b'_')
}
pub fn ident(s: &str) -> bool {
    label(s)
        && !matches!(
            s,
            "type"
                | "let"
                | "in"
                | "where"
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
// Prefix operators in LF take atoms, without an application spine.
// Layout uses these same constructors to locate the end of a case head.
enum AtomOp {
    One(fn(Id) -> Node),
    Two(fn(Id, Id) -> Node),
    Three(fn(Id, Id, Id) -> Node),
}

impl AtomOp {
    fn read(word: &str) -> Option<Self> {
        Some(match word {
            "not" => Self::One(Node::Not),
            "inl" => Self::One(|x| Node::Inj(true, x)),
            "inr" => Self::One(|x| Node::Inj(false, x)),
            "fst" => Self::One(|x| Node::Proj(true, x)),
            "snd" => Self::One(|x| Node::Proj(false, x)),
            "counter" => Self::Two(Node::Counter),
            "unpack" => Self::Two(Node::Unpack),
            "cut" => Self::Two(Node::Cut),
            "cases" => Self::Three(Node::Cases),
            _ => return None,
        })
    }
}

fn precedence(token: &str) -> u8 {
    match token {
        "=" | "!=" | "<" | ">" | "<=" | ">=" => 1,
        "+" | "-" => 3,
        "*" | "/" | "%" => 5,
        "**" => 7,
        _ => 0,
    }
}

fn search_symbol(word: &str) -> bool {
    ident(word)
        || word.contains("::")
        || matches!(
            word,
            "not" | "decide" | "counter" | "inl" | "inr" | "cases" | "cut" | "fst" | "snd"
        )
}

impl Parser {
    pub fn new(src: &str) -> Result<Self, String> {
        let mut tokens: Vec<Token> = Vec::new();
        let mut layout = layout::Layout::default();
        let mut after_public = false;
        let mut line = 1;
        let mut base = 0;
        for (offset, s) in src.split('\n').enumerate() {
            line = offset + 1;
            let bytes = s.as_bytes();
            let name_end = |mut i: usize| {
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | 39))
                {
                    i += 1;
                }
                i
            };
            let mut i = 0;
            let mut column = 0;
            while i < bytes.len() {
                let start = i;
                let c = bytes[i];
                if c == b'#' {
                    break;
                }
                i += 1;
                if c.is_ascii_whitespace() {
                    column += if c == b'\t' { 8 - column % 8 } else { 1 };
                    continue;
                }
                if c == b'?' {
                    return Err(format!(
                        "line {}: use an uppercase variable such as X, or _ for a fresh variable",
                        line
                    ));
                }
                let glyph = if c.is_ascii() {
                    None
                } else {
                    s[start..]
                        .chars()
                        .next()
                        .filter(|&ch| matches!(ch, '⊸' | 'Π' | 'λ'))
                };
                if let Some(ch) = glyph {
                    i = start + ch.len_utf8();
                } else if c == b'"' {
                    while i < bytes.len() && bytes[i] != b'"' {
                        i += 1;
                    }
                    if i == bytes.len() {
                        return Err(format!("line {}: unterminated string", line));
                    }
                    i += 1;
                } else if c.is_ascii_alphanumeric() || c == b'_' {
                    i = name_end(i);
                    if s[i..].starts_with("::") && (c.is_ascii_alphabetic() || c == b'_') {
                        i = name_end(i + 2);
                        let (module, item) = s[start..i].split_once("::").unwrap();
                        if !ident(module) || !ident(item) {
                            return Err(format!("line {}: invalid qualified name", line));
                        }
                    }
                } else if s[start..].starts_with("->")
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
                // Scan complete names before layout. Only directives
                // and the linear arrow depend on declaration context.
                let first = layout.before(&mut tokens, line, column, &s[start..i])?;
                if c == b'%' && (first || after_public) {
                    i = name_end(i);
                } else if !layout.labels() && s[start..].starts_with("-o") {
                    i += 1;
                }
                // Layout sees one symbol. Keep the full source span
                // even when the parser uses its ASCII spelling.
                column += if glyph.is_some() { 1 } else { i - start };
                let mut token = Token {
                    case_keyword: false,
                    public_marker: false,
                    start: base + start,
                    end: base + i,
                    separator: None,
                    local: None,
                    text: if glyph == Some('⊸') {
                        "-o"
                    } else {
                        &s[start..i]
                    }
                    .to_string(),
                    line,
                };
                after_public = first && token.text == "public";
                layout.token(&mut token, first);
                tokens.push(token);
            }
            base += s.len() + 1;
        }
        layout.finish(&mut tokens);
        publication::mark(&mut tokens);
        tokens.push(Token {
            case_keyword: false,
            public_marker: false,
            start: src.len(),
            end: src.len(),
            separator: None,
            local: None,
            text: String::new(),
            line,
        });
        Ok(Self::from_tokens(tokens))
    }
    fn group_continues(&self, close: usize, comma: Comma) -> bool {
        let next = &self.tokens[close + 1];
        !next.is_virtual() && (next.text == "." || (next.text == "," && comma == Comma::Free))
    }

    // Probe with a local cursor. Memoize the end offset of each
    // outstanding candidate, on both a dot and a failed checkpoint.
    // Nested candidates already inspected can be jumped over.
    fn closes(&mut self, colon: usize) -> bool {
        use layout::Separator;
        let dot = |t: &Token| t.text == "." && !t.is_virtual();
        let stop = self.ends[colon];
        if stop != 0 {
            return dot(&self.tokens[stop]);
        }
        let mut opens = vec![(colon, false)];
        let mut frames = Vec::new();
        let mut floor = 0;
        let mut group = false;
        let mut i = colon + 1;
        loop {
            let t = &self.tokens[i];
            #[cfg(test)]
            {
                self.scanned += 1;
            }
            let text = t.text.as_str();
            if t.ends_declaration() || text.is_empty() {
                for (c, _) in opens {
                    self.ends[c] = i;
                }
                return false;
            }
            if matches!(text, "(" | "{" | "[" | "<")
                || t.starts_locals()
                || (text == "of" && t.is_case_keyword())
            {
                // Within a domain, only an explicit Π or a sibling
                // binder can take a comma. A list argument f [x]
                // cannot take the domain's dot either.
                let bracket = if text == "[" {
                    match self.tokens[i - 1].text.as_str() {
                        "Π" => Some(Comma::Free),
                        "," if group => Some(Comma::Free),
                        ":" | "." | "->" | "-o" | "=>" | "in" => Some(Comma::Reserved),
                        _ => None,
                    }
                } else {
                    None
                };
                frames.push((floor, group, bracket));
                floor = opens.len();
                group = false;
            } else if t.is_virtual() || matches!(text, ")" | "}" | "]" | ">" | "=") {
                // A colon left open in braces starts an implicit group.
                // A bare application argument such as f {x} cannot
                // absorb the enclosing telescope's dot.
                let implicit = match text {
                    "}" if opens.len() > floor => self.group_continues(i, Comma::Free),
                    "]" => frames
                        .last()
                        .and_then(|f| f.2)
                        .is_some_and(|comma| self.group_continues(i, comma)),
                    _ => false,
                };
                for (c, _) in opens.drain(floor..) {
                    self.ends[c] = i;
                }
                if opens.is_empty() {
                    return false;
                }
                group = false;
                if matches!(text, ")" | "}" | "]" | ">")
                    || t.ends_locals()
                    || t.separator == Some(Separator::Case)
                {
                    (floor, group, _) = frames.pop().unwrap();
                    if implicit {
                        opens.push((i, group));
                        group = false;
                    }
                }
            } else if text == ":" {
                let stop = self.ends[i];
                if stop != 0 {
                    if !dot(&self.tokens[stop]) {
                        opens.push((i, group));
                    }
                    i = stop + usize::from(!group && dot(&self.tokens[stop]));
                    group = false;
                    continue;
                }
                opens.push((i, group));
                group = false;
            } else if text == "," && opens.len() > floor {
                group = true;
            } else if dot(t) && opens.len() > floor {
                loop {
                    let (at, sibling) = opens.pop().unwrap();
                    self.ends[at] = i;
                    if !sibling {
                        break;
                    }
                }
                if opens.is_empty() {
                    return true;
                }
                group = false;
            }
            i += 1;
        }
    }

    fn from_tokens(mut tokens: Vec<Token>) -> Self {
        // Index nested list delimiters once so expression heads can
        // inspect their continuation without rescanning list contents.
        let mut ends = vec![0; tokens.len()];
        let mut brackets = Vec::new();
        for (i, token) in tokens.iter().enumerate() {
            match token.text.as_str() {
                "[" => brackets.push(i),
                "]" => {
                    if let Some(open) = brackets.pop() {
                        ends[open] = i;
                    }
                }
                _ => {}
            }
        }
        Self {
            ends,
            #[cfg(test)]
            scanned: 0,
            journal: cursor::Journal::default(),
            blocks: equations::Blocks::index(&mut tokens),
            bindings: crate::elab::Locals::default(),
            discovery: None,
            projection: 0,
            members: Vec::new(),
            method_family: None,
            prefix: String::new(),
            free: None,
            inferred: Vec::new(),
            scope: Scope::default(),
            tokens,
            at: 0,
            locals: Vec::new(),
            search: false,
            query: None,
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
        }
    }
    // Skip the whole declaration, including any constructor rows.
    pub fn recover(&mut self, first: usize) {
        let after = |start: usize| {
            self.tokens[start..]
                .iter()
                .position(Token::ends_declaration)
                .map_or(self.tokens.len() - 1, |i| start + i + 1)
        };
        let next = after(first);
        self.at = if self.continues_signature(first, next) {
            after(next)
        } else {
            next
        };
    }
    pub fn has_all_queries(&self) -> bool {
        self.tokens
            .windows(2)
            .any(|pair| pair[0].text == "%query" && pair[1].text == "all")
    }
    pub fn has_queries(&self) -> bool {
        self.tokens.iter().any(|t| t.text == "%query")
    }
    fn peek(&self) -> &str {
        &self.tokens[self.at].text
    }
    fn eat(&mut self, t: &str) -> bool {
        if self.peek() == t
            && (!matches!(t, "." | "end" | "%end") || self.tokens[self.at].is_virtual())
        {
            self.at += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, t: &str) -> Result<(), String> {
        if self.eat(t) {
            Ok(())
        } else if self.peek() == t {
            Err(format!("unexpected explicit '{t}', use indentation"))
        } else {
            let expected = match t {
                "." => "end of declaration".into(),
                "end" => "end of case".into(),
                "%end" => "end of declaration block".into(),
                _ => format!("'{t}'"),
            };
            Err(format!(
                "expected {expected}, found {}",
                self.tokens[self.at].describe()
            ))
        }
    }
    // A leading untyped brace group orders inferred parameters in
    // a signature. A colon still introduces an ordinary implicit type.
    pub fn ordered_end(tokens: &[Token], at: usize) -> Option<usize> {
        if tokens.get(at)?.text != "{" {
            return None;
        }
        let mut i = at + 1;
        while ident(&tokens.get(i)?.text) {
            i += 1;
        }
        (tokens[i].text == "}" && tokens.get(i + 1)?.text == "->").then_some(i + 2)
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
        self.name_if(ident)
    }
    fn name_if(&mut self, allowed: fn(&str) -> bool) -> Result<String, String> {
        if self.tokens[self.at].is_virtual() || !allowed(self.peek()) {
            return Err(format!(
                "expected name, found {}",
                self.tokens[self.at].describe()
            ));
        }
        let s = self.peek().to_string();
        self.at += 1;
        Ok(s)
    }
    fn leaf(&mut self, k: &mut Kernel) -> Result<Id, CheckError> {
        if let Some(markers) = &mut self.markers {
            if self.tokens[self.at].text == "_" && !self.locals.iter().any(|(n, _)| n == "_") {
                let id = k.symbol("_".to_string());
                markers.push((self.at, id));
                self.at += 1;
                return Ok(id);
            }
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
            if let Some((head, _)) = &self.query {
                if self.peek() == "public"
                    && self.at != *head
                    && (self.tokens[self.at].public_marker
                        || self.has_argument(self.at + 1)
                            && !k.declared(&self.resolved("public".into())?))
                {
                    return Err("public must precede a top-level query argument".into());
                }
            }
            if search_symbol(self.peek()) {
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
                    self.resolved(name).map_err(CheckError::Source)?
                }));
            }
        }
        if self.eat("type") {
            return Ok(TYPE);
        }
        if self.eat("decide") {
            return Ok(k.push(Node::Decide));
        }
        if !self.search && self.eat("-") {
            if self.peek().is_empty() || !self.peek().bytes().all(|c| c.is_ascii_digit()) {
                return Err(CheckError::Source(
                    "expected digits in a negative integer".into(),
                ));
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
        let name = self.reference().map_err(CheckError::Source)?;
        if let Some((site, key)) = self.alias(&name) {
            self.tokens[self.at - 1].local = Some(site);
            return Ok(key);
        }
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
        let resolved = self.resolved(name).map_err(CheckError::Source)?;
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
        Err(CheckError::Source(format!("unknown LF name {}", resolved)))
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
    // Translate the marked application nodes to source positions before
    // normalizing operands or inserting implicit arguments. A marker in an
    // infix subexpression cannot be reassigned to another argument.
    fn public_positions(
        &self,
        k: &mut Kernel,
        mut term: Id,
        mut marked: Vec<Id>,
    ) -> Result<Vec<usize>, String> {
        if marked.is_empty() {
            return Ok(marked);
        }
        let mut positions = Vec::with_capacity(marked.len());
        let mut count = 0;
        while let Node::App(head, _) = k.node(term) {
            k.tick()?;
            if marked.last() == Some(&term) {
                marked.pop();
                positions.push(count);
            }
            count += 1;
            term = head;
        }
        if !marked.is_empty() || !k.spelling(term).is_some_and(search_symbol) {
            return Err("public must precede a top-level query argument".into());
        }
        positions.reverse();
        for i in &mut positions {
            *i = count - 1 - *i;
        }
        Ok(positions)
    }

    fn has_argument(&self, at: usize) -> bool {
        let token = &self.tokens[at];
        let text = token.text.as_str();
        if token.is_virtual() || text == "where" || text == "+" {
            return false;
        }
        !matches!(
            text,
            "" | "}" | "]" | "|" | ":" | "." | "," | ">" | ")" | "->" | "-o" | "&" | "=" | "=>"
        ) && (!self.search || precedence(text) == 0)
    }

    // Only look for binders at the start of a whole expression.
    // Do not resolve a name until we know whether it introduces a
    // variable. Application arguments still take one atom, so a lambda
    // passed to a function must be enclosed in parentheses.
    fn lambda_head(&self) -> bool {
        let mut i = self.at;
        while let Some(token) = self.tokens.get(i) {
            let s = token.text.as_str();
            if token.is_virtual() || !ident(s) {
                return i > self.at && s == "=>";
            }
            i += 1;
        }
        false
    }
    // Only the start of an expression can introduce a binder. A
    // parenthesized application or anonymous domain has no such colon.
    fn binder_head(&mut self) -> Option<Telescope> {
        if self.search {
            return None;
        }
        if self.peek() == "{" {
            return Some(Telescope::Open);
        }
        let paren = self.peek() == "(";
        let mut i = self.at + usize::from(paren);
        if self.tokens[i]
            .text
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_digit)
        {
            i += 1;
        }
        let first = i;
        while !self.tokens[i].is_virtual() && ident(&self.tokens[i].text) {
            i += 1;
        }
        if i == first || self.tokens[i].text != ":" {
            return None;
        }
        match (paren, self.closes(i)) {
            (false, true) => Some(Telescope::Open),
            (true, false) => Some(Telescope::Arrow),
            _ => None,
        }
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
    // A class method signature is open in the class parameter. An
    // instance method equation has the usual argument and local scopes.
    fn methods(
        &mut self,
        k: &mut Kernel,
        mut parse: impl FnMut(&mut Self, &mut Kernel) -> Result<Id, String>,
    ) -> Result<Vec<(usize, Id)>, String> {
        self.expect("where")?;
        if self.tokens[self.at].is_virtual() || self.peek().is_empty() {
            return Err("expected at least one method".into());
        }
        let mut methods = Vec::new();
        while !self.eat("%end") {
            let site = self.at;
            self.constant_name()?;
            let term = parse(self, k)?;
            self.expect(".")?;
            self.members.push((site, self.at - 1, Vec::new()));
            methods.push((site, term));
        }
        self.expect(".")?;
        Ok(methods)
    }
    fn class(&mut self, k: &mut Kernel) -> Result<String, String> {
        let site = self.at;
        self.constant_name()?;
        let param = self.at;
        let name = self.name()?;
        if name == "_" {
            return Err("expected a named class parameter".into());
        }
        self.tokens[param].local = Some(param);
        let depth = self.locals.len();
        self.locals.push((name, Some(param)));
        let methods = self.methods(k, |p, k| {
            p.expect(":")?;
            p.expr(k)
        });
        self.locals.truncate(depth);
        self.lower_class(k, site, param, methods?)
    }
    fn instance(&mut self, k: &mut Kernel) -> Result<String, String> {
        let site = self.at;
        if self.tokens.get(site + 1).is_some_and(|t| t.text == ":") {
            return Err(
                "expected %instance followed by a class application, without a name".into(),
            );
        }
        // Instance heads are closed. Do not generalize free names as in a signature.
        let raw = self.expr(k)?;
        let ty = self.elaborate(k, raw, Some(TYPE))?;
        let methods = self.methods(k, |p, k| {
            let args = p.equation_args()?;
            p.rhs(k, args, false)
        })?;
        self.lower_instance(k, site, ty, methods)
    }
    fn data(&mut self, k: &mut Kernel) -> Result<String, String> {
        let name = self.constant_name()?;
        self.expect(":")?;
        let kind = self.expr(k)?;
        let kind = self.elaborate(k, kind, None)?;
        if k.classify(kind)? != KIND {
            return Err("expected data family kind".to_string());
        }
        self.expect("where")?;
        let family = self.data_name(k, &name, kind)?;
        let mut ctors = Vec::new();
        while self.peek() != "%end" {
            if self.tokens[self.at].is_virtual() || self.peek().is_empty() {
                return Err("expected at least one constructor".into());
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
            let line = self.tokens[self.members[i].0].line;
            let full = k.spelling(c).unwrap().to_string();
            let projected = self
                .program
                .clause(k, k.constant_type(c), line, &full, true)?;
            self.program.register_object(k, c, line, projected)?;
        }
        self.inferred.clear();
        Ok(format!("%data {}", name))
    }
    fn signature(&mut self, k: &mut Kernel) -> Result<Id, String> {
        self.signature_site(k)
            .map(|(ty, _)| ty)
            .map_err(String::from)
    }
    // Keep the syntax before generalization and implicit insertion.
    // It can supply literal operands only after the full goal checks.
    fn signature_site(&mut self, k: &mut Kernel) -> Result<(Id, Id), CheckError> {
        // A leading {X Y} -> fixes the order of erased implicit
        // parameters. Elaborate their domains from occurrences in the
        // signature, just as for free uppercase names.
        let mut listed = Vec::new();
        let mut seen = HashSet::new();
        while Self::ordered_end(&self.tokens, self.at).is_some() {
            self.at += 1;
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
                    return Err(format!("duplicate inferred pi parameter {}", name).into());
                }
                self.tokens[site].local = Some(site);
                listed.push((k.symbol(name), site));
            }
            self.expect("}")?;
            self.expect("->")?;
        }
        let ordered = listed.len();
        self.free = Some(listed);
        let raw = self.source_expr(k, Comma::Free);
        let free = self.free.take().unwrap();
        let t = raw?;
        if free.is_empty() {
            return Ok((self.elaborate(k, t, None)?, t));
        }
        let (ty, inferred) = crate::elab::generalize(
            k,
            &self.written,
            t,
            &free,
            ordered,
            &self.scope,
            &self.bindings,
        )?;
        self.inferred = inferred;
        Ok((ty, t))
    }
    fn elaborate(&self, k: &mut Kernel, t: Id, expected: Option<Id>) -> Result<Id, String> {
        self.elaborate_with_kind(k, t, expected).map(|(v, _)| v)
    }
    fn elaborate_with_kind(
        &self,
        k: &mut Kernel,
        t: Id,
        expected: Option<Id>,
    ) -> Result<(Id, Option<Id>), String> {
        if !k.has_implicits && !k.signed && self.written.is_empty() && self.bindings.is_empty() {
            return Ok((t, None));
        }
        crate::elab::in_bindings(k, &self.written, t, expected, &self.scope, &self.bindings)
    }
    pub fn candidates(&self) -> Candidates<'_> {
        Candidates {
            objects: &self.objects,
            scope: &self.scope,
        }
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
        if self.tokens[first].public_marker {
            self.at += 1;
        }
        self.name()?;
        self.expect(":")?;
        self.inferred.clear();
        self.bindings.clear();
        let ty = self.signature(k)?;
        k.check_closed(ty, TYPE, false)?;
        let Some(args) = self.equation(first)? else {
            return Ok(None);
        };
        self.markers = Some(Vec::new());
        let raw = self.rhs(k, args, false)?;
        self.expect(".")?;
        let end = self.tokens[self.at - 1].end;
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
            bindings: &self.bindings,
            candidates: self.candidates(),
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
            if self.tokens[self.at].public_marker && self.tokens[self.at + 1].text == "%synth" {
                self.at += 1;
                break;
            }
            let data = declarations.is_some() && self.peek() == "%data";
            if !data && !ident(self.peek()) {
                if simple {
                    return Err("expected a simple signature and one %synth".to_string());
                }
                if !matches!(
                    self.peek(),
                    "%data" | "%use" | "%check" | "%class" | "%instance"
                ) {
                    return Err("bit search expects one query or a single %synth".to_string());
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
        self.bindings.clear();
        self.expect(name)?;
        self.expect("=")?;
        let t = self.equation_body(k, false)?;
        self.expect(".")?;
        let v = self.elaborate(k, t, Some(ty))?;
        k.check_closed(v, ty, true)?;
        Ok(v)
    }
    fn discover(
        &mut self,
        k: &mut Kernel,
        b: &Binding,
        producer: Option<&mut Propose<'_>>,
    ) -> Result<(Id, String), String> {
        let mut driver = self.discovery.ok_or("expected supplied LF evidence")?;
        let propose = producer.unwrap_or(&mut driver.produce);
        let text = k.propose(|worker| propose(worker, self.candidates(), b.request))?;
        self.accept(k, b, text)
    }

    fn accept(
        &mut self,
        k: &mut Kernel,
        b: &Binding,
        text: String,
    ) -> Result<(Id, String), String> {
        let assignment = format!("{} = {}\n", b.name, text);
        let term = self.witness(k, &b.name, b.ty, &assignment)?;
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
            let projected = k.project(&mut self.projection, |k| {
                let projected = self.program.clause(k, ty, line, name, true)?;
                self.program.register_object(k, id, line, projected)?;
                Ok::<_, String>(projected)
            })?;
            if projected {
                self.qualify(k);
            }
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
                Search::Query { all, public } => self
                    .program
                    .marked_query(k, t, all, &self.written, &self.scope, public)
                    .map_err(|e| format!("query at line {line}: {e}"))?,
                Search::Rule(name, _) => {
                    if !self.program.clause(k, t, line, &name, false)? {
                        return Err(format!(
                            "expected a relation in a first-order rule at line {line}"
                        ));
                    }
                }
            }
        }
        if self.peek().is_empty() {
            self.program.check_public_locals()?;
        }
        Ok(())
    }
    fn declaration(
        &mut self,
        k: &mut Kernel,
        producer: Option<&mut Propose<'_>>,
    ) -> Result<String, String> {
        match self.start(k)? {
            Declaration::Checked(msg) => Ok(msg),
            Declaration::Await(binding) => {
                let (term, text) = self.discover(k, &binding, producer)?;
                self.finish(k, &binding, term, &text).map_err(String::from)
            }
        }
    }

    fn check_heads(&self, k: &Kernel) -> Result<(), String> {
        // The editor, certificate verifier and ordinary checker all enter
        // here. Include names generated by %data and %use, in either order.
        if let Some(head) = self.search_heads.iter().filter(|s| k.declared(s)).min() {
            return Err(format!("LF name {} already has a search-only %rule", head));
        }
        Ok(())
    }

    fn finish(
        &mut self,
        k: &mut Kernel,
        b: &Binding,
        term: Id,
        text: &str,
    ) -> Result<String, CheckError> {
        let name = &b.name;
        let report = match b.request {
            Request::Contrapose(goal) => {
                goal.validate(k, term)?;
                format!("%contra {} = {}", name, text)
            }
            Request::Synthesize { .. } => format!("%synth {} = {}", name, text),
            Request::Find { bound, .. } => {
                let Node::Counter(n, _) = k.node(term) else {
                    return Err("expected a counterexample".into());
                };
                let raw = k.whnf(n)?;
                if !matches!(k.node(raw),Node::Num(w) if w.index_value().is_some_and(|x|x<=bound)) {
                    return Err("counterexample outside search bound".into());
                }
                k.check_closed(term, b.ty, true)?;
                format!("%find {} = {}", name, k.render(term, 8))
            }
        };
        let id = k.declare_source(name, b.ty, Some(term))?;
        if !matches!(b.request, Request::Find { .. }) {
            self.register(k, name, b.ty, id, b.line)?;
        }
        self.check_heads(k)?;
        Ok(report)
    }

    fn start(&mut self, k: &mut Kernel) -> Result<Declaration, String> {
        self.checked_start(k).map_err(String::from)
    }
    fn checked_start(&mut self, k: &mut Kernel) -> Result<Declaration, CheckError> {
        self.observed_start(k, None)
    }
    fn observed_start(
        &mut self,
        k: &mut Kernel,
        failed: Option<&mut Option<(Id, Id)>>,
    ) -> Result<Declaration, CheckError> {
        self.bindings.clear();
        self.inferred.clear();
        self.members.clear();
        self.method_family = None;
        let line = self.tokens[self.at].line;
        let first = self.at;
        if self.tokens[first].public_marker {
            self.at += 1;
            if self.peek() == "%synth" && !self.prefix.is_empty() {
                return Err("imported files cannot request synthesis".into());
            }
        }
        if matches!(self.peek(), "%contra" | "%synth" | "%find") {
            let directive = self.at;
            self.at += 1;
            let name = self.constant_name()?;
            let find = self.tokens[directive].text == "%find";
            if self.scope.contains_key(&name)
                || self.rules.contains(&name)
                || (!find && k.lookup(&name).is_ok())
            {
                return Err(CheckError::Source(format!("duplicate LF name {}", name)));
            }
            let (ty, request) = match self.tokens[directive].text.as_str() {
                "%contra" => {
                    self.expect("=")?;
                    let source = self.reference()?;
                    let f = k.lookup(&self.resolved(source)?)?;
                    let goal = Contraposition::new(k, f)?;
                    (goal.ty, Request::Contrapose(goal))
                }
                "%find" => {
                    self.expect("through")?;
                    let bound = self.peek().parse::<usize>().map_err(|_| {
                        CheckError::Source("expected a natural search bound".into())
                    })?;
                    self.at += 1;
                    self.expect(":")?;
                    let a = self.expr(k)?;
                    self.expect(".")?;
                    let ty = self.elaborate(k, a, Some(TYPE))?;
                    k.check_closed(ty, TYPE, false)?;
                    let body = k.find_body(ty)?;
                    (ty, Request::Find { body, bound })
                }
                _ => {
                    self.expect(":")?;
                    let (ty, written) = self.signature_site(k)?;
                    self.expect(".")?;
                    k.check_closed(ty, TYPE, false)?;
                    (ty, Request::Synthesize { ty, written })
                }
            };
            let b = Binding {
                name,
                ty,
                request,
                line,
            };
            if matches!(request, Request::Contrapose(_)) {
                if self.eat("by") {
                    let v = self.expr(k)?;
                    let term = self.elaborate(k, v, Some(ty))?;
                    self.expect(".")?;
                    return self
                        .finish(k, &b, term, "checked")
                        .map(Declaration::Checked);
                }
                self.expect(".")?;
            }
            return Ok(Declaration::Await(b));
        }

        let search = matches!(self.peek(), "%rule" | "%query");
        let report = self.declaration_body(k, first, failed)?;
        if !search {
            self.check_heads(k)?;
        }
        Ok(Declaration::Checked(report))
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
    fn termination(&mut self, k: &mut Kernel) -> Result<String, String> {
        use crate::lf::modes::OrderPattern;
        // Each name selects one coordinate in every family. Record the
        // declaration site as well so editor references follow the tuple.
        let tuple = self.eat("{");
        let mut keys = HashMap::new();
        while !tuple || !self.eat("}") {
            let site = self.at;
            let key = self.name_if(label)?;
            if key == "_" {
                return Err("expected a named termination argument".into());
            }
            if keys.insert(key, (keys.len(), site)).is_some() {
                return Err("termination arguments must be distinct".into());
            }
            self.tokens[site].local = Some(site);
            if !tuple {
                break;
            }
        }
        if tuple && keys.len() < 2 {
            return Err("a lexicographic order needs at least two arguments".into());
        }
        let mut patterns = Vec::new();
        while self.eat("(") {
            let input = self.reference()?;
            let name = self.resolved(input)?;
            let mut positions = vec![None; keys.len()];
            let mut arity = 0;
            while !self.eat(")") {
                let site = self.at;
                let arg = self.name_if(label)?;
                if arg != "_" {
                    let &(index, key) = keys.get(&arg).ok_or("unknown termination argument")?;
                    if positions[index].replace(arity).is_some() {
                        return Err("expected one termination argument per coordinate".into());
                    }
                    self.tokens[site].local = Some(key);
                }
                arity += 1;
            }
            let positions = positions
                .into_iter()
                .collect::<Option<_>>()
                .ok_or("missing termination argument")?;
            patterns.push(OrderPattern {
                name,
                arity,
                positions,
            });
        }
        self.expect(".")?;
        k.order(&patterns)?;
        let names = patterns.into_iter().map(|p| p.name).collect::<Vec<_>>();
        Ok(format!("%terminates {}", names.join(" ")))
    }

    // The layout token ends this declaration for every assignment.
    // Let ordinary expression checking handle every nonempty body.
    fn require_expression(&self) -> Result<(), CheckError> {
        let t = &self.tokens[self.at];
        if t.ends_declaration() {
            return Err(CheckError::Source(format!(
                "expected name, found {}",
                t.describe()
            )));
        }
        Ok(())
    }

    fn declaration_body(
        &mut self,
        k: &mut Kernel,
        first: usize,
        failed: Option<&mut Option<(Id, Id)>>,
    ) -> Result<String, CheckError> {
        let line = self.tokens[self.at].line;
        if self.eat("%class") {
            return self.class(k).map_err(CheckError::from);
        }
        if self.eat("%instance") {
            return self.instance(k).map_err(CheckError::from);
        }
        if self.eat("%data") {
            return self.data(k).map_err(CheckError::from);
        }
        if self.eat("%use") {
            let name = self.name()?;
            let lib = library::Library::resolve(&name)
                .ok_or_else(|| format!("unknown library '{name}'"))?;
            self.expect(".")?;
            self.load(k, lib)?;
            return Ok(format!("%use {name}"));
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
            return self.context_block(k).map_err(CheckError::from);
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
            return self.termination(k).map_err(CheckError::from);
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
                let label = self.name_if(label)?;
                if !labels.insert(label) {
                    return Err("mode argument names must be distinct".into());
                }
                args.push(dir);
            }
            if coverage {
                return crate::elab::coverage::covers(k, &name, &args).map_err(CheckError::from);
            }
            k.mode(&name, &args)?;
            return Ok(format!("%mode {}", name));
        }
        if self.eat("%query") {
            let all = self.eat("all");
            self.search = true;
            self.query = Some((self.at, Vec::new()));
            let t = self.source_expr(k, Comma::Free);
            let (_, marked) = self.query.take().unwrap();
            self.search = false;
            let t = t?;
            self.expect(".")?;
            let public = self.public_positions(k, t, marked)?;
            self.pending_search
                .push((line, t, Search::Query { all, public }));
            return Ok("query".to_string());
        }
        if self.eat("%rule") {
            let name = self.constant_name()?;
            if self.scope.contains_key(&name)
                || self.rules.contains(&name)
                || (!self.prelude && k.declared(&name))
            {
                return Err(CheckError::Source(format!("duplicate LF name {}", name)));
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
            let head_id = head;
            let head = k
                .spelling(head_id)
                .ok_or("expected a relation in a first-order rule")?;
            if k.declared(head) {
                if self.prelude {
                    return Ok(format!("%rule {}", name));
                }
                return Err(format!(
                    "%rule cannot conclude LF name {}. Use a typed constructor or a separate search predicate",
                    head
                ).into());
            }
            if self.search_heads.insert(head.to_owned()) {
                self.journal.heads.push(head.to_owned());
            }
            self.pending_search
                .push((line, t, Search::Rule(name.clone(), head_id)));
            self.journal.rules.push(name.clone());
            self.rules.insert(name.clone());
            return Ok(format!("%rule {}", name));
        }
        let normalize = self.eat("%norm");
        if normalize || self.eat("%check") {
            let v = self.source_expr(k, Comma::Free)?;
            self.expect(":")?;
            self.require_expression()?;
            let a = self.expr(k)?;
            self.expect(".")?;
            let a = self.elaborate(k, a, None)?;
            let sort = if normalize {
                k.classify(a)?
            } else {
                k.classify_written(a)?
            };
            let v = self.elaborate(k, v, Some(a))?;
            if normalize {
                let nf = k.normal(v, a, sort != KIND)?;
                return Ok(format!("%norm = {}", k.render_normal(&nf, 128)));
            }
            if let Err(error) = k.check_written(v, a, sort != KIND) {
                if let Some(failed) = failed {
                    *failed = Some((v, a));
                }
                return Err(error);
            }
            return Ok("%check".to_string());
        }
        let site = self.at;
        let name = self.constant_name()?;
        if self.scope.contains_key(&name) || self.rules.contains(&name) {
            return Err(CheckError::Source(format!("duplicate LF name {}", name)));
        }
        let (a, sort, value) = if self.eat(":") {
            let a = self.signature_site(k)?.0;
            let sort = k.classify_written(a)?;
            let value = if let Some(args) = self.equation(site)? {
                self.require_expression()?;
                let v = self.rhs(k, args, true)?;
                let v = self.elaborate(k, v, Some(a))?;
                k.check_written(v, a, sort != KIND)?;
                Some(v)
            } else {
                None
            };
            (a, sort, value)
        } else {
            self.expect("=")?;
            self.require_expression()?;
            let v = self.equation_body(k, true)?;
            let (v, family) = self.elaborate_with_kind(k, v, None)?;
            let (a, sort) = if let Some(kind) = family {
                if !k.fixed_under(kind, 0) || k.classify(kind)? != KIND {
                    return Err("expected a local type family".into());
                }
                k.check_closed(v, kind, false)?;
                (kind, KIND)
            } else {
                k.infer_written(v)?
            };
            (a, sort, Some(v))
        };
        self.expect(".")?;
        let name = if self.prefix.is_empty() {
            name
        } else {
            if k.lookup(&name).is_ok() {
                return Err(CheckError::Source(format!("duplicate LF name {}", name)));
            }
            let full = format!("{}{}", self.prefix, name);
            Arc::make_mut(&mut self.scope).insert(name, full.clone());
            full
        };
        if self.publishes(first) && (value.is_none() || sort != TYPE) {
            return Err("public requires an LF object implementation".into());
        }
        if !self.bindings.public.is_empty() && sort != KIND {
            return Err("public local requires a type family".into());
        }
        let id = k.declare_source(&name, a, value)?;
        if !self.bindings.public.is_empty() {
            let mut locals: Vec<_> = self
                .bindings
                .public
                .values()
                .map(|&site| {
                    let t = &self.tokens[site];
                    crate::frontend::PublicLocal {
                        name: t.text.clone(),
                        span: t.start..t.end,
                    }
                })
                .collect();
            locals.sort_unstable_by_key(|local| local.span.start);
            self.program.public_locals.insert(name.clone(), locals);
        }
        if sort == TYPE {
            self.register(k, &name, a, id, line)?;
        } else if let (Some(driver), Some(rhs)) = (self.discovery, value) {
            self.program.register_alias(k, id, rhs);
            k.project(&mut self.projection, |k| {
                self.program.project_decision(k, id, rhs, line, driver)
            })?;
        }
        Ok(name)
    }
    pub fn run(&mut self, k: &mut Kernel, verbose: bool) -> Result<(), String> {
        self.run_with(k, verbose, None)
    }

    // An entry can supply a run-local producer only when discovery is
    // enabled. Its proposal follows the ordinary checked binding path.
    pub fn run_with(
        &mut self,
        k: &mut Kernel,
        verbose: bool,
        mut producer: Option<&mut Propose<'_>>,
    ) -> Result<(), String> {
        if self.peek().is_empty() && self.at == 0 {
            return Err("empty LF source".to_string());
        }
        let verbose = verbose && !self.has_queries();
        while !self.peek().is_empty() {
            let start = self.tokens[self.at].line;
            match self.declaration(k, producer.as_deref_mut()) {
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
        self.finish_program(k)
    }

    fn finish_program(&mut self, k: &mut Kernel) -> Result<(), String> {
        self.lower_search(k)?;
        if let Some(discovery) = self.discovery {
            self.program.scope = self.scope.clone();
            self.program.project_sources(k)?;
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

#[derive(Clone, Copy, PartialEq)]
enum ClaimMode {
    Text,
    Shared,
    Numeric,
}

fn query_evidence(
    proof: &mut Parser,
    mode: ClaimMode,
    k: &mut Kernel,
    q: &crate::frontend::Query,
) -> Result<(Id, Id, Vec<Word>), String> {
    proof.expect("%check")?;
    let v = proof.expr(k)?;
    proof.expect(":")?;
    let claim = proof.expr(k)?;
    proof.expect(".")?;
    #[cfg(all(test, feature = "bench"))]
    k.answer_phase(Phase::ClaimElab);
    let goal = proof.elaborate(k, claim, None)?;
    verify_query(
        k,
        q,
        goal,
        mode,
        proof,
        |proof, k| {
            let mut inputs = Vec::new();
            if !q.inputs().is_empty() {
                proof.expect("%inputs")?;
                for _ in q.inputs() {
                    let minus = proof.eat("-");
                    let digits = proof.peek();
                    if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
                        return Err("expected integer query input".into());
                    }
                    #[cfg(all(test, feature = "bench"))]
                    k.answer_input(inputs.len());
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
            Ok(inputs)
        },
        |proof, k| proof.elaborate(k, v, Some(goal)),
    )
}

// A proposed graph and the text reader have exactly the same obligations.
// Only an already checked goal can guide elaboration of a textual proof.
fn verify_query<S>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    goal: Id,
    mode: ClaimMode,
    source: &mut S,
    read_inputs: impl FnOnce(&mut S, &mut Kernel) -> Result<Vec<Word>, String>,
    read_term: impl FnOnce(&mut S, &mut Kernel) -> Result<Id, String>,
) -> Result<(Id, Id, Vec<Word>), String> {
    #[cfg(all(test, feature = "bench"))]
    k.answer_phase(Phase::ClaimCheck);
    k.check_closed(goal, TYPE, false)?;
    #[cfg(all(test, feature = "bench"))]
    k.answer_phase(Phase::Inputs);
    let inputs = read_inputs(source, k)?;
    #[cfg(all(test, feature = "bench"))]
    k.answer_phase(Phase::Match);
    q.match_source(k, goal, &inputs, mode == ClaimMode::Numeric)?;
    #[cfg(all(test, feature = "bench"))]
    k.answer_phase(Phase::ProofElab);
    let term = read_term(source, k)?;
    #[cfg(all(test, feature = "bench"))]
    k.answer_phase(Phase::ProofCheck);
    if mode == ClaimMode::Shared {
        k.check_graph_proof(term, goal)?;
    } else {
        k.check_derivation(term, goal)?;
    }
    Ok((goal, term, inputs))
}

/// Closed first-order syntax. References are local to a single proposal.
/// The producer has no access to kernel addresses or signature mutation.
pub enum Part<'a> {
    Constant(&'a str),
    Number(i128),
    App(usize, usize),
    Decide,
}

pub struct Proposal<'a> {
    kernel: &'a mut Kernel,
    query: &'a crate::frontend::Query,
    nodes: Vec<(Id, usize)>,
    // Share only exact syntax inside one answer. Each proposed edge
    // still pays its own tick and checks its own depth.
    direct: Vec<Id>,
    collisions: HashMap<(Id, Id), Id>,
    decide: Option<Id>,
}

impl<'a> Proposal<'a> {
    fn new(kernel: &'a mut Kernel, query: &'a crate::frontend::Query) -> Self {
        Self {
            kernel,
            query,
            nodes: Vec::new(),
            direct: Vec::new(),
            collisions: HashMap::new(),
            decide: None,
        }
    }

    // A fixed direct table stores a single arena ID per slot. Resolve
    // collisions in a separate map, even if no table was reserved.
    pub fn reserve_applications(&mut self, count: usize) {
        if !self.nodes.is_empty() || count == 0 {
            return;
        }
        if let Some(size) = count.checked_next_power_of_two() {
            if self.direct.try_reserve_exact(size).is_ok() {
                self.direct.resize(size, KIND);
            }
        }
    }

    /// Every descent through a value crosses at least one application
    /// edge. Use the stored height as a conservative bound on those steps.
    pub fn fits(&self, value: usize, edges: usize) -> bool {
        self.nodes
            .get(value)
            .is_some_and(|&(_, height)| height - 1 <= edges)
    }

    pub fn signed(&self) -> bool {
        self.kernel.signed
    }

    pub fn push(&mut self, part: Part<'_>) -> Option<usize> {
        let k = &mut self.kernel;
        k.tick().ok()?;
        let (node, depth) = match part {
            Part::Constant(name) if self.query.in_scope(name) => (k.lookup(name).ok()?, 1),
            Part::Constant(_) => return None,
            Part::Number(n) => {
                // A signed literal arrives by value. Rebuild a negative
                // in this kernel's pool, exactly as the text reader does.
                let magnitude = Word::small(n.unsigned_abs().try_into().ok()?);
                let literal = if n < 0 {
                    let mut value = zero();
                    k.pool.sub(&mut value, magnitude);
                    Node::Integer(value)
                } else {
                    Node::Num(magnitude)
                };
                (k.push(literal), 1)
            }
            Part::Decide => (*self.decide.get_or_insert_with(|| k.push(Node::Decide)), 1),
            Part::App(f, x) => {
                let &(f, a) = self.nodes.get(f)?;
                let &(x, b) = self.nodes.get(x)?;
                let depth = a.max(b) + 1;
                if depth > crate::lf::MAX_CHECK_DEPTH {
                    return None;
                }
                // Mix consecutive addresses. A slot only identifies a
                // candidate. Never evict it: two identical keys must
                // always return the same node, even after collisions.
                let hash = f.wrapping_mul(0x9e37_79b1) ^ x;
                let slot = hash & self.direct.len().saturating_sub(1);
                let node = match self.direct.get_mut(slot) {
                    Some(id) if *id == KIND => {
                        *id = k.push(Node::App(f, x));
                        *id
                    }
                    Some(id) if k.node(*id) == Node::App(f, x) => *id,
                    _ => *self
                        .collisions
                        .entry((f, x))
                        .or_insert_with(|| k.push(Node::App(f, x))),
                };
                (node, depth)
            }
        };
        self.nodes.push((node, depth));
        Some(self.nodes.len() - 1)
    }
}

/// A representation limit can reject a candidate for this output.
/// Missing evidence and a failed kernel check remain distinct.
pub enum QueryCheck {
    Accepted,
    Missing,
    Rejected { reason: String, cost: usize },
}

pub enum QueryReadError {
    Rejected { reason: String, cost: usize },
    Fatal(String),
}

impl From<GraphError> for QueryReadError {
    fn from(error: GraphError) -> Self {
        match error {
            GraphError::Limit(reason) => Self::Rejected { reason, cost: 0 },
            GraphError::Other(reason) => Self::Fatal(reason),
        }
    }
}

impl QueryCheck {
    fn checked(
        limit: usize,
        attempt: impl FnOnce(&mut usize) -> Result<bool, QueryReadError>,
    ) -> Result<Self, String> {
        let mut left = limit;
        match attempt(&mut left) {
            Ok(true) => Ok(Self::Accepted),
            Ok(false) => Ok(Self::Missing),
            Err(QueryReadError::Rejected { reason, cost }) => Ok(Self::Rejected {
                reason,
                cost: cost.saturating_add(limit - left),
            }),
            Err(QueryReadError::Fatal(reason)) => Err(reason),
        }
    }
}

/// An unsupported spine can use the ordinary reader with the remaining
/// allowance. A rejected proof is a hard error.
pub fn check_proposal<S>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    mut graph: Option<&mut QueryGraph>,
    source: &mut S,
    build: impl FnOnce(&S, &mut Proposal<'_>) -> Option<(usize, usize)>,
    text: impl FnOnce(&mut S) -> Result<Option<String>, QueryReadError>,
) -> Result<QueryCheck, String> {
    QueryCheck::checked(1_000_000, |left| {
        if q.inputs().is_empty()
            && try_proposal(k, q, left, graph.as_deref_mut(), |parts| {
                build(source, parts)
            })?
        {
            return Ok(true);
        }
        let Some(cert) = text(source)? else {
            return Ok(false);
        };
        if let Some(g) = graph {
            return g
                .propose(k, q, &cert, None, left, &mut 0)
                .map_err(Into::into);
        }
        read_checked(k, q, &cert, *left, None, ClaimMode::Text, |_, _| Ok(()))
            .map_err(QueryReadError::Fatal)?;
        Ok(true)
    })
}

fn try_proposal(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    left: &mut usize,
    graph: Option<&mut QueryGraph>,
    build: impl FnOnce(&mut Proposal<'_>) -> Option<(usize, usize)>,
) -> Result<bool, GraphError> {
    let result = k.isolated(left, |k| {
        let mut proposal = Proposal::new(k, q);
        let Some((goal, term)) = build(&mut proposal) else {
            k.check_budget()?;
            return Ok(false);
        };
        let root = |i: usize| {
            proposal
                .nodes
                .get(i)
                .map(|p| p.0)
                .ok_or("invalid proposal root")
        };
        let (goal, term) = (root(goal)?, root(term)?);
        drop(proposal);
        let (goal, term, inputs) = verify_query(
            k,
            q,
            goal,
            ClaimMode::Shared,
            &mut (),
            |_, _| Ok(Vec::new()),
            |_, _| Ok(term),
        )?;
        if let Some(g) = graph {
            g.record(k, q, goal, term, inputs)?;
        }
        Ok(true)
    });
    if *left == 0 {
        return Err("LF answer budget exhausted".into());
    }
    result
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

/// Validate a resolution witness against the printed claim while its
/// term IDs still belong to the matching trial. No checked state escapes.
pub fn check_resolved(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    claim: &str,
    original: Id,
    term: Id,
    proof: &str,
) -> Result<bool, String> {
    let mut left = 1_000_000;
    if q.inputs().is_empty() {
        if let Some(same) = try_resolved(k, q, claim, original, term, &mut left)? {
            return Ok(same);
        }
    }
    let text = format!("%check {proof} : {claim}\n");
    read_answer_with_budget(k, q, &text, left, |k, goal| k.equal(original, goal))
        .map(|(same, _)| same)
}

fn try_resolved(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    claim: &str,
    original: Id,
    term: Id,
    left: &mut usize,
) -> Result<Option<bool>, String> {
    let result = k.isolated(left, |k| -> Result<Option<bool>, String> {
        let mut source = Parser::new(claim)?;
        source.scope = q.scope.clone();
        let syntax = source.expr(k)?;
        source.expect(".")?;
        if !source.peek().is_empty() {
            return Err("extra answer material".into());
        }
        let goal = source.elaborate(k, syntax, None)?;
        k.check_closed(original, TYPE, false)?;
        // Require the same declaration closure and visibility as exported
        // evidence. If the graph cannot represent it, use the text reader.
        let mut graph = evidence::Graph::new(&q.scope);
        if graph.root(k, original).is_err()
            || graph.root(k, goal).is_err()
            || graph.proof(k, term).is_err()
        {
            k.check_budget()?;
            return Ok(None);
        }
        verify_query(
            k,
            q,
            goal,
            ClaimMode::Shared,
            &mut (),
            |_, _| Ok(Vec::new()),
            |_, _| Ok(term),
        )?;
        Ok(Some(k.equal(original, goal)?))
    });
    if *left == 0 {
        return Err("LF answer budget exhausted".into());
    }
    result
}

// Normal typed answers discharge the same source obligations as certificates.
pub fn check_answer(k: &mut Kernel, q: &crate::frontend::Query, text: &str) -> Result<(), String> {
    read_answer(k, q, text, |_, _| Ok(()))
}

/// Reconstruct one earlier operand of a projected proof inside the
/// caller's LF trial. Its checked term can instantiate later domains.
pub fn read_argument(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    ty: Id,
    live: bool,
) -> Result<Id, String> {
    k.charge(text.len());
    k.check_budget()?;
    let mut p = Parser::new(text)?;
    p.scope = q.scope.clone();
    let raw = p.expr(k)?;
    p.expect(".")?;
    if !p.peek().is_empty() {
        return Err("extra syntax in proof operand".into());
    }
    let x = p.elaborate(k, raw, Some(ty))?;
    k.check_closed(x, ty, live)?;
    Ok(x)
}

/// Read a checked ground claim before trial allocations are reclaimed.
/// Only owned values may escape, never kernel IDs or pooled words.
pub fn read_answer<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    read: impl FnOnce(&mut Kernel, Id) -> Result<T, String>,
) -> Result<T, String> {
    measured_answer(k, q, text, read).map(|(value, _)| value)
}

/// Isolated cost through the caller's read, including any typed key
/// conversion. No trial allocations or unused fuel are carried over.
pub fn measured_answer<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    read: impl FnOnce(&mut Kernel, Id) -> Result<T, String>,
) -> Result<(T, usize), String> {
    read_answer_with_budget(k, q, text, 1_000_000, read)
}

// A census must value every calculation, including ones inside an
// erased field. An explicit LF application alone cannot give it a key.
pub fn measured_numeric<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    read: impl FnOnce(&mut Kernel, Id) -> Result<T, String>,
) -> Result<(T, usize), String> {
    read_checked(k, q, text, 1_000_000, None, ClaimMode::Numeric, read)
}

pub(crate) fn read_answer_with_budget<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    limit: usize,
    read: impl FnOnce(&mut Kernel, Id) -> Result<T, String>,
) -> Result<(T, usize), String> {
    read_checked(k, q, text, limit, None, ClaimMode::Text, read)
}

fn read_checked<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    limit: usize,
    graph: Option<&mut QueryGraph>,
    mode: ClaimMode,
    read: impl FnOnce(&mut Kernel, Id) -> Result<T, String>,
) -> Result<(T, usize), String> {
    with_answer(k, q, text, limit, mode, |k, goal, term, inputs| {
        #[cfg(all(test, feature = "bench"))]
        k.answer_phase(Phase::Key);
        let value = read(k, goal)?;
        if let Some(g) = graph {
            g.record(k, q, goal, term, inputs)?;
        }
        Ok(value)
    })
}

// The continuation sees the checked terms only while their arena is live.
fn with_answer<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    limit: usize,
    mode: ClaimMode,
    read: impl FnOnce(&mut Kernel, Id, Id, Vec<Word>) -> Result<T, String>,
) -> Result<(T, usize), String> {
    let mut left = limit;
    let result = isolated_answer(k, q, text, &mut left, mode, read);
    result.map(|value| (value, limit - left))
}

/// Compare a checked answer to a separately reconstructed spelling in
/// the same signature. Only identical goal and proof graphs overlap.
/// Failure to reconstruct the second spelling preserves the first.
pub fn distinct_answer<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    read: impl FnOnce(&mut Kernel, Id, Id) -> Result<(T, Option<String>), String>,
) -> Result<Option<T>, String> {
    let start = k.available_steps();
    let mut left = start;
    let result = isolated_answer(
        k,
        q,
        text,
        &mut left,
        ClaimMode::Text,
        |k, goal, term, inputs| {
            let (value, other) = read(k, goal, term)?;
            let Some(other) = other else {
                return Ok(Some(value));
            };
            let same = (|| -> Result<bool, String> {
                let mut source = Parser::new(&other)?;
                source.scope = q.scope.clone();
                let (ty, proof, values) = query_evidence(&mut source, ClaimMode::Text, k, q)?;
                let mut graph = evidence::Graph::new(&q.scope);
                Ok(source.peek().is_empty()
                    && inputs.is_empty()
                    && values.is_empty()
                    && graph.root(k, goal)? == graph.root(k, ty)?
                    && graph.proof(k, term)? == graph.proof(k, proof)?)
            })();
            k.check_budget()?;
            Ok((same != Ok(true)).then_some(value))
        },
    );
    k.charge(start - left);
    result
}

/// A mixed census owns a single walk budget. Charge the current slice
/// for numeric replay and readback even when the proposed claim fails.
pub fn read_numeric<T>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    read: impl FnOnce(&mut Kernel, Id) -> Result<T, String>,
) -> Result<T, String> {
    let start = k.remaining_steps();
    let mut left = start;
    let result = isolated_answer(
        k,
        q,
        text,
        &mut left,
        ClaimMode::Numeric,
        |k, goal, _, _| {
            #[cfg(all(test, feature = "bench"))]
            k.answer_phase(Phase::Key);
            read(k, goal)
        },
    );
    k.charge(start - left);
    result
}

fn isolated_answer<T, E: From<String>>(
    k: &mut Kernel,
    q: &crate::frontend::Query,
    text: &str,
    left: &mut usize,
    mode: ClaimMode,
    read: impl FnOnce(&mut Kernel, Id, Id, Vec<Word>) -> Result<T, E>,
) -> Result<T, E> {
    let result = k.isolated(left, |k| {
        #[cfg(all(test, feature = "bench"))]
        k.answer_phase(Phase::Parse);
        let mut proof = Parser::new(text)?;
        proof.scope = q.scope.clone();
        let (goal, term, inputs) = query_evidence(&mut proof, mode, k, q)?;
        #[cfg(all(test, feature = "bench"))]
        k.answer_phase(Phase::Trailing);
        if !proof.peek().is_empty() {
            return Err("extra answer material".to_string().into());
        }
        read(k, goal, term, inputs)
    });
    if *left == 0 {
        return Err("LF answer budget exhausted".to_string().into());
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
    ) -> Result<Id, GraphError> {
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
                Request::Synthesize { .. } => format!("bind {name}"),
                Request::Find { bound, .. } => format!("find {name} {bound}"),
                Request::Contrapose(c) => format!("contra {name} {}", g.root(k, c.forward)?),
            };
            g.binding(k, &kind, ty, term)?;
        }
        self.total += 1;
        Ok(term)
    }

    fn query(
        &mut self,
        k: &mut Kernel,
        q: &crate::frontend::Query,
    ) -> Result<(Id, Id), GraphError> {
        let (goal, term, inputs) = match &mut self.input {
            Input::Text(proof) => query_evidence(proof, ClaimMode::Text, k, q)?,
            Input::Explicit(reader) => {
                let (goal, term) = reader.query(k)?;
                k.check_closed(goal, TYPE, false)?;
                let inputs = reader.inputs(k, q.inputs().len())?;
                q.matches_claim(k, goal, &inputs)?;
                k.check_graph_proof(term, goal)?;
                (goal, term, inputs)
            }
        };
        if let Some(g) = &mut self.graph {
            write_query(g, k, q, goal, term, inputs)?;
        }
        self.total += 1;
        Ok((goal, term))
    }
}

/// A query-only file has one structural numbering across all answer trials.
/// The resulting bytes still require whole-source replay before publication.
pub struct QueryGraph(evidence::Graph);

impl QueryGraph {
    pub fn new(scope: &Scope) -> Self {
        Self(evidence::Graph::new(scope))
    }

    fn record(
        &mut self,
        k: &mut Kernel,
        q: &crate::frontend::Query,
        goal: Id,
        term: Id,
        inputs: Vec<Word>,
    ) -> Result<(), GraphError> {
        self.0.append_query(|g| {
            write_query(g, k, q, goal, term, inputs)?;
            // An isolated read rejects even a successful final tick
            // when no allowance remains. Commit only after that check.
            k.check_budget().map_err(GraphError::from)
        })
    }

    /// Check a textual answer while its original terms are still
    /// live. A mismatch or a graph limit leaves the graph unchanged.
    pub fn offer(
        &mut self,
        k: &mut Kernel,
        q: &crate::frontend::Query,
        text: &str,
        original: Option<Id>,
    ) -> Result<QueryCheck, String> {
        let mut compared = 0;
        let mut result = QueryCheck::checked(1_000_000, |left| {
            self.propose(k, q, text, original, left, &mut compared)
                .map_err(Into::into)
        })?;
        if let QueryCheck::Rejected { cost, .. } = &mut result {
            *cost += compared;
        }
        Ok(result)
    }

    fn propose(
        &mut self,
        k: &mut Kernel,
        q: &crate::frontend::Query,
        text: &str,
        original: Option<Id>,
        left: &mut usize,
        compared: &mut usize,
    ) -> Result<bool, GraphError> {
        isolated_answer(
            k,
            q,
            text,
            left,
            ClaimMode::Text,
            |k, goal, term, inputs| {
                if let Some(original) = original {
                    // Comparison and recording share the text prefix but
                    // each gets its own remaining verifier allowance.
                    let mark = k.mark();
                    let before = k.remaining_steps();
                    if !k.equal(original, goal)? {
                        return Ok(false);
                    }
                    k.check_budget()?;
                    *compared = before - k.remaining_steps();
                    k.rewind(mark);
                } else {
                    #[cfg(all(test, feature = "bench"))]
                    k.answer_phase(Phase::Key);
                }
                self.record(k, q, goal, term, inputs)?;
                Ok(true)
            },
        )
    }

    /// Record a fixed answer without retrying a representation limit.
    pub fn record_resolved(
        &mut self,
        k: &mut Kernel,
        q: &crate::frontend::Query,
        text: &str,
        original: Id,
    ) -> Result<bool, String> {
        self.record_resolved_at(k, q, text, original, 1_000_000)
    }

    fn record_resolved_at(
        &mut self,
        k: &mut Kernel,
        q: &crate::frontend::Query,
        text: &str,
        original: Id,
        mut limit: usize,
    ) -> Result<bool, String> {
        self.propose(k, q, text, Some(original), &mut limit, &mut 0)
            .map_err(String::from)
    }

    pub fn record_text(
        &mut self,
        k: &mut Kernel,
        q: &crate::frontend::Query,
        text: &str,
    ) -> Result<(), String> {
        read_checked(
            k,
            q,
            text,
            1_000_000,
            Some(self),
            ClaimMode::Text,
            |_, _| Ok(()),
        )?;
        Ok(())
    }

    pub fn finish(self) -> String {
        self.0.text
    }
}

fn write_query(
    g: &mut evidence::Graph,
    k: &mut Kernel,
    q: &crate::frontend::Query,
    goal: Id,
    term: Id,
    inputs: Vec<Word>,
) -> Result<(), GraphError> {
    let goal = g.root(k, goal)?;
    let evidence = g.proof(k, term)?;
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
    Ok(())
}

#[path = "statement.rs"]
mod statement;
pub use statement::{Attempt, CheckedStatement, Obligation, Pending, ScalarTest, Synthesis};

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

    #[test]
    fn local_keywords_are_reserved_in_terms_and_binders_only() -> Result<(), String> {
        assert!(ident("of"));
        for word in ["let", "in", "where"] {
            assert!(!ident(word));
            let src = format!(
                "r : nat -> nat -> type\n%mode r +{word} -out\n%terminates {word} (r {word} _)\n\
                 same : r X X\ncolor : type\nred : color\nof : color -> type\n%mode of +{word}\n\
                 %worlds () (of _)\nproof : of red\n%freeze of color\n%covers of +{word}"
            );
            Parser::new(&src)?.run(&mut Kernel::new(100_000), false)?;
            for bad in [
                format!("{word} = 0"),
                format!("f : nat -> nat\nf {word} = 1"),
                format!("f : nat -> nat = {word} => 1"),
                format!("p : ({word} : nat) -> type"),
                format!("%query {word} 0"),
            ] {
                assert!(
                    Parser::new(&bad)
                        .and_then(|mut p| p.run(&mut Kernel::new(10_000), false))
                        .is_err(),
                    "{bad}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn named_domains_require_a_colon_and_arrow() -> Result<(), String> {
        let source = "pi : nat = 2\n\
            a : type\nf : a -> type\nx : a\n\
            both : (f x : a) -> a = f x => f\n\
            plain : f x -> a = h => x\n\
            single : (f x) -> a = h => x\n\
            dependent : (x : a) -> (1 y : f x) -> f x = x y => y\n\
            %check both : a -> a -> a\n\
            %check pi : nat\n\
            %check plain : (f x) -> a\n\
            p : nat -> nat -> type\nr : {Y X} -> p X Y\n\
            %check r {2} {1} : p 1 2";
        let mut k = Kernel::new(100_000);
        Parser::new(source)?.run(&mut k, false)?;
        for text in [
            "old : pi (0 y : nat). nat",
            "old : pi {Y X}. p X Y",
            "bad : (f, x : a) -> a",
            "bad : (x : a) -o a",
            "bad : (x : a) (y : a) -> a",
        ] {
            assert!(Parser::new(text)?.run(&mut k, false).is_err(), "{text}");
        }
        Ok(())
    }

    #[test]
    fn binder_probe_commits_only_at_a_written_dot() -> Result<(), String> {
        let mut k = Kernel::new(200_000);
        let source = "%use foundation\n\
            choose : 0 a : type, x y : a, p : eq a x y. a = a x y p => x\n\
            %check choose : (0 a : type, x y : a, p : eq a x y) -> a\n\
            %check choose nat 1 1 (refl nat 1) : nat\n\
            dup : x : nat. nat = x => add x x\n\
            %check dup : n : nat. nat\n\
            %check n => n : n : nat. nat\n\
            %check 0 n : nat. lt n 8 : type\n\
            %check (0 n : nat. lt n 8) : type\n\
            apply : 0 a : type, f : x : a. a, y : a. a = a f y => f y\n\
            %check apply : (0 a : type, f : (x : a. a), y : a) -> a\n\
            %check apply nat dup : y : nat. nat\n\
            %check let f : x : nat. nat = x => x in f : n : nat. nat\n\
            %check <dup, dup> : (n : nat. nat) & ((n : nat) -> nat)";
        Parser::new(source)?.run(&mut k, false)?;
        for bad in [
            "a : x : nat\nb : nat",
            "a : x : nat. nat. b : nat",
            "a : x : nat, . nat",
            "a : x : nat.",
            "a : (x : nat). nat",
        ] {
            assert!(Parser::new(bad)?.run(&mut k, false).is_err(), "{bad}");
        }
        let graph = |ty: &str| -> Result<String, String> {
            let mut k = Kernel::new(10_000);
            Parser::new(&format!("proj : {ty} = x y => x"))?.run(&mut k, false)?;
            k.core_text("proj")
        };
        assert_eq!(
            graph("1 x : nat, y : nat. nat")?,
            graph("(1 x : nat, y : nat) -> nat")?
        );
        Ok(())
    }

    #[test]
    fn linear_arrow_alias_retains_source_spans() -> Result<(), String> {
        let text = "use : nat⊸nat = x => x # ⊸\n%query p \"⊸\"";
        let parsed = Parser::new(text)?;
        let arrows: Vec<_> = parsed.tokens.iter().filter(|t| t.text == "-o").collect();
        assert_eq!(arrows.len(), 1);
        assert_eq!(&text[arrows[0].start..arrows[0].end], "⊸");
        assert!(parsed.tokens.iter().any(|t| t.text == "\"⊸\""));
        let graph = |src: &str| -> Result<String, String> {
            let mut k = Kernel::new(10_000);
            Parser::new(src)?.run(&mut k, false)?;
            k.core_text("use")
        };
        assert_eq!(
            graph("use : nat⊸nat = x => x")?,
            graph("use : nat-o nat = x => x")?
        );
        Ok(())
    }

    #[test]
    fn constraints_are_anonymous_telescope_members() -> Result<(), String> {
        let classes = "%class action a where\n  step : a ⊸ a\n\
                       %class show a where\n  display : a ⊸ nat\n";
        let source = format!(
            "{classes}use : {{0 a : type}}, [action a, show a]. a ⊸ nat\n\
            use a x = display (step x)\n\
            %check use : Π{{0 a : type}}, [action a], [show a]. a ⊸ nat\n\
            %check use : {{0 a : type}}. [action a]. [show a]. a ⊸ nat\n\
            twice : [action A]. A ⊸ A\ntwice x = step (step x)\n\
            higher : 0 a : type, f g : ([action a]. a ⊸ a). a ⊸ a\n\
            nested : 0 a : type. (f : [action a]. a ⊸ a) -> a ⊸ a\n\
            %use lists\nfamily : list nat -> type\n\
            same : x : family [1]. family [1] = x => x"
        );
        let mut k = Kernel::new(100_000);
        Parser::new(&source)?.run(&mut k, false)?;
        for ty in [
            "[]. nat",
            "[action nat,]. nat",
            "[nat]. nat",
            "{d : action nat}. nat",
            "[action nat]. nat = d => 0",
        ] {
            assert!(
                Parser::new(&format!("bad : {ty}"))?
                    .run(&mut k, false)
                    .is_err(),
                "{ty}"
            );
        }
        Ok(())
    }

    #[test]
    fn binder_prefixes_preserve_the_same_core() -> Result<(), String> {
        let graph = |src: &str| -> Result<String, String> {
            let mut k = Kernel::new(10_000);
            Parser::new(src)?.run(&mut k, false)?;
            k.core_text("use")
        };
        let ty = "1 f : nat ⊸ nat, 1 x : nat. nat";
        assert_eq!(
            graph(&format!("use : Π{ty} = λf x => f x"))?,
            graph(&format!("use : {ty} = f x => f x"))?
        );
        assert_eq!(
            graph("use : Π{0 a : type}. a ⊸ a = λ a => λx => x")?,
            graph("use : {0 a : type}. a ⊸ a = a x => x")?
        );
        assert_eq!(
            graph("use : Πx : nat. nat = λx => x")?,
            graph("use : x : nat. nat = x => x")?
        );
        for bad in [
            "use : Πx : nat -> nat",
            "use : Π{0 a : type} -> a",
            "use : Π. nat",
            "use : nat = λ => 0",
            "use : nat -> nat = λx. x",
        ] {
            assert!(Parser::new(bad)?
                .run(&mut Kernel::new(1000), false)
                .is_err());
        }
        Ok(())
    }

    #[test]
    fn nested_probe_remembers_both_outcomes() -> Result<(), String> {
        // Stress just the token probe, independently of the LF depth limit.
        let n = 1024;
        for text in [
            format!("%check f x : {}nat{}", "u : ".repeat(n), ". nat".repeat(n)),
            format!("%check f x : {}z : nat. nat", "u : nat, ".repeat(n)),
            format!("%check f x : {}nat", "u : ".repeat(n)),
        ] {
            let mut p = Parser::new(&text)?;
            let colons: Vec<_> = p
                .tokens
                .iter()
                .enumerate()
                .filter(|(_, t)| t.text == ":")
                .map(|(i, _)| i)
                .collect();
            assert!(!p.closes(colons[0]));
            let scanned = p.scanned;
            let paired = text.contains('.');
            for &i in colons[1..].iter().rev() {
                assert_eq!(p.closes(i), paired);
            }
            assert!(scanned <= p.tokens.len());
            assert_eq!(p.scanned, scanned);
            assert_eq!(p.at, 0);
            assert!(p.tokens.iter().all(|t| t.local.is_none()));
        }
        Ok(())
    }

    #[test]
    fn inferred_prefix_uses_the_same_telescope_scope() -> Result<(), String> {
        for (source, name, expected, body) in [
            (
                "p : nat -> nat -> type\nordered : {Y X} -> p X Y",
                "ordered",
                "{0 Y X : nat}. ",
                "p X Y",
            ),
            (
                "vec : nat -> type\np : 0 n : nat. vec n -> vec n -> type\nboth : p N V W",
                "both",
                "{0 N : nat, 0 V W : (vec N)}. ",
                "p N V W",
            ),
        ] {
            let mut k = Kernel::new(100_000);
            let mut parser = Parser::new(source)?;
            parser.run(&mut k, false)?;
            let (prefix, domains) = k.inferred_prefix(
                parser
                    .inferred
                    .iter()
                    .map(|&(site, ty)| (parser.tokens[site].text.as_str(), ty)),
                64,
            );
            assert_eq!(prefix, expected);
            assert_eq!(domains.len(), parser.inferred.len());
            Parser::new(&format!("%check {name} : {prefix}{body}"))?.run(&mut k, false)?;
        }
        Ok(())
    }

    #[test]
    fn mixed_telescopes_preserve_visibility_and_application_braces() -> Result<(), String> {
        let mut k = Kernel::new(200_000);
        let source = "%use foundation\n\
            id : {0 a : type}, x : a. a = a x => x\n\
            %check id : {0 a : type}. a -> a\n\
            %check id : {0 a : type} -> a -> a\n\
            pick : {0 a : type}, x y : a, p : eq a x y. a = a x y p => x\n\
            %check pick : {0 a : type} -> (x y : a, p : eq a x y) -> a\n\
            %check pick 1 1 (refl nat 1) : nat\n\
            use : {0 a : type}, f : ({0 b : type}, x : b. b), v : a. a = a f v => f {a} v\n\
            %check use {nat} id 3 : nat\n\
            family : {0 i : nat}. type\n\
            same : h : family {2}. family {2} = h => h\n\
            mix : x : nat, {0 i : nat}, h : lt x i. nat = x i h => x\n\
            %check mix 1 {2} decide : nat\n\
            alt : {0 a : type}, {x y : a}. a = a x y => x\n\
            %check alt {nat} {3} {4} : nat";
        Parser::new(source)?.run(&mut k, false)?;
        for (name, part) in [
            ("id", "{0 x0 : type}, x : x0. x0"),
            ("pick", "{0 x0 : type}, x y : x0, p :"),
            ("use", "f : ({0 x1 : type}, x : x1. x1)"),
            ("same", "family {2}"),
            ("mix", "x : nat, {0 x1 : nat}, h :"),
            ("alt", "{0 x0 : type, x1 x2 : x0}. x0"),
        ] {
            let ty = k.constant_type(k.lookup(name)?);
            let text = k.pretty(ty, &mut Vec::new(), 64);
            assert!(
                !text.starts_with('(') && text.contains(part),
                "{name}: {text}"
            );
            Parser::new(&format!("%check {name} : {text}"))?.run(&mut k, false)?;
        }
        for bad in [
            "bad : {0 a : type}, x : a -> a",
            "bad : x : nat, {0 y : nat} -> nat",
            "bad : {Y X}. family {Y}",
        ] {
            assert!(Parser::new(bad)?.run(&mut k, false).is_err(), "{bad}");
        }
        Ok(())
    }

    #[test]
    fn grouped_implicit_products_preserve_scope_and_quantity() -> Result<(), String> {
        let mut k = Kernel::new(200_000);
        let source = "action : type -> type
token : action nat
use : {0 a : type, d : action a} -> action a = a d => d
%check use {nat} {token} : action nat
link : {
  0 a : type, # earlier groups are in scope inside these braces
  0 p : (x : a. type),
  x : a,
  1 y : p x
}. p x = a p x y => y
%check link : {0 a : type} -> {0 p : a -> type} -> {x : a} -> {1 y : p x} -> p x
mixed : n : nat, {0 a : type, x : a}, 1 y : a, {0 p : a -> type, z : p x}. a =
  n a x y p z => y
later : {0 a : type, 0 b : type}. a -> {0 n : nat, x : b}. b
pair : {1 x : nat, y : nat}, z : nat. nat =
  x y z => add x (add y (add z z))
%check pair {1} {2} 3 : nat
named : {0 a : type, x : a}, w : a. a = a x w => w";
        Parser::new(source)?.run(&mut k, false)?;
        for (name, part) in [
            (
                "link",
                "{0 x0 : type, 0 x1 : (x : x0. type), x2 : x0, 1 x3 : (x1 x2)}.",
            ),
            (
                "mixed",
                "n : nat, {0 x1 : type, x2 : x1}, 1 y : x1, {0 x4 :",
            ),
            (
                "later",
                "{0 x0 x1 : type}. (x0 -> ({0 x3 : nat, x4 : x1}. x1))",
            ),
            ("named", "{0 x0 : type, x1 : x0}, w : x0. x0"),
        ] {
            let ty = k.constant_type(k.lookup(name)?);
            let text = k.pretty(ty, &mut Vec::new(), 64);
            assert!(text.contains(part), "{name}: {text}");
            Parser::new(&format!("%check {name} : {text}"))?.run(&mut k, false)?;
        }
        for bad in [
            "bad : {0 a : type, 0 x : a,}. a",
            "bad : {0 a : type, {1 x : a}}. a",
            "bad : {0 x : nat, 1 y : nat}. nat = x y => x",
            "bad : {x : nat, 1 y : nat}. nat = x y => x",
            "bad : {0 a : type, x : a}, y : a -> a",
        ] {
            assert!(Parser::new(bad)?.run(&mut k, false).is_err(), "{bad}");
        }
        Ok(())
    }

    #[test]
    fn grouped_push_preserves_graph() -> Result<(), String> {
        let source = |binder: &str| {
            format!(
                "vec : nat -> type -> type\n\
             cons : {binder} a -o vec n a -o vec (add n 1) a\n\
             %synth push : 0 n : nat, 0 a : type. a -o vec n a -o vec (add n 1) a"
            )
        };
        let modules = Modules::default();
        let compile = |s: &str| {
            compile_proof(
                &modules,
                &source(s),
                "push = n a x xs => cons x xs",
                100_000,
            )
        };
        let graph = compile("{0 n : nat} -> {0 a : type} ->")?;
        for binder in [
            "{0 n : nat}, {0 a : type}.",
            "{0 n : nat, 0 a : type}.",
            "{0 n : nat, 0 a : type} ->",
        ] {
            assert_eq!(compile(binder)?, graph);
            assert_eq!(replay(&modules, &source(binder), &graph, 100_000)?, 1);
        }
        Ok(())
    }

    #[test]
    fn telescope_domains_are_scoped_per_group() -> Result<(), String> {
        let mut k = Kernel::new(200_000);
        let source = "%use foundation\n\
            example : (0 P : {0 t : type} -> (0 x y : t, 0 p : eq t x y) -> type) ->\n  \
              (0 a : type, x y : a, p : eq a x y) -> P x y p\n\
            choose : (0 a : type, x y : a, p : eq a x y) -> a = a x y p => x\n\
            %check choose : (0 a : type) -> (x : a) -> (y : a) -> (p : eq a x y) -> a\n\
            %check choose nat 1 1 (refl nat 1) : nat\n\
            distinct : (0 a b : type, x : a, y : b) -> a\n\
            split : (0 a : type, 1 x : a, y : a) -> a = a x y => x\n\
            nested : (0 a : type, h : (u : a, v : a) -> a, t : a) -> a -o a\n\
            two : (0 n : nat) -> (x : lt 0 n) -> (y : lt 0 n) -> nat";
        Parser::new(source)?.run(&mut k, false)?;
        for (name, expected) in [
            ("example", "x y : a, p :"),
            ("choose", "0 a : type, x y : a, p :"),
            // Both domains use #1, which denotes a different variable
            // under the additional binder.
            ("distinct", "0 a b : type, x : a, y : b"),
            ("split", "0 a : type, 1 x : a, y : a"),
            ("nested", "h : (u v : a. a), t : a"),
            ("two", "0 n : nat, x y :"),
        ] {
            let ty = k.constant_type(k.lookup(name)?);
            let text = k.pretty(ty, &mut Vec::new(), 64);
            assert!(text.contains(expected), "{name}: {text}");
            Parser::new(&format!("%check {name} : {text}"))?
                .run(&mut k, false)
                .map_err(|error| format!("{name}: {text}: {error}"))?;
        }
        for text in [
            "bad : (0 a : type, x : a,) -> a",
            "bad : (x y : a, 0 a : type) -> a",
            "bad : (0 a : type, 1 x : a, y : a) -> a = a x y => y",
            "bad : (x : nat, y : nat) -o nat",
            "bad : pi (0 a : type, x : a). a",
        ] {
            assert!(Parser::new(text)?.run(&mut k, false).is_err(), "{text}");
        }
        Ok(())
    }

    #[test]
    fn explicit_pi_binds_w_in_every_group() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let source = "both : (w rho : nat) -> nat = w rho => add w rho\n\
            %check both : nat -> nat -> nat\n\
            next : (x : nat) -> (w rho : nat) -> nat = x w rho => add x (add w rho)\n\
            %check next : nat -> nat -> nat -> nat\n\
            bounds : (0 w rho : nat) -> (1 x : nat) -> lt w rho\n\
            brace : {w x : nat} -> nat = w x => add w x\n\
            %check brace {2} {3} : nat\n\
            %block b : block {w : nat}";
        Parser::new(source)?.run(&mut k, false)?;
        assert!(Parser::new("%block bad : block {w x : nat}")?
            .run(&mut k, false)
            .is_err());
        for name in ["both", "next", "bounds", "brace"] {
            let ty = k.constant_type(k.lookup(name)?);
            let text = k.pretty(ty, &mut Vec::new(), 64);
            let printed = Parser::new(&text)?.expr(&mut k)?;
            assert!(k.equal(ty, printed)?, "{text}");
        }
        let ty = k.constant_type(k.lookup("both")?);
        assert_eq!(k.render(ty, 64), "_ _ : nat. nat");
        assert!(Parser::new("bad : (w rho : nat) -> nat = rho => rho")?
            .run(&mut k, false)
            .is_err());
        Ok(())
    }

    #[test]
    fn public_marks_preserve_query_slots_and_proofs() -> Result<(), String> {
        let head = "pair : nat -> nat -> type\nyes : pair 4 4\n";
        let source = format!(
            "{head}%query pair public (X*X) (X*X)\n\
            %query all pair Y public Y\n%query pair public 4 public 4\n%query pair 4 4"
        );
        let marked = read_public(&source)?;
        let plain = read_public(&source.replace("public ", ""))?;
        for (i, positions) in [&[0][..], &[1], &[0, 1], &[]].iter().enumerate() {
            let (q, p) = (&marked.queries[i], &plain.queries[i]);
            assert_eq!(q.public_positions(), *positions);
            assert!(p.public_positions().is_empty());
            assert!(q.root == p.root && q.nodes == p.nodes && q.setup == p.setup);
            assert!(q.pattern() == p.pattern() && q.all == p.all);
        }
        let modules = Modules::default();
        let marked = format!("{head}%query pair public X X");
        let plain = format!("{head}%query pair X X");
        let proof = "%check yes : pair 4 4";
        let graph = compile_proof(&modules, &plain, proof, 100_000)?;
        assert_eq!(compile_proof(&modules, &marked, proof, 100_000)?, graph);
        assert_eq!(replay(&modules, &marked, &graph, 100_000)?, 1);
        Ok(())
    }

    fn read_public(src: &str) -> Result<Program, String> {
        let mut parser = Parser::new(src)?;
        parser.run(&mut Kernel::new(100_000), false)?;
        Ok(parser.into_program().0)
    }

    #[test]
    fn public_is_contextual_and_requires_one_argument() -> Result<(), String> {
        let source = "public : nat -> type\nyes : public 4\n%query public public X";
        let mut parser = Parser::new(source)?;
        let roles = parser
            .tokens
            .iter()
            .filter(|t| t.text == "public")
            .map(Token::is_contextual_keyword)
            .collect::<Vec<_>>();
        assert_eq!(roles, [false, false, false, true]);
        parser.run(&mut Kernel::new(100_000), false)?;
        assert_eq!(parser.program.queries[0].public_positions(), [0]);
        for ordinary in [
            "public : nat = 1\n%query X = public",
            "%query X = public\npublic : nat = 1",
            "%rule ok : p (tag public)\n%query p (tag public)",
        ] {
            assert!(read_public(ordinary)?.queries[0]
                .public_positions()
                .is_empty());
        }
        let source = "p : {0 i : nat} -> nat -> type\nyes : p {1} 2\n";
        let p = read_public(&format!(
            "{source}%query p public X\n%query p {{1}} public Y"
        ))?;
        assert_eq!(p.queries[0].public_positions(), [0]);
        assert_eq!(p.queries[1].public_positions(), [1]);
        let named = read_public(&format!("{source}public : nat\n%query p (public) X"))?;
        assert!(named.queries[0].public_positions().is_empty());
        for tail in [
            "%query p public",
            "%query p public public X",
            "%query p (public X)",
            "%query p (add public X 1)",
            "%query p public {1} X",
            "%query p public 1 X",
            "%query p public X + 1",
            "%query p public X Y Z",
            "public : nat\n%query p public X",
        ] {
            assert!(read_public(&format!("{source}{tail}")).is_err(), "{tail}");
        }
        Ok(())
    }

    #[test]
    fn long_dependent_telescope() {
        // The shared domain of a and b consumes one expression. The
        // implicit field and each arrow move a one more level out.
        let n = 2048;
        let src = format!("(0 a b : type) -> {{0 x : a}} -> {}a", "a -o ".repeat(n));
        let mut parser = Parser::new(&src).unwrap();
        let mut k = Kernel::new(n + 5);
        let mut t = parser.expr(&mut k).unwrap();
        assert!(parser.locals.is_empty() && parser.eat(".") && parser.peek().is_empty());
        assert!(k.tick().is_err());
        for level in 0..n + 3 {
            let Node::Pi(q, dom, body, binder) = k.node(t) else {
                panic!()
            };
            match level {
                0 | 1 => assert!(matches!(binder, Binder::Named(_)) && dom == TYPE),
                2 => assert!(binder == Binder::Implicit && q == Qty::Zero),
                _ => assert!(binder == Binder::Arrow && q == Qty::One),
            }
            if level >= 2 {
                assert!(matches!(k.node(dom), Node::Var(i) if i == level - 1));
            }
            t = body;
        }
        assert!(matches!(k.node(t), Node::Var(i) if i == n + 2));
    }

    fn propose(produce: Producer) {
        let mut k = Kernel::new(100_000);
        let mut source = Parser::new("%synth bad : void")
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
    fn cancelled_editor_path_drops_provisional_bindings() -> Result<(), String> {
        let source = "seed : nat\n%synth first : nat\n%synth second : nat";
        let mut parser = Parser::new(source)?.with_discovery(Discovery {
            produce: |_, _, _| unreachable!(),
            lower: |_, _, _, _, _, _| (),
        });
        let stop = crate::lf::Interrupt::default();
        let mut checked = Prefix::prepare(&mut parser, &Modules::default(), &stop)?;
        checked.check_entry(&mut parser, |_| unreachable!())?;
        let result = checked.check_entry(&mut parser, |mut entry| {
            let mut left = entry.remaining();
            entry.follow(&mut left, true, |k, _| {
                if k.declared("first") {
                    stop.cancel();
                }
                Ok(Some("seed".into()))
            })?;
            Ok(())
        });
        assert!(result.unwrap_err().contains("cancelled"));
        assert!(checked.kernel().declared("seed"));
        assert!(!checked.kernel().declared("first"));
        assert!(parser.certificates.is_empty());
        let mut fresh = Parser::new(source)?;
        let resumed = checked
            .finish(&mut parser)
            .resume(&mut fresh, parser.tokens.len());
        assert!(resumed.kernel().declared("seed"));
        assert!(!resumed.kernel().declared("first"));
        Ok(())
    }

    #[test]
    fn previews_keep_only_the_original_prefix() {
        let large = "9".repeat(110);
        let text = format!(
            "x : nat = {large}\n%rule label : path 1\n%use lists\nlater = [x]\n%use foundation\nlast = 7"
        );
        let mut input = Parser::new(&text).unwrap();
        let analysis = crate::lf::Interrupt::default();
        let mut checked = Prefix::prepare(&mut input, &Modules::default(), &analysis).unwrap();
        let mut starts = Vec::new();
        while !input.peek().is_empty() {
            starts.push(input.at);
            checked.check(&mut input).unwrap();
        }
        let prefix = checked.finish(&mut input);
        analysis.cancel();
        let request = crate::lf::Interrupt::default();
        let mut cursor = prefix.previews(&request);
        let mut trial =
            |first, text: &str| cursor.at(first, &mut Parser::new(text).unwrap(), |p, k| p.decl(k));
        // The current request has its own interrupt and can see the
        // entire prior context, including derived names and pooled words.
        assert!(
            trial(starts[5], &format!("%check refl nat x : eq nat x {large}"))
                .unwrap()
                .is_ok()
        );
        assert!(trial(starts[5], "last = later").unwrap().is_ok());
        assert!(trial(starts[5], "%check last : list nat").unwrap().is_err());
        assert!(trial(starts[3], "%check refl nat x : eq nat x x")
            .unwrap()
            .is_err());
        assert!(trial(starts[3], "later = [x]").unwrap().is_ok());
        for edit in ["label = 1", "path : type", "later = [x]"] {
            assert!(trial(starts[2], edit).unwrap().is_err(), "{edit}");
        }
        assert!(trial(starts[2], "path = 1").unwrap().is_err());
        assert!(trial(starts[1], "label = x").unwrap().is_ok());
        // Neither a suffix already discarded nor a partial declaration
        // is a valid boundary. An interrupt must not clear the live state.
        assert!(trial(starts[5], "last = 1").is_none());
        assert!(trial(starts[0] + 1, "y = 1").is_none());
        request.cancel();
        assert!(trial(starts[0], "%check 1 : nat")
            .unwrap()
            .unwrap_err()
            .contains("cancelled"));
        assert!(prefix.kernel.declared("last"));
    }

    #[test]
    fn run_local_producer_requires_discovery() {
        let mut parser = Parser::new("%synth value : nat").unwrap();
        let mut k = Kernel::new(100_000);
        let err = parser
            .run_with(
                &mut k,
                false,
                Some(&mut |_, _, _| panic!("verifier invoked a producer")),
            )
            .unwrap_err();
        assert!(err.contains("expected supplied LF evidence"));
    }

    #[test]
    fn discovery_binds_only_replayable_evidence() {
        propose(|_, _, _| Ok("0".into()));
    }

    #[test]
    fn a_proposal_cannot_extend_its_own_signature() {
        propose(|k, _, _| {
            Parser::new("injected : void")?.run(k, false)?;
            Ok("injected".into())
        });
    }

    #[test]
    fn colliding_applications_keep_their_exact_children() -> Result<(), String> {
        use Part::{App, Constant, Number};
        let mut k = Kernel::new(10_000);
        let mut parser = Parser::new("%query lt 0 1")?;
        parser.run(&mut k, false)?;
        let q = &parser.program.queries[0];
        for count in [0, 1, 32] {
            let mut p = Proposal::new(&mut k, q);
            p.reserve_applications(count);
            let add = p.push(Constant("add")).unwrap();
            let mul = p.push(Constant("mul")).unwrap();
            let zero = p.push(Number(0)).unwrap();
            let one = p.push(Number(1)).unwrap();
            let pairs = [(add, zero), (add, one), (mul, zero)];
            let ids = pairs.map(|(f, x)| p.push(App(f, x)).unwrap());
            p.reserve_applications(64);
            for (i, (f, x)) in pairs.into_iter().enumerate().rev() {
                let again = p.push(App(f, x)).unwrap();
                assert_eq!(p.nodes[again], p.nodes[ids[i]]);
                assert!(p.kernel.node(p.nodes[again].0) == Node::App(p.nodes[f].0, p.nodes[x].0));
            }
        }
        Ok(())
    }

    #[test]
    fn a_shared_child_still_counts_under_each_parent() -> Result<(), String> {
        use crate::lf::{MAX_CHECK_DEPTH, NAT};
        use Part::{App, Constant, Number};
        let mut k = Kernel::new(100_000);
        let mut parser = Parser::new("%query lt 0 1")?;
        parser.run(&mut k, false)?;
        let q = &parser.program.queries[0];
        let mut p = Proposal::new(&mut k, q);
        let add = p.push(Constant("add")).unwrap();
        let zero = p.push(Number(0)).unwrap();
        let step = p.push(App(add, zero)).unwrap();
        let shared = p.push(App(step, zero)).unwrap();
        // Repeating applications shares their arena identity but retains
        // each local address and the full depth of the child.
        let plus = p.push(Constant("add")).unwrap();
        let again = p.push(App(plus, zero)).unwrap();
        assert_eq!(p.nodes[again], p.nodes[step]);
        let left = p.push(App(add, shared)).unwrap();
        let mut right = shared;
        for _ in 3..MAX_CHECK_DEPTH - 1 {
            right = p.push(App(step, right)).unwrap();
        }
        let root = p.push(App(left, right)).unwrap();
        assert!(p.fits(shared, 2));
        assert!(!p.fits(shared, 1));
        assert!(p.fits(root, MAX_CHECK_DEPTH - 1));
        assert!(!p.fits(root, MAX_CHECK_DEPTH - 2));
        assert!(p.push(App(left, root)).is_none());
        let (left, root) = (p.nodes[left].0, p.nodes[root].0);

        // Round-trip the depth boundary and feed the reader one more
        // application of the same already seen prefix to the entire root.
        let mut graph = evidence::Graph::new(&q.scope);
        let ty = graph.root(&mut k, NAT)?;
        let value = graph.root(&mut k, root)?;
        let prefix = graph.index(left).unwrap();
        let rows = graph.text.strip_prefix(evidence::HEADER).unwrap();
        let read = |k: &mut Kernel, s: &str| evidence::Reader::new(s, &q.scope).judgment(k);
        let good = format!("{rows}check {ty} {value}\n");
        read(&mut k, &good)?;
        let mut short = good.lines().count() - 1;
        assert!(k
            .isolated(&mut short, |k| read(k, &good))
            .map_err(String::from)
            .unwrap_err()
            .contains("budget exhausted"));
        let deep = format!("{rows}app {prefix} {value}\ncheck {ty} {}\n", value + 1);
        assert!(matches!(read(&mut k, &deep), Err(GraphError::Limit(e)) if e.contains("too deep")));
        Ok(())
    }

    #[test]
    fn shared_decisions_still_check_each_premise() -> Result<(), String> {
        use Part::{App, Constant, Decide};
        let mut k = Kernel::new(100_000);
        let mut parser = Parser::new(
            "p : type\ngood : lt 0 1 -o lt 1 2 -o p\nbad : lt 0 1 -o lt 1 0 -o p\n%query p",
        )?;
        parser.run(&mut k, false)?;
        let q = &parser.program.queries[0];
        for name in ["good", "bad", "good"] {
            let result = try_proposal(&mut k, q, &mut 100_000, None, |p| {
                let goal = p.push(Constant("p"))?;
                let f = p.push(Constant(name))?;
                let a = p.push(Decide)?;
                let b = p.push(Decide)?;
                assert_eq!(p.nodes[a], p.nodes[b]);
                let g = p.push(App(f, a))?;
                let term = p.push(App(g, b))?;
                Some((goal, term))
            });
            if name == "bad" {
                assert!(result.is_err())
            } else {
                assert!(result?)
            }
        }
        Ok(())
    }

    #[test]
    fn closed_proposals_obey_the_same_source_and_type_checks_as_text() {
        let mut k = Kernel::new(100_000);
        let mut source = Parser::new("p : nat -> type\na : p 0\nb : p 1\n%query p 0").unwrap();
        source.run(&mut k, false).unwrap();
        let q = &source.program.queries[0];
        let pool = k.pool().mark();
        let before = k.push(Node::Decide);
        for (n, proof, ok) in [(0, "a", true), (1, "b", false), (0, "b", false)] {
            let text = format!("%check {proof} : p {n}");
            assert_eq!(check_answer(&mut k, q, &text).is_ok(), ok);
            let proposal = try_proposal(&mut k, q, &mut 100_000, None, |g| {
                let p = g.push(Part::Constant("p"))?;
                let v = g.push(Part::Number(n))?;
                Some((g.push(Part::App(p, v))?, g.push(Part::Constant(proof))?))
            });
            assert_eq!(proposal == Ok(true), ok);
        }
        assert!(try_proposal(&mut k, q, &mut 100_000, None, |_| Some((0, 0))).is_err());
        let mut fuel = 1;
        let exhausted = try_proposal(&mut k, q, &mut fuel, None, |g| {
            g.push(Part::Number(0))?;
            None
        });
        assert_eq!(fuel, 0);
        assert!(String::from(exhausted.unwrap_err()).contains("budget exhausted"));
        assert_eq!(k.pool().mark(), pool);
        assert_eq!(k.push(Node::Decide), before + 1);
        assert!(k.declared("p") && k.declared("a") && k.declared("b"));
        let stop = crate::lf::Interrupt::default();
        k.set_interrupt(&stop);
        stop.cancel();
        assert!(try_proposal(&mut k, q, &mut 100_000, None, |g| {
            g.push(Part::Number(0))?;
            None
        })
        .map_err(String::from)
        .unwrap_err()
        .contains("cancelled"));
    }

    #[test]
    fn law_requires_one_check_in_the_given_signature() {
        let mut k = Kernel::new(1);
        let scope = Scope::default();
        let result = check_law(&mut k, "invented : void\n%check invented : void", &scope);
        assert!(!k.declared("invented"));
        assert!(result.is_err());
        assert!(check_law(&mut k, "%check 1 : nat\n%check 2 : nat", &scope).is_err());
        assert!(check_law(&mut k, "%check 1 : void", &scope).is_err());
    }

    #[test]
    fn omitted_index_replay_is_metered() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new(
            "key : nat -> type\nr : key 2\nf : {0 n : nat} -> key n -> int -> nat = n k x => 2\np : int -> nat -> type\nok : p 2 3\n%query p (add X 0) (add (f r X) 1)",
        )?;
        p.run(&mut k, false)?;
        let q = &p.program.queries[0];
        let claim = "%check ok : p 2 3\n%inputs 2";
        let (_, cost) = measured_answer(&mut k, q, claim, |_, _| Ok(()))?;
        let short = read_answer_with_budget(&mut k, q, claim, cost - 1, |_, _| Ok(()));
        assert!(short.unwrap_err().contains("budget exhausted"));
        read_answer_with_budget(&mut k, q, claim, cost + 1, |_, _| Ok(()))?;
        assert!(check_answer(&mut k, q, "%check ok : p 2 3\n%inputs 3").is_err());
        check_answer(&mut k, q, claim)
    }

    #[test]
    fn neutral_evidence_does_not_supply_a_census_value() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new(
            "n : nat\np : {0 x : nat} -> nat -> type\nhit : p {(add n 1)} 3\n%query p {(add n 1)} _",
        )?;
        p.run(&mut k, false)?;
        let q = &p.program.queries[0];
        let claim = "%check hit : p {(add n 1)} 3";
        let (_, cost) = measured_answer(&mut k, q, claim, |_, _| Ok(()))?;
        let short = read_answer_with_budget(&mut k, q, claim, cost - 1, |_, _| Ok(()));
        assert!(short.unwrap_err().contains("budget exhausted"));
        assert!(
            measured_numeric(&mut k, q, claim, |_, _| -> Result<(), String> {
                panic!("published an incomplete valuation")
            })
            .is_err()
        );
        check_answer(&mut k, q, claim)
    }

    #[test]
    fn failed_query_writes_preserve_the_checked_prefix() -> Result<(), String> {
        let src =
            "p : type\nfirst : p\nf : nat -> type\nsecond : f 6\n%query p\n%query f (add X X)";
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new(src)?;
        p.run(&mut k, false)?;
        let make = |k: &mut Kernel| -> Result<QueryGraph, String> {
            let mut graph = QueryGraph::new(&p.scope);
            graph.record_text(k, &p.program.queries[0], "%check first : p")?;
            Ok(graph)
        };
        let q = &p.program.queries[1];
        let text = "%check second : f 6\n%inputs 3";
        let mut reference = make(&mut k)?;
        let prefix = reference.0.text.clone();
        let (_, cost) = read_checked(
            &mut k,
            q,
            text,
            100_000,
            Some(&mut reference),
            ClaimMode::Text,
            |_, _| Ok(()),
        )?;
        let expected = reference.finish();
        assert_eq!(replay(&Modules::default(), src, &expected, 100_000)?, 2);
        let mut graph = make(&mut k)?;
        // Include exhaustion during graph construction and on the last input.
        for limit in 0..=cost {
            let err = read_checked(
                &mut k,
                q,
                text,
                limit,
                Some(&mut graph),
                ClaimMode::Text,
                |_, _| Ok(()),
            )
            .unwrap_err();
            assert!(err.contains("LF answer budget exhausted"));
            assert_eq!(graph.0.text, prefix);
        }
        graph.record_text(&mut k, q, text)?;
        assert_eq!(graph.finish(), expected);
        Ok(())
    }

    #[test]
    fn shared_proposal_commits_only_with_fuel_to_spare() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new("p : type\nsecond : p\n%query p")?;
        p.run(&mut k, false)?;
        let q = &p.program.queries[0];
        let mut proposal = |g: &mut QueryGraph, left: &mut usize| {
            try_proposal(&mut k, q, left, Some(g), |parts| {
                let goal = parts.push(Part::Constant("p"))?;
                let proof = parts.push(Part::Constant("second"))?;
                Some((goal, proof))
            })
        };
        let mut reference = QueryGraph::new(&p.scope);
        let mut retry = QueryGraph::new(&p.scope);
        let mut left = usize::MAX;
        assert!(proposal(&mut reference, &mut left)?);
        let cost = usize::MAX - left;
        let before = retry.0.text.clone();
        for n in 0..=cost {
            let mut limit = n;
            let err = String::from(proposal(&mut retry, &mut limit).unwrap_err());
            assert!(err.contains("LF answer budget exhausted"));
            assert_eq!(limit, 0);
            assert_eq!(retry.0.text, before);
        }
        let mut limit = cost + 1;
        assert!(proposal(&mut retry, &mut limit)?);
        assert_eq!(limit, 1);
        assert_eq!(retry.finish(), reference.finish());
        Ok(())
    }

    #[test]
    fn cancelled_query_discards_temporary_addresses() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new("p : type\nfirst : p\nnext : p -> p\n%query p")?;
        p.run(&mut k, false)?;
        let q = &p.program.queries[0];
        let stop = crate::lf::Interrupt::default();
        k.set_interrupt(&stop);
        let mut graph = QueryGraph::new(&p.scope);
        let first = k.lookup("first")?;
        let next = k.lookup("next")?;
        let err = k
            .isolated(&mut 100_000, |k| {
                graph.0.append_query(|g| {
                    let t = k.push(Node::App(next, first));
                    g.root(k, t)?;
                    stop.cancel();
                    k.check_budget()
                })
            })
            .unwrap_err();
        assert!(err.contains("cancelled"));
        k.set_interrupt(&crate::lf::Interrupt::default());
        graph.record_text(&mut k, q, "%check first : p")?;
        let mut fresh = QueryGraph::new(&p.scope);
        fresh.record_text(&mut k, q, "%check first : p")?;
        assert_eq!(graph.finish(), fresh.finish());
        Ok(())
    }

    #[test]
    fn resolution_records_only_a_matching_claim_within_both_limits() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new("p : nat -> type\na : p 0\nb : p 1\n%query p _")?;
        p.run(&mut k, false)?;
        let q = &p.program.queries[0];
        let text = "%check a : p 0";
        let goal = k.constant_type(k.lookup("a")?);
        let wrong = k.constant_type(k.lookup("b")?);
        let graph = || QueryGraph::new(&q.scope);
        let mut prior = graph();
        let (_, written) = read_checked(
            &mut k,
            q,
            text,
            100_000,
            Some(&mut prior),
            ClaimMode::Text,
            |_, _| Ok(()),
        )?;
        let expected = prior.finish();
        let mut current = graph();
        assert!(!current.record_resolved(&mut k, q, text, wrong)?);
        assert!(current
            .record_resolved(&mut k, q, "%check b : p 0", goal)
            .is_err());
        assert!(current.record_resolved(&mut k, q, text, goal)?);
        assert_eq!(current.finish(), expected);

        // Agreement can cost more or less than emitting the graph.
        // Each gets the allowance remaining after the shared text check.
        let mut expanded = Parser::new("p (add (add 0 0) (add 0 0))")?;
        let reduced = expanded.expr(&mut k)?;
        for original in [goal, reduced] {
            let (same, compared) = measured_answer(&mut k, q, text, |k, t| k.equal(original, t))?;
            assert!(same);
            let cost = compared.max(written);
            let mut just = graph();
            let prefix = just.0.text.clone();
            assert!(just
                .record_resolved_at(&mut k, q, text, original, cost)
                .unwrap_err()
                .contains("LF answer budget exhausted"));
            assert_eq!(just.0.text, prefix);
            assert!(just.record_resolved_at(&mut k, q, text, original, cost + 1)?);
            assert_eq!(just.finish(), expected);
        }
        Ok(())
    }

    #[test]
    fn resolved_terms_still_require_a_visible_matching_proof() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new("p : nat -> type\na : p 0\nb : p 1\n%query p 0")?;
        p.run(&mut k, false)?;
        let q = &mut p.program.queries[0];
        let a = k.lookup("a")?;
        let b = k.lookup("b")?;
        let goal = k.constant_type(a);
        let wrong = k.constant_type(b);
        // A valid alternate spelling must not repair an ill-typed graph.
        assert!(check_resolved(&mut k, q, "p 0", goal, a, "a")?);
        assert!(check_resolved(&mut k, q, "p 0", goal, b, "a").is_err());
        assert!(check_resolved(&mut k, q, "p 1", wrong, b, "b").is_err());
        assert!(check_resolved(&mut k, q, "p", goal, a, "a").is_err());
        assert!(check_resolved(&mut k, q, "p 0", a, a, "a").is_err());
        assert!(!check_resolved(&mut k, q, "p 0", wrong, a, "a")?);
        let mut short = 1;
        assert!(try_resolved(&mut k, q, "p 0", goal, a, &mut short)
            .unwrap_err()
            .contains("LF answer budget exhausted"));
        assert_eq!(short, 0);
        // Shadowing a source name must not preserve access to the old ID.
        Arc::make_mut(&mut q.scope).insert("a".into(), "Other::a".into());
        assert!(check_resolved(&mut k, q, "p 0", goal, a, "a").is_err());
        Arc::make_mut(&mut q.scope).clear();
        let stop = crate::lf::Interrupt::default();
        k.set_interrupt(&stop);
        stop.cancel();
        assert!(check_resolved(&mut k, q, "p 0", goal, a, "a")
            .unwrap_err()
            .contains("cancelled"));
        Ok(())
    }

    #[test]
    fn resolved_proofs_recheck_linear_uses_after_rewind() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new(
            "a : type\nt : a\npairA : a -> a -> a\np : type\nok : (a -o a) -> p\n%query p",
        )?;
        p.run(&mut k, false)?;
        let query = &p.program.queries[0];
        let goal = k.lookup("p")?;
        let head = k.lookup("ok")?;
        for copies in [1, 2, 0, 1] {
            let accepted = k.isolated(&mut 100_000, |k| {
                let x = k.push(Node::Var(0));
                let pair = k.lookup("pairA").unwrap();
                let left = k.push(Node::App(pair, x));
                let both = k.push(Node::App(left, x));
                let body = [k.lookup("t").unwrap(), x, both][copies];
                let lambda = k.lambda("x".into(), body);
                let proof = k.push(Node::App(head, lambda));
                check_resolved(k, query, "p", goal, proof, "ok (x => x)")
            });
            match copies {
                1 => assert_eq!(accepted, Ok(true)),
                0 => assert!(accepted.unwrap_err().contains("unused at scope exit")),
                _ => assert!(accepted
                    .unwrap_err()
                    .contains("unavailable at this occurrence")),
            }
        }
        Ok(())
    }

    #[test]
    fn law_checks_do_not_spend_the_callers_arena_or_fuel() {
        let mut k = Kernel::new(1);
        let words = k.pool().mark();
        let scope = Scope::default();
        let law = &format!("%check 1{} : nat", "0".repeat(200));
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
            let text = format!("{conflict} : nat\n%use {kit}");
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
            Parser::new("injected : void")?.run(k, false)?;
            Ok(String::new())
        })
        .unwrap();
        assert!(!k.declared("injected"));
    }
}
