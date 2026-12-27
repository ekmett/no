//! One immutable editor snapshot. Byte offsets stay internal to the lexer.
//! LSP uses zero-based UTF-16 positions, even for non-BMP text in strings.
use crate::json::{quote, Json};
use crate::lf::{Interrupt, Kernel};
#[path = "workspace.rs"]
mod workspace;
use crate::lf_parse::{ident, variable, Parser, Token};
use crate::lf_parse::{ImportedDecl, Modules, Prefix, Previews, Scope};
use no_core::literate;
use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::rc::Rc;
pub(crate) use workspace::{invalidated, Source, UriIndex};

// Called only for a successfully checked signature. A written inferred
// telescope is replaced by its elaboration in hovers and refactorings.
fn signature_body(tokens: &[Token], mut at: usize, end: usize) -> usize {
    while let Some(next) = Parser::ordered_end(&tokens[..end], at) {
        at = next;
    }
    at
}

// Reprint only linear arrows. A raw text replacement would also
// rewrite comments, quoted strings and mode labels such as -out.
fn signature_text(source: &str, tokens: &[Token], first: usize, end: usize) -> String {
    let mut text = String::new();
    let mut start = tokens[first].start;
    for t in &tokens[first..end] {
        if t.text == "-o" {
            text.push_str(&source[start..t.start]);
            text.push('⊸');
            start = t.end;
        }
    }
    text.push_str(&source[start..tokens[end].start]);
    text
}

// A rename may change a written name. It must preserve all layout
// delimiters and the identity of every binder.
fn same_binding(a: &Token, b: &Token) -> bool {
    a.local == b.local
        && a.is_contextual_keyword() == b.is_contextual_keyword()
        && (!(a.is_virtual() || b.is_virtual()) || a.same_syntax(b))
}

// Local and workspace renames follow the parser's identifier rules.
fn rename_name(j: &Json, p: usize) -> Result<&str, String> {
    let new = j
        .field(p, "newName")
        .ok_or("Expected newName".to_string())?;
    if !ident(new)
        || new == "_"
        || !new
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'\'')
    {
        return Err("Invalid or reserved name".to_string());
    }
    Ok(new)
}

fn units(s: &str) -> usize {
    s.chars()
        .map(|ch| if ch as u32 > 0xffff { 2 } else { 1 })
        .sum()
}
fn offsets(text: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for (i, b) in text.bytes().enumerate() {
        if b == b'\n' {
            starts.push(i + 1);
        }
    }
    starts
}

fn byte(text: &str, starts: &[usize], msg: &Json, p: usize) -> Option<usize> {
    let line = usize::try_from(msg.int(msg.key(p, "line"))?).ok()?;
    let mut col = usize::try_from(msg.int(msg.key(p, "character"))?).ok()?;
    let start = *starts.get(line)?;
    let end = starts.get(line + 1).copied().unwrap_or(text.len());
    let mut at = start;
    for c in text[start..end].chars() {
        if col == 0 || c == '\n' || c == '\r' {
            break;
        }
        col = col.checked_sub(if c as u32 > 0xffff { 2 } else { 1 })?;
        at += c.len_utf8();
    }
    Some(at)
}
fn span(text: &str, starts: &[usize], msg: &Json, id: usize) -> Option<(usize, usize)> {
    let a = byte(text, starts, msg, msg.key(id, "start"))?;
    let b = byte(text, starts, msg, msg.key(id, "end"))?;
    if a > b {
        None
    } else {
        Some((a, b))
    }
}

// LSP SymbolKind and CompletionItemKind use different numbering.
#[derive(Clone, Copy)]
enum DeclKind {
    Class = 5,
    Method = 6,
    Function = 12,
}

impl DeclKind {
    fn completion(self) -> u8 {
        match self {
            Self::Class => 7,
            Self::Method => 2,
            Self::Function => 3,
        }
    }
}

struct Decl {
    kind: DeclKind,
    // A constructor or method shares its enclosing declaration with its siblings.
    owner: (usize, usize),
    name: usize,
    first: usize,
    last: usize,
    signature_end: usize,
    detail: String,
    suggested: Option<String>,
    parameters: Vec<(usize, String)>,
    prefix: String,
}
// The parser sees code at the same byte offsets as the original text.
// All protocol positions and edits refer to the original document.
#[derive(Default)]
struct Literate {
    source: String,
    ranges: Vec<Range<usize>>,
}

struct Methods {
    module: Option<String>,
    names: Vec<String>,
}

#[derive(Clone)]
enum Backing {
    Entry(Rc<Modules>),
    Indexed,
    Blocked,
}

pub struct Document {
    prefix: Option<Prefix>,
    // Only open buffers have a client version.
    pub version: Option<i32>,
    pub text: String,
    literate: Option<Literate>,
    backing: Backing,
    // Invalidation tracks both suffixes. Only selected sources can
    // contribute declarations to the workspace.
    pub dependencies: Vec<String>,
    pub resolved: Vec<String>,
    imports: Scope,
    body_start: usize,
    starts: Vec<usize>,
    tokens: Vec<Token>,
    decls: Vec<Decl>,
    pub diagnostics: String,
    globals: HashSet<usize>,
    labels: HashSet<usize>,
    // An implementation label refers to its class's method even when
    // the module is qualified and a local of the same name is visible.
    method_families: HashMap<usize, Rc<Methods>>,
    hole: Option<(usize, usize)>,
}

pub enum Change {
    Same,
    Lines,
    Tokens,
}

impl Document {
    fn source(&self) -> &str {
        self.literate.as_ref().map_or(&self.text, |l| &l.source)
    }
    // The end of a code line, including a bare Bird marker, is a
    // valid insertion point. Prose and delimiter lines have no span.
    fn code_in(&self, a: usize, b: usize) -> bool {
        let Some(l) = &self.literate else { return true };
        let i = l.ranges.partition_point(|r| r.end < a);
        l.ranges
            .get(i)
            .is_some_and(|r| r.start < b || (a == b && r.start == b))
    }

    fn where_at(&self, i: usize) -> (usize, usize) {
        let line = self.starts.partition_point(|&s| s <= i) - 1;
        (line, units(&self.text[self.starts[line]..i]))
    }
    fn pos(&self, i: usize) -> String {
        let (line, col) = self.where_at(i);
        format!(r#"{{"line":{},"character":{}}}"#, line, col)
    }
    fn range(&self, i: usize, j: usize) -> String {
        format!(r#"{{"start":{},"end":{}}}"#, self.pos(i), self.pos(j))
    }
    fn end(&self, i: usize) -> usize {
        self.tokens[i].end
    }
    fn token_range(&self, i: usize) -> String {
        self.range(self.tokens[i].start, self.end(i))
    }
    fn problem(&mut self, start: usize, end: usize, message: &str) {
        self.diagnostics.pop();
        if self.diagnostics.len() > 1 {
            self.diagnostics.push(',')
        }
        self.diagnostics.push_str(&format!(
            r#"{{"range":{},"severity":1,"source":"no","message":{}}}]"#,
            self.range(start, end),
            quote(message)
        ));
    }
    fn at(&self, msg: &Json, params: usize) -> Option<usize> {
        let i = byte(&self.text, &self.starts, msg, msg.key(params, "position"))?;
        if !self.code_in(i, i) {
            return None;
        }
        // Several layout closures and EOF can share the end of a name.
        // At that position, navigate to the last written token.
        let limit = self.tokens.partition_point(|t| t.start <= i);
        let j = self.tokens[..limit]
            .iter()
            .rposition(|t| t.start != t.end)?;
        if j > 0
            && self.tokens[j].start == i
            && self.tokens[j].local.is_none()
            && self.end(j - 1) == i
            && (self.tokens[j - 1].local.is_some() || self.external(j - 1).is_some())
        {
            return Some(j - 1);
        }
        if i <= self.end(j) {
            Some(j)
        } else {
            None
        }
    }
    fn target(&self, msg: &Json, params: usize) -> Option<usize> {
        self.tokens[self.at(msg, params)?].local
    }

    pub fn apply(mut text: String, msg: &Json, changes: usize) -> Option<String> {
        for &edit in msg.list(changes)? {
            let new = msg.field(edit, "text")?;
            let range = msg.key(edit, "range");
            if range == 0 {
                text = new.to_string();
                continue;
            }
            let (a, b) = span(&text, &offsets(&text), msg, range)?;
            text.replace_range(a..b, new);
        }
        Some(text)
    }

    fn analyze(&self, uri: &str, text: String, stop: &Interrupt) -> Self {
        Analysis::new(uri, text, self.version).check(stop, |doc, parser| {
            doc.backing = self.backing.clone();
            let modules = doc.modules().ok_or("Expected a checked entry")?;
            Prefix::prepare_after(parser, modules, stop, self.prefix.as_ref())
        })
    }

    fn modules(&self) -> Option<&Modules> {
        match &self.backing {
            Backing::Entry(graph) => Some(graph),
            Backing::Indexed | Backing::Blocked => None,
        }
    }

    pub fn is_index(&self) -> bool {
        matches!(self.backing, Backing::Indexed)
    }

    // Blocked imports share direct invalidation edges with indexes, but
    // have no successful check to promote for edits.
    pub fn recorded_import(&self) -> bool {
        !matches!(self.backing, Backing::Entry(_))
    }

    pub fn invalidated(&self, changes: &HashMap<&str, Change>) -> bool {
        self.dependencies
            .iter()
            .any(|uri| match changes.get(uri.as_str()) {
                Some(Change::Tokens) => true,
                // Errors from preparing an import can mention its source line.
                // Successful checks navigate via the current owning document.
                Some(Change::Lines) => self.prefix.is_none() && !self.is_index(),
                _ => false,
            })
    }
}

// Use the same tokens to classify an edit and check the buffer. All
// changes must be known before validating any checked prefix.
pub struct Analysis {
    doc: Document,
    parser: Result<Parser, String>,
}
enum Pass<'a> {
    Entry(&'a mut Prefix),
    Import(&'a str, &'a Kernel, std::vec::IntoIter<ImportedDecl>),
}

impl Document {
    fn blank(uri: &str, text: String, version: Option<i32>) -> (Self, Result<(), String>) {
        let key = crate::file_uri::normalize(uri);
        let mut status = Ok(());
        let literate = if literate::is_literate(&key) {
            Some(match literate::unlit_with_ranges(&key, &text) {
                Ok((source, ranges)) => Literate {
                    source: source.into_owned(),
                    ranges,
                },
                Err(e) => {
                    status = Err(e);
                    Literate::default()
                }
            })
        } else {
            None
        };
        (
            Self {
                prefix: None,
                backing: Backing::Entry(Rc::default()),
                dependencies: Vec::new(),
                resolved: Vec::new(),
                imports: Scope::default(),
                body_start: 0,
                starts: offsets(&text),
                literate,
                text,
                version,
                tokens: Vec::new(),
                decls: Vec::new(),
                diagnostics: "[]".to_string(),
                globals: HashSet::new(),
                labels: HashSet::new(),
                method_families: HashMap::new(),
                hole: None,
            },
            status,
        )
    }
}

impl Analysis {
    pub fn new(uri: &str, text: String, version: impl Into<Option<i32>>) -> Self {
        let (doc, valid) = Document::blank(uri, text, version.into());
        let parser = valid.and_then(|_| crate::discovery::parser(doc.source()));
        Self { parser, doc }
    }

    pub fn change(&self, old: &Document) -> Change {
        if self.doc.text == old.text {
            return Change::Same;
        }
        let Ok(new) = &self.parser else {
            return Change::Tokens;
        };
        if new.tokens.len() != old.tokens.len() {
            return Change::Tokens;
        }
        let mut change = Change::Same;
        for (a, b) in new.tokens.iter().zip(&old.tokens) {
            if !a.same_syntax(b) {
                return Change::Tokens;
            }
            if a.line != b.line {
                change = Change::Lines;
            }
        }
        change
    }

    pub fn resume(&mut self, prev: &mut Document, changes: &HashMap<&str, Change>) {
        let Ok(parser) = &mut self.parser else {
            return;
        };
        if prev.invalidated(changes) {
            return;
        }
        let shared = parser
            .tokens
            .iter()
            .zip(&prev.tokens)
            .take_while(|(a, b)| a.same_syntax(b))
            .count();
        // A new directive at the old boundary extends the header.
        if shared < prev.body_start || parser.tokens[prev.body_start].is_module_directive() {
            return;
        }
        let Some(prefix) = prev.prefix.take() else {
            return;
        };
        parser.at = prev.body_start;
        parser.scope.clone_from(&prev.imports);
        self.doc.backing = prev.backing.clone();
        self.doc.dependencies.clone_from(&prev.dependencies);
        self.doc.resolved.clone_from(&prev.resolved);
        self.doc.prefix = Some(prefix.resume(parser, shared));
    }

    fn check(
        self,
        stop: &Interrupt,
        prepare: impl FnOnce(&mut Document, &mut Parser) -> Result<Prefix, String>,
    ) -> Document {
        let Self { mut doc, parser } = self;
        let mut parser = match parser {
            Ok(p) => p,
            Err(e) => {
                let line = e
                    .split_whitespace()
                    .nth(1)
                    .and_then(|n| n.trim_end_matches(':').parse::<usize>().ok())
                    .unwrap_or(1)
                    - 1;
                let a = doc.starts.get(line).copied().unwrap_or(0);
                let b = doc.starts.get(line + 1).copied().unwrap_or(doc.text.len());
                let width = doc.text[a..b].trim_end_matches(['\r', '\n']).len();
                let start = doc
                    .literate
                    .as_ref()
                    .and_then(|l| {
                        l.ranges
                            .iter()
                            .find(|r| r.start >= a && r.start <= a + width)
                    })
                    .map_or(a, |r| r.start);
                doc.problem(start, a + width, &e);
                return doc;
            }
        };
        let prepared = match doc.prefix.take() {
            Some(mut prefix) => {
                prefix.set_interrupt(stop);
                Ok(prefix)
            }
            None => prepare(&mut doc, &mut parser),
        };
        let mut checked = match prepared {
            Ok(prefix) => prefix,
            Err(e) => {
                let at = parser.at.min(parser.tokens.len() - 1);
                let t = &parser.tokens[at];
                doc.problem(t.start, t.end, &e);
                doc.tokens = std::mem::take(&mut parser.tokens);
                return doc;
            }
        };
        let mut doc = Self::index(doc, &mut parser, Pass::Entry(&mut checked), stop);
        doc.prefix = Some(checked.finish(&mut parser));
        doc
    }

    // Use the same source links and declaration rendering for an editor
    // entry and for declarations just checked under their module prefix.
    fn index(
        mut doc: Document,
        parser: &mut Parser,
        mut pass: Pass<'_>,
        stop: &Interrupt,
    ) -> Document {
        let module = match pass {
            Pass::Entry(_) => None,
            Pass::Import(name, ..) => Some(name),
        };
        doc.imports = parser.scope.clone();
        doc.body_start = parser.at;
        let mut globals = HashMap::<String, usize>::new();
        let mut failures = Vec::new();
        let mut rejected = HashSet::new();
        let mut search_ranges = Vec::new();
        let mut predicates = HashMap::<String, usize>::new();
        // Declaration checking includes %synth and %find. Relational queries
        // are parsed, but never run while the user is typing.
        while parser.at + 1 < parser.tokens.len() && !stop.cancelled() {
            let first = parser.at;
            let (result, k, print) = match &mut pass {
                Pass::Entry(checked) => (
                    checked.check_entry(parser, crate::discovery::editor),
                    checked.kernel(),
                    None,
                ),
                Pass::Import(name, k, decls) => {
                    let decl = decls.next().expect("one record per checked declaration");
                    parser.at = decl.end;
                    parser.members = decl.members;
                    parser.method_family = decl.method_family;
                    parser.inferred = decl.inferred;
                    (Ok(String::new()), *k, Some((*name, decl.print_scope)))
                }
            };
            let next = parser.at;
            let head = first + usize::from(parser.tokens[first].is_contextual_keyword());
            let tag = parser.tokens[head].text.clone();
            let named = !matches!(
                tag.as_str(),
                "%instance"
                    | "%covers"
                    | "%apply"
                    | "%freeze"
                    | "%worlds"
                    | "%terminates"
                    | "%mode"
                    | "%query"
                    | "%check"
                    | "%norm"
                    | "%use"
            );
            let name = head + usize::from(tag.starts_with('%'));
            let mut vars = HashMap::<String, usize>::new();
            if named && name < next && !parser.tokens[name].is_virtual() {
                let s = parser.tokens[name].text.clone();
                parser.tokens[name].local = Some(name);
                if result.is_ok() {
                    if tag != "%rule" {
                        globals.insert(s, name);
                    }
                    doc.globals.insert(name);
                }
            }
            if let Some(id) = parser.method_family {
                if let (Some(class), Some(fields)) = (k.spelling(id), k.class_methods(id)) {
                    let methods = Rc::new(Methods {
                        module: class
                            .split_once("::")
                            .filter(|(name, _)| Some(*name) != module)
                            .map(|(m, _)| m.to_owned()),
                        names: fields.iter().map(|(name, _)| name.clone()).collect(),
                    });
                    for &(site, _, _) in &parser.members {
                        let t = &mut parser.tokens[site];
                        if result.is_err() && !methods.names.contains(&t.text) {
                            doc.labels.insert(site);
                        } else if methods.module.is_none() {
                            t.local = globals.get(&t.text).copied();
                        }
                        doc.method_families.insert(site, methods.clone());
                    }
                }
            }
            if result.is_ok() && matches!(tag.as_str(), "%data" | "%class") {
                for (site, _, _) in &parser.members {
                    let t = &mut parser.tokens[*site];
                    t.local = Some(*site);
                    globals.insert(t.text.clone(), *site);
                    doc.globals.insert(*site);
                }
            }
            if result.is_ok() && (tag == "%rule" || tag == "%query") {
                search_ranges.push((first, next));
                if tag == "%rule" {
                    // A rule label and its concluding predicate are different
                    // names. All clauses of a predicate share the first head.
                    let head = (first + 2..next)
                        .rev()
                        .find(|&i| matches!(parser.tokens[i].text.as_str(), ":" | "->" | "-o"))
                        .unwrap_or(first)
                        + 1;
                    if let Some(id) = (head..next).find(|&i| ident(&parser.tokens[i].text)) {
                        let pred = parser.tokens[id].text.clone();
                        let first = *predicates.entry(pred).or_insert(id);
                        doc.globals.insert(first);
                    }
                }
            }
            for i in first..next {
                // A mode label is not a reference, even if it also names
                // a declaration in an open module.
                if matches!(tag.as_str(), "%mode" | "%covers") && i > name {
                    if matches!(parser.tokens[i - 1].text.as_str(), "+" | "-" | "*") {
                        doc.labels.insert(i);
                    }
                    continue;
                }
                if parser.tokens[i].is_contextual_keyword()
                    || doc.method_families.contains_key(&i)
                    || (tag == "%terminates" && (i == first || parser.tokens[i - 1].text != "("))
                {
                    continue;
                }
                let t = &mut parser.tokens[i];
                if !t.is_virtual() && t.local.is_none() {
                    if matches!(tag.as_str(), "%query" | "%rule") && variable(&t.text) {
                        let j = vars.get(&t.text).copied().unwrap_or(i);
                        vars.insert(t.text.clone(), j);
                        t.local = Some(j);
                    } else if ident(&t.text) {
                        t.local = globals.get(&t.text).copied();
                    }
                }
            }
            let report = match result {
                Err(e) => {
                    let mut i = next;
                    // Class lowering points back to the header or the
                    // offending member, including failures after parsing.
                    let block = matches!(tag.as_str(), "%class" | "%instance");
                    let anchored =
                        block && (next == name || parser.members.iter().any(|m| m.0 == next));
                    if e.starts_with("unknown LF name") && !anchored {
                        i = next.saturating_sub(1);
                    } else if e.starts_with("duplicate LF name") && !anchored {
                        i = name;
                    } else if !anchored
                        && !e.starts_with("expected '")
                        && !e.starts_with("expected name")
                        && !e.starts_with("expected a local name")
                        && !e.starts_with("expected end of")
                        && !e.starts_with("unexpected explicit")
                    {
                        i = next.saturating_sub(1);
                        if block && parser.tokens[i].ends_declaration() {
                            i = name;
                        } else if parser.tokens[i].text == "." {
                            i = i.saturating_sub(1);
                        }
                        if let Some(word) = e
                            .strip_prefix("binder ")
                            .and_then(|s| s.split_whitespace().next())
                        {
                            for j in first..next {
                                if parser.tokens[j].local == Some(j)
                                    && parser.tokens[j].text == word
                                {
                                    i = j;
                                }
                            }
                        }
                    }
                    let cascade = e
                        .strip_prefix("unknown LF name ")
                        .is_some_and(|s| rejected.contains(s));
                    if named
                        && name < next
                        && ident(&parser.tokens[name].text)
                        && !globals.contains_key(&parser.tokens[name].text)
                    {
                        rejected.insert(parser.tokens[name].text.clone());
                    }
                    let exhausted = e.contains("step budget exhausted");
                    if failures.is_empty()
                        && e == "unknown LF name _"
                        && i >= first + 4
                        && i + 1 < parser.tokens.len()
                        && parser.tokens[head + 1].text == ":"
                        && parser.tokens[first..i].iter().any(|t| t.text == "=")
                        && ident(&parser.tokens[head].text)
                    {
                        doc.hole = Some((first, i));
                        failures.push((
                            i,
                            format!(
                                "Missing body of {}. Request a code action to try term search.",
                                tag
                            ),
                        ));
                    } else if !cascade {
                        failures.push((i, e));
                    }
                    if exhausted || failures.len() >= 64 {
                        break;
                    }
                    parser.recover(first);
                    continue;
                }
                Ok(r) => r,
            };
            if !named {
                continue;
            }
            let owner = (first, next - 1);
            for (first, name, last, inferred) in
                std::iter::once((first, name, next - 1, &parser.inferred)).chain(
                    parser
                        .members
                        .iter()
                        .map(|(start, end, params)| (*start, *start, *end, params)),
                )
            {
                let token = &parser.tokens[name];
                // A type may contain its own let equations. Stop only at
                // the outer binding, or at the signature's layout boundary.
                let mut depth = 0;
                let stop = (name + 1..last)
                    .find(|&j| {
                        let t = &parser.tokens[j];
                        if t.starts_locals() {
                            depth += 1;
                        } else if t.ends_locals() {
                            depth -= 1;
                        }
                        depth == 0
                            && (t.ends_declaration()
                                || t.text == "="
                                || (first != name
                                    && matches!(tag.as_str(), "%data" | "%class")
                                    && t.text == "where"))
                    })
                    .unwrap_or(last);
                let (prefix, domains) = k.inferred_prefix_in(
                    print,
                    inferred
                        .iter()
                        .map(|&(site, ty)| (parser.tokens[site].text.as_str(), ty)),
                    64,
                );
                let mut parameters = Vec::new();
                for (&(site, _), dom) in inferred.iter().zip(domains) {
                    let label = &parser.tokens[site].text;
                    parameters.push((site, format!("{label} : {dom} (inferred, quantity 0)")));
                }
                let detail = if tag == "%class" && first != name {
                    let carrier = &parser.tokens[name + 1].text;
                    parameters.push((name + 1, format!("{carrier} : type")));
                    format!("%class {} {carrier}", token.text)
                } else if !prefix.is_empty() {
                    let body = signature_body(&parser.tokens, name + 2, stop);
                    let rhs = signature_text(doc.source(), &parser.tokens, body, stop)
                        .split_whitespace()
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("{} : {}{}", token.text, prefix, rhs)
                } else if stop == name + 1 {
                    let full;
                    let name = if let Some(module) = module {
                        full = format!("{module}::{}", token.text);
                        &full
                    } else {
                        &token.text
                    };
                    match k.lookup(name) {
                        Ok(id) => format!(
                            "{} : {}",
                            token.text,
                            k.pretty_in(print, k.constant_type(id), &mut Vec::new(), 64)
                        ),
                        Err(_) => token.text.clone(),
                    }
                } else {
                    signature_text(doc.source(), &parser.tokens, name, stop)
                        .split_whitespace()
                        .collect::<Vec<_>>()
                        .join(" ")
                };
                let suggested = if tag == "%synth" || tag == "%find" {
                    report.split_once(" = ").map(|(_, v)| v.to_string())
                } else {
                    None
                };
                doc.decls.push(Decl {
                    kind: match tag.as_str() {
                        "%class" if first == name => DeclKind::Method,
                        "%class" => DeclKind::Class,
                        _ => DeclKind::Function,
                    },
                    owner,
                    prefix,
                    parameters,
                    name,
                    first,
                    last,
                    signature_end: stop,
                    detail,
                    suggested,
                });
            }
        }
        for (first, next) in search_ranges {
            for t in &mut parser.tokens[first..next] {
                if !t.is_virtual()
                    && !t.is_contextual_keyword()
                    && t.local.is_none()
                    && ident(&t.text)
                    && t.text != "_"
                {
                    t.local = predicates
                        .get(&t.text)
                        .or_else(|| globals.get(&t.text))
                        .copied();
                }
            }
        }
        doc.tokens = std::mem::take(&mut parser.tokens);
        for (i, msg) in failures {
            doc.problem(doc.tokens[i].start, doc.end(i), &msg);
        }
        doc
    }
}

impl Document {
    pub fn symbols(&self) -> String {
        let mut items = Vec::new();
        for d in &self.decls {
            let name = &self.tokens[d.name].text;
            items.push(format!(
                r#"{{"name":{},"detail":{},"kind":{},"range":{},"selectionRange":{}}}"#,
                quote(name),
                quote(&d.detail),
                d.kind as u8,
                self.range(self.tokens[d.first].start, self.end(d.last)),
                self.token_range(d.name)
            ));
        }
        format!("[{}]", items.join(","))
    }
    pub fn hover(&self, msg: &Json, p: usize) -> Option<String> {
        let at = self.at(msg, p)?;
        if self.labels.contains(&at) {
            return None;
        }
        let t = &self.tokens[at];
        let detail = if let Some(i) = t.local {
            if let Some(d) = self.decls.iter().find(|x| x.name == i) {
                if let Some(body) = &d.suggested {
                    format!("{} = {}", d.detail, body)
                } else {
                    d.detail.clone()
                }
            } else if let Some((_, detail)) = self
                .decls
                .iter()
                .flat_map(|d| &d.parameters)
                .find(|(site, _)| *site == i)
            {
                detail.clone()
            } else {
                format!("{} (bound on line {})", t.text, self.tokens[i].line)
            }
        } else {
            match t.text.as_str() {
                "nat" => "nat : type",
                "int" => "int : type",
                "of_nat" => "of_nat : nat ⊸ int",
                "int_add" | "int_mul" | "sub" => "int ⊸ int ⊸ int",
                "int_lt" | "int_ne" => "int -> int -> type",
                "type" => "Classifier of object types",
                "Π" => "Dependent product, as in Πx : nat. p x",
                "λ" => "Lambda abstraction, as in λx => x",
                "-o" => "Linear function type, as in A ⊸ B",
                "void" => "void : type",
                "top" => "top : type = not void",
                "bot" => "bot : type = not ()",
                "unit" => "unit : ()",
                "contradict" => "contradict : A ⊸ not A ⊸ R",
                "toTop" => "toTop : A ⊸ top",
                "runBot" => "runBot : bot ⊸ top ⊸ R",
                "add" | "mul" => {
                    return Some(format!(
                        r#"{{"contents":{}}}"#,
                        quote(&format!("{} : nat ⊸ nat ⊸ nat", t.text))
                    ))
                }
                "lt" | "ne" => "nat -> nat -> type",
                "not" => "Involutive refutation",
                "absurd" => "absurd : {0 r : type} -> void ⊸ r",
                "unpack" => "Use the witness and refutation of a negated product",
                "%contra" => "Derive or check a linear refutation map",
                "%norm" => "Check and normalize a term, displaying de Bruijn indices",
                "%synth" => "Search for a term and check it at the given type",
                "%query" => "Find a ground answer",
                "%rule" => "Introduce a search clause",
                "%covers" => "Check constructor input coverage in a frozen empty world",
                "%class" => "Declare methods for a type parameter",
                "%instance" => "Implement the methods of a class for a type",
                "%apply" => "Project a function when a value of this family is applied",
                "%freeze" => "Close LF families to new constructors and incoming dependencies",
                "%worlds" => "Check which blocks can extend each judgment's context",
                "%block" => "Declare a dependent block of local hypotheses",
                "%terminates" => "Check structural descent on one input or a lexicographic tuple",
                "%mode" => "Check inputs (+), outputs (-) and unrestricted (*) arguments",
                _ => return None,
            }
            .to_string()
        };
        Some(format!(
            r#"{{"contents":{{"kind":"plaintext","value":{}}},"range":{}}}"#,
            quote(&detail),
            self.token_range(at)
        ))
    }
    pub fn completion(&self, msg: &Json, p: usize) -> String {
        let pos = match byte(&self.text, &self.starts, msg, msg.key(p, "position")) {
            Some(i) => i,
            None if self.literate.is_some() => return "[]".into(),
            None => self.text.len(),
        };
        if !self.code_in(pos, pos) {
            return "[]".into();
        }
        // Only methods of this class can label an instance equation.
        // Even for a qualified class the labels are written unqualified.
        if let Some(methods) = self.at(msg, p).and_then(|i| self.method_families.get(&i)) {
            let labels = methods
                .names
                .iter()
                .map(|name| format!(r#"{{"label":{},"kind":2}}"#, quote(name)))
                .collect::<Vec<_>>();
            return format!("[{}]", labels.join(","));
        }
        let mut items = Vec::new();
        for d in &self.decls {
            let available = match d.kind {
                DeclKind::Method => d.owner.1,
                _ => d.last,
            };
            if self.end(available) <= pos {
                items.push(format!(
                    r#"{{"label":{},"kind":{},"detail":{}}}"#,
                    quote(&self.tokens[d.name].text),
                    d.kind.completion(),
                    quote(&d.detail)
                ));
            }
        }
        let mut aliases: Vec<_> = self.imports.keys().collect();
        aliases.sort();
        for name in aliases {
            items.push(format!(
                r#"{{"label":{},"kind":3,"detail":{}}}"#,
                quote(name),
                quote(&self.imports[name])
            ));
        }
        for name in [
            "nat",
            "int",
            "of_nat",
            "sub",
            "int_add",
            "int_mul",
            "int_lt",
            "int_ne",
            "void",
            "top",
            "bot",
            "()",
            "unit",
            "toTop",
            "runBot",
            "contradict",
            "type",
            "Π",
            "λ",
            "not",
            "absurd",
            "decide",
            "cut",
            "counter",
            "unpack",
            "fst",
            "snd",
            "inl",
            "inr",
            "cases",
            "add",
            "mul",
            "lt",
            "ne",
            "%use",
            "%contra",
            "%synth",
            "%check",
            "%norm",
            "%find",
            "%rule",
            "%mode",
            "%terminates",
            "%block",
            "%worlds",
            "%apply",
            "%freeze",
            "%covers",
            "%query",
            "%data",
            "%class",
            "%instance",
            "case",
            "of",
            "return",
            "let",
            "in",
            "where",
            "%import",
            "%open",
        ] {
            items.push(format!(r#"{{"label":{},"kind":14}}"#, quote(name)));
        }
        format!("[{}]", items.join(","))
    }
    pub fn actions(
        &self,
        uri: &str,
        msg: &Json,
        p: usize,
        versioned: bool,
        stop: &Interrupt,
    ) -> Option<String> {
        if stop.cancelled() {
            return None;
        }
        let Some((a, b)) = span(&self.text, &self.starts, msg, msg.key(p, "range")) else {
            return Some("[]".to_string());
        };
        if !self.code_in(a, b) {
            return Some("[]".into());
        }
        let mut items = Vec::new();
        let filter = msg.list(msg.path(p, &["context", "only"]));
        let allows = |kind: &str| match filter {
            Some(ks) => ks.iter().any(|&i| {
                msg.str(i).is_some_and(|prefix| {
                    kind == prefix || kind.starts_with(&format!("{}.", prefix))
                })
            }),
            None => true,
        };
        let mut previews = self.prefix.as_ref().map(|p| p.previews(stop));
        if allows("quickfix") {
            if let Some((first, hole)) = self.hole {
                let t = &self.tokens[hole];
                if t.start <= b && self.end(hole) >= a {
                    if let Some(fix) = self.fill(uri, first, hole, versioned, stop, &mut previews) {
                        items.push(fix);
                    }
                }
            }
        }
        if !allows("refactor.rewrite") {
            return (!stop.cancelled()).then(|| format!("[{}]", items.join(",")));
        }
        // Earlier marks stay usable after discarding a later candidate.
        // Visit in reverse, then put the answers back in source order.
        let begin = items.len();
        for d in self.decls.iter().rev() {
            if stop.cancelled() {
                return None;
            }
            let i = self.tokens[d.first].start;
            let j = self.end(d.last);
            if i > b || j < a {
                continue;
            }
            let name = &self.tokens[d.name].text;
            let Some(colon) = (d.name + 1..d.last).find(|&x| self.tokens[x].text == ":") else {
                continue;
            };
            let body = signature_body(&self.tokens, colon + 1, d.last);
            if let Some(term) = &d.suggested {
                let marker = if self.tokens[d.first].is_contextual_keyword() {
                    "public "
                } else {
                    ""
                };
                let edits = if self.literate.is_some()
                    && self.tokens[d.first].line != self.tokens[d.last].line
                {
                    // Keep every line of the signature in place. The type
                    // can span several Bird lines or separate code blocks.
                    let header = format!("{marker}{name} : {}", d.prefix);
                    vec![
                        (i, self.end(body - 1), header.trim_end().to_owned()),
                        (j, j, format!(" = {term}")),
                    ]
                } else {
                    let ty = signature_text(self.source(), &self.tokens, body, d.last);
                    vec![(i, j, format!("{marker}{name} : {}{ty} = {term}", d.prefix))]
                };
                if let Some(edits) = self.rewrite(&mut previews, d.owner, edits, stop) {
                    let change = self.workspace_edit(uri, &edits, versioned);
                    items.push(format!(
                        r#"{{"title":{},"kind":"refactor.rewrite","edit":{}}}"#,
                        quote(&format!("Insert checked definition of {}", name)),
                        change
                    ));
                }
            }
            if !d.prefix.is_empty() {
                let begin = self.tokens[colon + 1].start;
                let end_of_prefix = if body > colon + 1 {
                    self.end(body - 1)
                } else {
                    begin
                };
                let prefix = if end_of_prefix == begin {
                    d.prefix.clone()
                } else {
                    d.prefix.trim_end().to_string()
                };
                let mut insertions = vec![(begin, end_of_prefix, prefix)];
                if d.signature_end < d.last {
                    let vars = d
                        .parameters
                        .iter()
                        .map(|(site, _)| self.tokens[*site].text.as_str())
                        .collect::<Vec<_>>()
                        .join(" ");
                    // Equation arguments bind outside any lambda written
                    // on the right of a split definition.
                    let eq = d.signature_end;
                    if self.tokens[eq].ends_declaration() {
                        let at = self
                            .end(eq + 1 + usize::from(self.tokens[eq + 1].is_contextual_keyword()));
                        insertions.push((at, at, format!(" {vars}")));
                    } else if self.tokens[eq].text == "=" {
                        let at = self.tokens[eq + 1].start;
                        insertions.push((at, at, format!("{vars} => ")));
                    }
                }
                if let Some(edits) = self.rewrite(&mut previews, d.owner, insertions, stop) {
                    let change = self.workspace_edit(uri, &edits, versioned);
                    items.push(format!(
                        r#"{{"title":{},"kind":"refactor.rewrite","edit":{}}}"#,
                        quote(&format!("Make inferred parameters of {} explicit", name)),
                        change
                    ));
                }
            }
        }
        items[begin..].reverse();
        (!stop.cancelled()).then(|| format!("[{}]", items.join(",")))
    }

    // Recheck exactly the edits sent to the client. A multi-line
    // binder prefix in a literate file can contain non-code between
    // its tokens. Replace only written tokens in that case.
    fn rewrite(
        &self,
        previews: &mut Option<Previews<'_>>,
        owner: (usize, usize),
        changes: Vec<(usize, usize, String)>,
        stop: &Interrupt,
    ) -> Option<String> {
        let start = self.tokens[owner.0].start;
        let mut preview = self.source()[start..self.end(owner.1)].to_string();
        let mut edits = Vec::new();
        let mut replace = |a, b, text: &str| {
            preview.replace_range(a - start..b - start, text);
            edits.push(format!(
                r#"{{"range":{},"newText":{}}}"#,
                self.range(a, b),
                quote(text)
            ));
        };
        for (a, b, text) in changes.into_iter().rev() {
            if self.literate.is_some() && self.source()[a..b].contains('\n') {
                for t in self.tokens[owner.0..=owner.1].iter().rev() {
                    if a <= t.start && t.end <= b && !t.is_virtual() {
                        replace(t.start, t.end, if t.start == a { &text } else { "" });
                    }
                }
            } else {
                replace(a, b, &text);
            }
        }
        self.valid(previews, owner.0, &preview, stop)
            .then(|| edits.join(","))
    }

    fn valid(
        &self,
        previews: &mut Option<Previews<'_>>,
        first: usize,
        edit: &str,
        stop: &Interrupt,
    ) -> bool {
        if stop.cancelled() {
            return false;
        }
        if let Some(cursor) = previews {
            let indented;
            let input = if self.literate.is_some() {
                // Preserve the original layout column, including the
                // space that stands for a Bird marker.
                let t = &self.tokens[first];
                let pad = &self.source()[self.starts[t.line - 1]..t.start];
                indented = format!("{pad}{edit}");
                &indented
            } else {
                edit
            };
            let Ok(mut parser) = crate::discovery::parser(input) else {
                return false;
            };
            if let Some(ok) = cursor.at(first, &mut parser, |p, k| {
                p.decl(k).is_ok() && p.at + 1 == p.tokens.len()
            }) {
                return ok;
            }
        }
        // A superseded analysis may have taken the reusable prefix.
        // A declaration following an earlier error has no checked mark.
        let full = format!("{}{}", &self.source()[..self.tokens[first].start], edit);
        self.analyze("", full, stop).diagnostics == "[]"
    }
}

impl Document {
    fn document_change(&self, uri: &str, edits: &str) -> String {
        let version = self
            .version
            .map_or_else(|| "null".to_string(), |v| v.to_string());
        format!(
            r#"{{"textDocument":{{"uri":{},"version":{version}}},"edits":[{edits}]}}"#,
            quote(uri)
        )
    }
    fn workspace_edit(&self, uri: &str, edits: &str, versioned: bool) -> String {
        if versioned {
            format!(
                r#"{{"documentChanges":[{}]}}"#,
                self.document_change(uri, edits)
            )
        } else {
            format!(r#"{{"changes":{{{}:[{}]}}}}"#, quote(uri), edits)
        }
    }
    pub fn prepare(&self, j: &Json, p: usize) -> String {
        if let Some(i) = self.at(j, p) {
            if (self.tokens[i].local.is_some() || self.external(i).is_some())
                && self.diagnostics == "[]"
            {
                return self.token_range(i);
            }
        }
        "null".to_string()
    }
    pub fn rename(
        &self,
        uri: &str,
        j: &Json,
        p: usize,
        versioned: bool,
        stop: &Interrupt,
    ) -> Result<String, String> {
        if self.diagnostics != "[]" {
            return Err("Resolve diagnostics before renaming".to_string());
        }
        let target = self.target(j, p).ok_or("No binder here".to_string())?;
        let new = rename_name(j, p)?;
        let mut edits = Vec::new();
        let mut candidate = String::new();
        let mut last = 0;
        for (i, t) in self.tokens.iter().enumerate() {
            if t.local != Some(target) {
                continue;
            }
            candidate.push_str(&self.text[last..t.start]);
            candidate.push_str(new);
            last = self.end(i);
            edits.push(format!(
                r#"{{"range":{},"newText":{}}}"#,
                self.token_range(i),
                quote(new)
            ));
        }
        candidate.push_str(&self.text[last..]);
        let changed = self.analyze(uri, candidate, stop);
        // Rechecking alone misses successful typechecks after accidental
        // variable capture. Every reference must resolve to the same token.
        if changed.diagnostics != "[]"
            || self.tokens.len() != changed.tokens.len()
            || self
                .tokens
                .iter()
                .zip(changed.tokens.iter())
                .any(|(old, new)| !same_binding(old, new))
        {
            return Err("Rename would capture a name or change the checked program".to_string());
        }
        Ok(self.workspace_edit(uri, &edits.join(","), versioned))
    }
    pub fn highlights(&self, j: &Json, p: usize) -> String {
        let Some(at) = self.at(j, p) else {
            return "[]".to_string();
        };
        let target = self.tokens[at].local;
        let ext = self.external(at);
        let mut out = Vec::new();
        for (i, t) in self.tokens.iter().enumerate() {
            if target.is_some() && t.local == target || ext.is_some() && self.external(i) == ext {
                out.push(format!(
                    r#"{{"range":{},"kind":{}}}"#,
                    self.token_range(i),
                    if Some(i) == target { 3 } else { 2 }
                ));
            }
        }
        format!("[{}]", out.join(","))
    }
    pub fn workspace_symbols(&self, uri: &str, q: &str, items: &mut Vec<String>) {
        for d in &self.decls {
            let n = &self.tokens[d.name].text;
            if n.to_ascii_lowercase().contains(q) {
                items.push(format!(
                    r#"{{"name":{},"kind":{},"location":{{"uri":{},"range":{}}}}}"#,
                    quote(n),
                    d.kind as u8,
                    quote(uri),
                    self.token_range(d.name)
                ));
            }
        }
    }
    pub fn folding(&self) -> String {
        let mut items = Vec::new();
        for d in &self.decls {
            let start = self.tokens[d.first].line - 1;
            let end = self.tokens[d.last].line - 1;
            if start < end {
                items.push(format!(r#"{{"startLine":{},"endLine":{}}}"#, start, end));
            }
        }
        format!("[{}]", items.join(","))
    }
    pub fn semantic(&self, j: &Json, p: usize) -> String {
        let r = j.key(p, "range");
        let (start, end) = span(&self.text, &self.starts, j, r).unwrap_or((0, self.text.len()));
        let mut fields = Vec::new();
        let mut last_line = 0;
        let mut last_col = 0;
        let mut cursor = 0;
        let mut col = 0;
        let mut line = 0;
        for (i, t) in self.tokens.iter().enumerate() {
            if t.start >= end {
                break;
            }
            if t.start < start || t.start == t.end {
                continue;
            }
            if t.line - 1 != line {
                line = t.line - 1;
                cursor = self.starts[line];
                col = 0;
            }
            col += units(&self.text[cursor..t.start]);
            let s = t.text.as_str();
            let kind = if self.labels.contains(&i) {
                2
            } else if s.starts_with('%') && s.len() > 1 {
                8
            } else if s.starts_with('"') {
                6
            } else if s.as_bytes()[0].is_ascii_digit() {
                5
            } else if matches!(
                s,
                "type" | "nat" | "int" | "void" | "top" | "bot" | "lt" | "ne"
            ) {
                1
            } else if t.is_contextual_keyword()
                || matches!(
                    s,
                    "Π" | "λ"
                        | "not"
                        | "decide"
                        | "fst"
                        | "snd"
                        | "cut"
                        | "counter"
                        | "unpack"
                        | "case"
                        | "cases"
                        | "let"
                        | "in"
                        | "where"
                        | "all"
                )
            {
                0
            } else if s == "_"
                || (variable(s) && t.local.is_some_and(|i| !self.globals.contains(&i)))
            {
                3
            } else if let Some(id) = t.local {
                if self.globals.contains(&id) {
                    4
                } else {
                    2
                }
            } else if ident(s) || self.imports.contains_key(s) {
                4
            } else {
                7
            };
            let delta = if line == last_line {
                col - last_col
            } else {
                col
            };
            // A normalized token may differ in width from the written
            // operator. Both its length and the next delta use source units.
            let len = units(&self.text[t.start..t.end]);
            fields.push(format!(
                "{},{},{},{},{}",
                line - last_line,
                delta,
                len,
                kind,
                usize::from(t.local == Some(i))
            ));
            last_line = line;
            last_col = col;
            cursor = self.end(i);
            col += len;
        }
        format!(r#"{{"data":[{}]}}"#, fields.join(","))
    }
}

impl Document {
    // Keep '_' illegal in the trusted kernel. Try a separate synthesis
    // document and replay the resulting surface term at the original site.
    fn fill(
        &self,
        uri: &str,
        first: usize,
        hole: usize,
        versioned: bool,
        stop: &Interrupt,
        previews: &mut Option<Previews<'_>>,
    ) -> Option<String> {
        let result = crate::discovery::suggestions(
            self.source(),
            first,
            hole,
            self.modules()?,
            stop,
            previews.as_mut(),
        )
        .ok()??;
        let mut edits = Vec::new();
        let mut edited = String::new();
        let mut start = self.tokens[first].start;
        for (i, term) in result.terms {
            let replacement = if term.contains(' ') && self.tokens[i - 1].text != "=" {
                format!("({})", term)
            } else {
                term
            };
            edited.push_str(&self.source()[start..self.tokens[i].start]);
            edited.push_str(&replacement);
            start = self.end(i);
            edits.push(format!(
                r#"{{"range":{},"newText":{}}}"#,
                self.token_range(i),
                quote(&replacement)
            ));
        }
        edited.push_str(&self.source()[start..result.end]);
        if !self.valid(previews, first, &edited, stop) {
            return None;
        }
        let edit = edits.join(",");
        let title = if edits.len() == 1 {
            format!("Fill {} with a checked term", self.tokens[first].text)
        } else {
            format!(
                "Fill all {} holes in {}",
                edits.len(),
                self.tokens[first].text
            )
        };
        Some(format!(
            r#"{{"title":{},"kind":"quickfix","isPreferred":true,"edit":{}}}"#,
            quote(&title),
            self.workspace_edit(uri, &edit, versioned)
        ))
    }

    // Only change whitespace between tokens on one line. Retain the
    // author's grouping of clauses, comments, and multiline declarations.
    pub fn format(&self, msg: &Json, p: usize) -> String {
        let r = msg.key(p, "range");
        let (start, end) = if r == 0 {
            (0, self.text.len())
        } else if let Some(region) = span(&self.text, &self.starts, msg, r) {
            region
        } else {
            return "[]".to_string();
        };
        let mut edits = Vec::new();
        let mut preview = String::new();
        let mut last = 0;
        for i in 1..self.tokens.len() {
            let l = &self.tokens[i - 1];
            let r = &self.tokens[i];
            if l.line != r.line || l.is_virtual() || r.is_virtual() || r.text.is_empty() {
                continue;
            }
            let a = self.end(i - 1);
            let b = r.start;
            if a < start || b > end {
                continue;
            }
            let gap = &self.text[a..b];
            if !gap.trim().is_empty() {
                continue;
            }
            let space = if matches!(l.text.as_str(), "(" | "[" | "{")
                || matches!(r.text.as_str(), ")" | "]" | "}" | "," | ".")
                || (matches!(l.text.as_str(), "Π" | "λ") && gap.is_empty())
                || (l.text == "-"
                    && i >= 2
                    && matches!(self.tokens[i - 2].text.as_str(), "(" | "[" | ","))
            {
                ""
            } else {
                " "
            };
            if gap == space {
                continue;
            }
            preview.push_str(&self.source()[last..a]);
            preview.push_str(space);
            last = b;
            edits.push(format!(
                r#"{{"range":{},"newText":{}}}"#,
                self.range(a, b),
                quote(space)
            ));
        }
        if edits.is_empty() {
            return "[]".to_string();
        }
        preview.push_str(&self.source()[last..]);
        let Ok(relexed) = Parser::new(&preview) else {
            return "[]".to_string();
        };
        if self.tokens.len() != relexed.tokens.len()
            || self
                .tokens
                .iter()
                .zip(relexed.tokens.iter())
                .any(|(a, b)| !a.same_syntax(b))
        {
            return "[]".to_string();
        }
        format!("[{}]", edits.join(","))
    }
}

#[cfg(all(test, feature = "bench"))]
#[path = "../tests/bench/bench_previews.rs"]
mod bench_previews;

#[test]
fn only_changed_continuations_reopen_fills() {
    let stop = Interrupt::default();
    let uri = "main.no";
    let source = "seed : nat\n%synth first : nat\nalias : nat = first";
    let check = |analysis: Analysis| analysis.resolve(uri, |_| Ok(None), &stop, None);
    let mut original = check(Analysis::new(uri, source.into(), 1));
    assert_eq!(original.diagnostics, "[]");

    let mut moved = Analysis::new(uri, format!("# comment\n{source}"), 2);
    moved.resume(&mut original, &HashMap::new());
    assert!(moved
        .doc
        .prefix
        .as_ref()
        .unwrap()
        .kernel()
        .declared("alias"));
    let mut resumed = check(moved);
    assert_eq!(resumed.diagnostics, "[]");

    let mut extended = Analysis::new(uri, format!("{source}\n%check alias : nat"), 3);
    extended.resume(&mut resumed, &HashMap::new());
    let k = extended.doc.prefix.as_ref().unwrap().kernel();
    assert!(k.declared("seed"));
    assert!(!k.declared("first") && !k.declared("alias"));
    assert_eq!(check(extended).diagnostics, "[]");
}
