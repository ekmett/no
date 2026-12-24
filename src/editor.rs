//! One immutable editor snapshot. Byte offsets stay internal to the lexer.
//! LSP uses zero-based UTF-16 positions, even for non-BMP text in strings.
use crate::json::{quote, Json};
use crate::lf::Kernel;
use crate::lf_parse::{ident, Parser, Token};
use std::collections::HashMap;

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

struct Decl {
    name: usize,
    first: usize,
    last: usize,
    detail: String,
    suggested: Option<String>,
}
pub struct Document {
    pub version: i32,
    text: String,
    starts: Vec<usize>,
    tokens: Vec<Token>,
    decls: Vec<Decl>,
    pub diagnostics: String,
}

impl Document {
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
        let t = &self.tokens[i];
        t.start + t.text.len()
    }
    fn token_range(&self, i: usize) -> String {
        self.range(self.tokens[i].start, self.end(i))
    }
    fn problem(&mut self, start: usize, end: usize, message: &str) {
        self.diagnostics = format!(
            r#"[{{"range":{},"severity":1,"source":"clank","message":{}}}]"#,
            self.range(start, end),
            quote(message)
        );
    }
    fn at(&self, msg: &Json, params: usize) -> Option<usize> {
        let i = byte(&self.text, &self.starts, msg, msg.key(params, "position"))?;
        let j = self
            .tokens
            .partition_point(|t| t.start <= i)
            .checked_sub(1)?;
        if i <= self.end(j) {
            Some(j)
        } else {
            None
        }
    }
    fn target(&self, msg: &Json, params: usize) -> Option<usize> {
        self.tokens[self.at(msg, params)?].local
    }

    pub fn apply(&self, msg: &Json, changes: usize) -> Option<String> {
        let mut text = self.text.clone();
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

    pub fn analyze(text: String, version: i32) -> Self {
        let mut doc = Self {
            starts: offsets(&text),
            text,
            version,
            tokens: Vec::new(),
            decls: Vec::new(),
            diagnostics: "[]".to_string(),
        };
        let mut parser = match Parser::new(&doc.text) {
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
                doc.problem(a, b, &e);
                return doc;
            }
        };
        let mut k = Kernel::new(1_000_000);
        let mut globals = HashMap::<String, usize>::new();
        let mut failure = None;
        // Declaration checking includes %synth and %find. Relational queries
        // are parsed, but never run while the user is typing.
        while parser.at + 1 < parser.tokens.len() {
            let first = parser.at;
            let result = parser.decl(&mut k);
            let next = parser.at;
            let tag = parser.tokens[first].text.clone();
            let named = tag != "%query" && tag != "%check";
            let name = if tag.starts_with('%') {
                first + 1
            } else {
                first
            };
            let mut vars = HashMap::<String, usize>::new();
            if named && name < next {
                let s = parser.tokens[name].text.clone();
                parser.tokens[name].local = Some(name);
                if result.is_ok() {
                    globals.insert(s, name);
                }
            }
            for i in first..next {
                let t = &mut parser.tokens[i];
                if t.local.is_none() {
                    if t.text.starts_with('?') {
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
                    if e.starts_with("unknown LF name") {
                        i = next.saturating_sub(1);
                    } else if e.starts_with("duplicate LF name") {
                        i = name;
                    } else if !e.starts_with("expected '") && !e.starts_with("expected name") {
                        i = next.saturating_sub(1);
                        if parser.tokens[i].text == "." {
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
                    failure = Some((i, e));
                    break;
                }
                Ok(r) => r,
            };
            if !named {
                continue;
            }
            let last = next - 1;
            let token = &parser.tokens[name];
            let stop = (name + 1..last)
                .find(|&j| parser.tokens[j].text == "=")
                .unwrap_or(last);
            let detail = if stop == name + 1 {
                match k.lookup(&token.text) {
                    Ok(id) => format!("{} : {}", token.text, k.render(k.constant_type(id), 16)),
                    Err(_) => token.text.clone(),
                }
            } else {
                doc.text[token.start..parser.tokens[stop].start]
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
                name,
                first,
                last,
                detail,
                suggested,
            });
        }
        doc.tokens = parser.tokens;
        if let Some((i, msg)) = failure {
            doc.problem(doc.tokens[i].start, doc.end(i), &msg);
        }
        doc
    }
    pub fn symbols(&self) -> String {
        let mut items = Vec::new();
        for d in &self.decls {
            let name = &self.tokens[d.name].text;
            items.push(format!(
                r#"{{"name":{},"detail":{},"kind":12,"range":{},"selectionRange":{}}}"#,
                quote(name),
                quote(&d.detail),
                self.range(self.tokens[d.first].start, self.end(d.last)),
                self.token_range(d.name)
            ));
        }
        format!("[{}]", items.join(","))
    }
    pub fn hover(&self, msg: &Json, p: usize) -> Option<String> {
        let at = self.at(msg, p)?;
        let t = &self.tokens[at];
        let detail = if let Some(i) = t.local {
            if let Some(d) = self.decls.iter().find(|x| x.name == i) {
                if let Some(body) = &d.suggested {
                    format!("{} = {}", d.detail, body)
                } else {
                    d.detail.clone()
                }
            } else {
                format!("{} (bound on line {})", t.text, self.tokens[i].line)
            }
        } else {
            match t.text.as_str() {
                "Nat" => "Nat : type",
                "type" => "Classifier of object types",
                "Void" => "Void : type",
                "add" | "mul" => {
                    return Some(format!(
                        r#"{{"contents":{}}}"#,
                        quote(&format!("{} : Nat -o Nat -o Nat", t.text))
                    ))
                }
                "LT" | "NE" => "Nat -> Nat -> type",
                "Not" => "Involutive refutation",
                "%synth" => "Search for a term and check it at the given type",
                "%query" => "Find a ground answer",
                "%rule" => "Introduce a search clause",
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
    pub fn locations(&self, uri: &str, msg: &Json, p: usize, refs: bool) -> String {
        let Some(target) = self.target(msg, p) else {
            return if refs {
                "[]".to_string()
            } else {
                "null".to_string()
            };
        };
        let include = msg.yes(msg.path(p, &["context", "includeDeclaration"]));
        let mut items = Vec::new();
        for (i, t) in self.tokens.iter().enumerate() {
            if if refs {
                t.local == Some(target) && (i != target || include)
            } else {
                i == target
            } {
                items.push(format!(
                    r#"{{"uri":{},"range":{}}}"#,
                    quote(uri),
                    self.token_range(i)
                ));
            }
        }
        format!("[{}]", items.join(","))
    }
    pub fn completion(&self, msg: &Json, p: usize) -> String {
        let pos =
            byte(&self.text, &self.starts, msg, msg.key(p, "position")).unwrap_or(self.text.len());
        let mut items = Vec::new();
        for d in &self.decls {
            if self.end(d.last) <= pos {
                items.push(format!(
                    r#"{{"label":{},"kind":3,"detail":{}}}"#,
                    quote(&self.tokens[d.name].text),
                    quote(&d.detail)
                ));
            }
        }
        for name in [
            "Nat", "Void", "type", "pi", "fn", "Not", "decide", "cut", "counter", "fst", "snd",
            "add", "mul", "LT", "NE", "%synth", "%check", "%find", "%rule", "%query",
        ] {
            items.push(format!(r#"{{"label":{},"kind":14}}"#, quote(name)));
        }
        format!("[{}]", items.join(","))
    }
    pub fn actions(&self, uri: &str, msg: &Json, p: usize) -> String {
        let Some((a, b)) = span(&self.text, &self.starts, msg, msg.key(p, "range")) else {
            return "[]".to_string();
        };
        let mut items = Vec::new();
        for d in &self.decls {
            let Some(term) = &d.suggested else { continue };
            let i = self.tokens[d.first].start;
            let j = self.end(d.last);
            if i > b || j < a {
                continue;
            }
            let name = &self.tokens[d.name].text;
            let Some(colon) = (d.name + 1..d.last).find(|&x| self.tokens[x].text == ":") else {
                continue;
            };
            let ty = &self.text[self.tokens[colon].start..self.tokens[d.last].start];
            let replacement = format!("{} {} = {}.", name, ty, term);
            // Reject pretty-printing or capture mistakes before offering an edit.
            let candidate = format!("{}{}", &self.text[..i], replacement);
            if Self::analyze(candidate, self.version).diagnostics != "[]" {
                continue;
            }
            let edit = format!(
                r#"{{"range":{},"newText":{}}}"#,
                self.range(i, j),
                quote(&replacement)
            );
            let change = format!(
                r#"{{"textDocument":{{"uri":{},"version":{}}},"edits":[{}]}}"#,
                quote(uri),
                self.version,
                edit
            );
            items.push(format!(
                r#"{{"title":{},"kind":"refactor.rewrite","edit":{{"documentChanges":[{}]}}}}"#,
                quote(&format!("Insert checked definition of {}", name)),
                change
            ));
        }
        format!("[{}]", items.join(","))
    }
}
