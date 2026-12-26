//! Stdio server with ordered analysis of open buffers and their
//! file-backed import closures. Never run a query on the protocol stream.
mod imports;
use crate::editor::{Analysis, Change, Document};
use crate::file_uri::path;
use crate::json::{quote, Json};
use crate::lf::Interrupt;
use std::collections::{HashMap, HashSet};
use std::io::{BufRead, Write};
use std::sync::{mpsc, Arc, Mutex};

const CAPABILITIES: &str = r#"{"capabilities":{"positionEncoding":"utf-16","textDocumentSync":{"openClose":true,"change":2,"save":true},"hoverProvider":true,"definitionProvider":true,"renameProvider":{"prepareProvider":true,"workDoneProgress":true},"documentHighlightProvider":true,"foldingRangeProvider":true,"workspaceSymbolProvider":{"workDoneProgress":true},"semanticTokensProvider":{"legend":{"tokenTypes":["keyword","type","parameter","variable","function","number","string","operator","macro"],"tokenModifiers":["declaration"]},"full":true,"range":true},"referencesProvider":true,"completionProvider":{"triggerCharacters":["%"]},"documentSymbolProvider":true,"documentFormattingProvider":true,"documentRangeFormattingProvider":true,"codeActionProvider":{"workDoneProgress":true,"codeActionKinds":["quickfix","refactor.rewrite"]}},"serverInfo":{"name":"no","version":"0.1.0"}}"#;

fn read(reader: &mut impl BufRead) -> Result<Option<String>, String> {
    let mut length = None;
    let mut total = 0;
    loop {
        let mut line = String::new();
        let n = reader
            .read_line(&mut line)
            .map_err(|_| "LSP header read failed".to_string())?;
        if n == 0 && total == 0 {
            return Ok(None);
        }
        total += n;
        if n == 0 || total > 16384 {
            return Err("invalid LSP headers".to_string());
        }
        if line == "\r\n" || line == "\n" {
            break;
        }
        let (name, value) = line
            .split_once(':')
            .ok_or("invalid LSP header".to_string())?;
        if name.eq_ignore_ascii_case("Content-Length") {
            if length.is_some() {
                return Err("duplicate LSP length".to_string());
            }
            length = value.trim().parse::<usize>().ok();
        }
    }
    let n = length.ok_or("missing LSP length".to_string())?;
    if n > 16 * 1024 * 1024 {
        return Err("LSP message exceeds 16 MiB".to_string());
    }
    let mut buf = vec![0; n];
    reader
        .read_exact(&mut buf)
        .map_err(|_| "incomplete LSP message".to_string())?;
    Ok(Some(String::from_utf8(buf).unwrap_or_default()))
}
fn send(body: &str) -> Result<(), String> {
    let mut stdout = std::io::stdout().lock();
    let header = format!("Content-Length: {}\r\n\r\n", body.len());
    stdout
        .write_all(header.as_bytes())
        .and_then(|_| stdout.write_all(body.as_bytes()))
        .and_then(|_| stdout.flush())
        .map_err(|_| "LSP response failed".to_string())
}
type Response = Result<String, (i32, String)>;
fn reply(id: &str, result: Response) -> String {
    let field = match result {
        Ok(value) => format!(r#""result":{value}"#),
        Err((code, message)) => {
            format!(r#""error":{{"code":{code},"message":{}}}"#, quote(&message))
        }
    };
    format!(r#"{{"jsonrpc":"2.0","id":{id},{field}}}"#)
}
fn progress(token: &str, value: &str) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","method":"$/progress","params":{{"token":{token},"value":{value}}}}}"#
    )
}

struct Request {
    input: Json,
    id: String,
    versioned_edits: bool,
    stop: Interrupt,
}
enum Job {
    Send(String),
    Update {
        uri: String,
        version: i32,
        text: Option<String>,
        stop: Interrupt,
    },
    Refresh(Interrupt),
    Request(Request),
}

// Retiring an id and cancelling it are serialized. An input that arrives
// after retirement can neither retract the result nor poison a reused id.
#[derive(Default)]
struct Pending {
    requests: HashMap<String, (Interrupt, Option<i32>)>,
    analysis: Interrupt,
}
impl Pending {
    fn request(&mut self, id: &str) -> Option<Interrupt> {
        if self.requests.contains_key(id) {
            return None;
        }
        let stop = Interrupt::default();
        self.requests.insert(id.to_string(), (stop.clone(), None));
        Some(stop)
    }
    fn cancel(&mut self, id: &str) {
        if let Some((stop, reason)) = self.requests.get_mut(id) {
            stop.cancel();
            *reason = Some(-32800);
        }
    }
    fn change(&mut self) -> Interrupt {
        // All answers are relative to one snapshot of the open workspace,
        // including imports and cross-buffer binding identities.
        self.analysis.cancel();
        self.analysis = Interrupt::default();
        for (stop, reason) in self.requests.values_mut() {
            stop.cancel();
            reason.get_or_insert(-32801);
        }
        self.analysis.clone()
    }
    fn finish(&mut self, id: &str, result: Response) -> Response {
        match self.requests.remove(id).unwrap().1 {
            Some(-32800) => Err((-32800, "Request cancelled".into())),
            Some(_) => Err((-32801, "Workspace changed".into())),
            None => result,
        }
    }
}

#[derive(Default)]
struct Client {
    initialized: bool,
    versioned_edits: bool,
    shutdown: bool,
    buffers: HashMap<String, (i32, String)>,
    pending: Arc<Mutex<Pending>>,
}

impl Client {
    // Apply edits here, even while the checker is busy. A later UTF-16
    // range is relative to every accepted edit, not the last checked one.
    fn edit(&mut self, method: &str, j: &Json, p: usize) -> Option<Job> {
        let td = j.key(p, "textDocument");
        let uri = j.field(td, "uri")?.to_string();
        let (version, text) = if method == "textDocument/didClose" {
            (self.buffers.remove(&uri)?.0, None)
        } else {
            let version = j.int(j.key(td, "version"))?;
            let text = if method == "textDocument/didOpen" {
                j.field(td, "text")?.to_string()
            } else {
                let (old, prior) = self.buffers.get(&uri)?;
                if version <= *old {
                    return None;
                }
                let Some(text) = Document::apply(prior.clone(), j, j.key(p, "contentChanges"))
                else {
                    return Some(Job::Send(
                        r#"{"jsonrpc":"2.0","method":"window/logMessage","params":{"type":2,"message":"Ignored invalid No edit range. Send full document contents to resynchronize."}}"#.into()));
                };
                text
            };
            self.buffers.insert(uri.clone(), (version, text.clone()));
            (version, Some(text))
        };
        let stop = self.pending.lock().unwrap().change();
        Some(Job::Update {
            uri,
            version,
            text,
            stop,
        })
    }

    // Notifications are invalidations only. In particular, a save cannot
    // replace an editor-owned version with event text or filesystem data.
    fn refresh(&self) -> Job {
        Job::Refresh(self.pending.lock().unwrap().change())
    }

    fn watched(&self, msg: &Json, params: usize) -> Option<Job> {
        let changes = msg.list(msg.key(params, "changes"))?;
        let open: HashSet<_> = self.buffers.keys().filter_map(|uri| path(uri)).collect();
        let dirs: HashSet<_> = open.iter().filter_map(|p| p.parent()).collect();
        // An event can announce a previously missing or alternative
        // extension. Its path never authorizes a new filesystem read.
        for &change in changes {
            if !matches!(msg.int(msg.key(change, "type")), Some(1..=3)) {
                continue;
            }
            let Some(file) = msg.field(change, "uri").and_then(path) else {
                continue;
            };
            if matches!(
                file.extension().and_then(|e| e.to_str()),
                Some("no" | "lno")
            ) && !open.contains(&file)
                && file.parent().is_some_and(|p| dirs.contains(p))
            {
                return Some(self.refresh());
            }
        }
        None
    }

    fn accept(&mut self, msg: Json) -> Option<Job> {
        let r = msg.root;
        let id_field = msg.key(r, "id");
        let id = msg.request_id(id_field);
        let bad = || Job::Send(reply("null", Err((-32600, "Invalid request".into()))));
        let Some(method) = msg.field(r, "method") else {
            return (!msg.object(r) || msg.key(r, "result") == 0 && msg.key(r, "error") == 0)
                .then(bad);
        };
        if msg.field(r, "jsonrpc") != Some("2.0") || id_field != 0 && id.is_none() {
            return Some(bad());
        }
        let p = msg.key(r, "params");
        let Some(id) = id else {
            if !self.initialized || self.shutdown {
                return None;
            }
            return match method {
                "$/cancelRequest" => {
                    let key = msg.request_id(msg.key(p, "id"))?;
                    self.pending.lock().unwrap().cancel(&key);
                    None
                }
                "textDocument/didOpen" | "textDocument/didChange" | "textDocument/didClose" => {
                    self.edit(method, &msg, p)
                }
                "textDocument/didSave" => {
                    let uri = msg.field(msg.key(p, "textDocument"), "uri")?;
                    (self.buffers.contains_key(uri) && path(uri).is_some()).then(|| self.refresh())
                }
                "workspace/didChangeWatchedFiles" => self.watched(&msg, p),
                _ => None,
            };
        };
        let result = if self.shutdown || method == "initialize" && self.initialized {
            Err((-32600, "Invalid server lifecycle".into()))
        } else if method == "initialize" {
            self.initialized = true;
            self.versioned_edits = msg.yes(msg.path(
                p,
                &[
                    "capabilities",
                    "workspace",
                    "workspaceEdit",
                    "documentChanges",
                ],
            ));
            Ok(CAPABILITIES.to_string())
        } else if !self.initialized {
            Err((-32002, "Server not initialized".into()))
        } else if method == "shutdown" {
            self.shutdown = true;
            Ok("null".into())
        } else {
            let Some(stop) = self.pending.lock().unwrap().request(&id) else {
                return Some(bad());
            };
            return Some(Job::Request(Request {
                input: msg,
                id,
                stop,
                versioned_edits: self.versioned_edits,
            }));
        };
        Some(Job::Send(reply(&id, result)))
    }
    fn listen(mut self, tx: mpsc::SyncSender<Job>) -> Result<(), String> {
        let mut reader = std::io::stdin().lock();
        while let Some(raw) = read(&mut reader)? {
            let job = if let Some(msg) = Json::parse(&raw) {
                if msg.field(msg.root, "method") == Some("exit")
                    && msg.key(msg.root, "id") == 0
                    && msg.field(msg.root, "jsonrpc") == Some("2.0")
                {
                    if !self.shutdown {
                        std::process::exit(1);
                    }
                    break;
                }
                self.accept(msg)
            } else {
                Some(Job::Send(reply(
                    "null",
                    Err((-32700, "Parse error".into())),
                )))
            };
            if let Some(job) = job {
                tx.send(job)
                    .map_err(|_| "Analysis worker stopped".to_string())?;
            }
        }
        Ok(())
    }
}

#[derive(Default)]
struct Server {
    docs: HashMap<String, Document>,
    disk: HashMap<String, imports::File>,
    force: bool,
    // All edits since the last published revision, including closes.
    changes: HashMap<String, (i32, Option<String>)>,
}

fn diagnostics(uri: &str, version: impl Into<Option<i32>>, items: &str) -> String {
    let revision = version
        .into()
        .map_or_else(String::new, |v| format!(r#","version":{v}"#));
    format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{{"uri":{}{revision},"diagnostics":{items}}}}}"#,
        quote(uri)
    )
}

impl Server {
    fn query(
        &self,
        method: &str,
        j: &Json,
        p: usize,
        versioned_edits: bool,
        stop: &Interrupt,
    ) -> Response {
        if method == "workspace/symbol" {
            let q = j.field(p, "query").unwrap_or("").to_ascii_lowercase();
            let mut items = Vec::new();
            for (uri, doc) in &self.docs {
                if stop.cancelled() {
                    break;
                }
                doc.workspace_symbols(uri, &q, &mut items);
            }
            items.sort();
            return Ok(format!("[{}]", items.join(",")));
        }
        let uri = j.field(j.key(p, "textDocument"), "uri").unwrap_or("");
        let uri = if self.docs.contains_key(uri) {
            uri
        } else {
            crate::editor::UriIndex::new(self.docs.keys().map(String::as_str))
                .get(&crate::file_uri::normalize(uri))
                .map_err(|e| (-32602, e))?
                .unwrap_or(uri)
        };
        let Some(doc) = self.docs.get(uri) else {
            if method.starts_with("textDocument/") {
                return Err((-32602, "Expected open document".into()));
            }
            return Err((-32601, "Method not found".into()));
        };
        let checked;
        let doc = if doc.is_index()
            && matches!(
                method,
                "textDocument/codeAction"
                    | "textDocument/rename"
                    | "textDocument/formatting"
                    | "textDocument/rangeFormatting"
            ) {
            checked = self.check_index(uri, doc, stop);
            if stop.cancelled() {
                return Err((-32800, "Request cancelled".into()));
            }
            &checked
        } else {
            doc
        };
        Ok(match method {
            "textDocument/documentSymbol" => doc.symbols(),
            "textDocument/hover" => doc
                .hover_at(uri, &self.docs, j, p)
                .unwrap_or("null".to_string()),
            "textDocument/completion" => doc.completion(j, p),
            "textDocument/definition" => doc.locations(uri, &self.docs, j, p, false),
            "textDocument/references" => doc.locations(uri, &self.docs, j, p, true),
            "textDocument/codeAction" => doc
                .actions(uri, j, p, versioned_edits, stop)
                .ok_or_else(|| (-32800, "Request cancelled".to_string()))?,
            "textDocument/prepareRename" => doc.prepare(j, p),
            "textDocument/rename" => doc
                .rename_all(uri, &self.docs, j, p, versioned_edits, stop)
                .map_err(|e| (-32602, e))?,
            "textDocument/documentHighlight" => doc.highlights(j, p),
            "textDocument/foldingRange" => doc.folding(),
            "textDocument/formatting" | "textDocument/rangeFormatting" => doc.format(j, p),
            "textDocument/semanticTokens/full" | "textDocument/semanticTokens/range" => {
                doc.semantic(j, p)
            }
            _ => return Err((-32601, "Method not found".into())),
        })
    }

    fn execute(
        &mut self,
        job: Job,
        pending: &Mutex<Pending>,
        mut emit: impl FnMut(&str) -> Result<(), String>,
    ) -> Result<(), String> {
        match job {
            Job::Send(body) => emit(&body),
            Job::Refresh(stop) => {
                for body in self.refresh(&stop, true) {
                    emit(&body)?;
                }
                Ok(())
            }
            Job::Update {
                uri,
                version,
                text,
                stop,
            } => {
                for body in self.update(uri, version, text, &stop) {
                    emit(&body)?;
                }
                Ok(())
            }
            Job::Request(Request {
                input,
                id,
                stop,
                versioned_edits,
            }) => {
                let method = input.field(input.root, "method").unwrap();
                let p = input.key(input.root, "params");
                let token = input.request_id(input.key(p, "workDoneToken"));
                if let Some(t) = &token {
                    emit(&progress(
                        t,
                        r#"{"kind":"begin","title":"Checking No","cancellable":true}"#,
                    ))?;
                }
                for body in self.refresh(&stop, false) {
                    emit(&body)?;
                }
                let result = if stop.cancelled() {
                    Err((-32800, "Request cancelled".into()))
                } else {
                    self.query(method, &input, p, versioned_edits, &stop)
                };
                let result = pending.lock().unwrap().finish(&id, result);
                if let Some(t) = &token {
                    emit(&progress(t, r#"{"kind":"end"}"#))?;
                }
                emit(&reply(&id, result))
            }
        }
    }
}

pub fn run() -> Result<(), String> {
    let client = Client::default();
    let pending = client.pending.clone();
    let (tx, rx) = mpsc::sync_channel(16);
    let reader = std::thread::spawn(move || client.listen(tx));
    let mut server = Server::default();
    while let Ok(job) = rx.recv() {
        server.execute(job, &pending, send)?;
    }
    reader
        .join()
        .map_err(|_| "LSP input thread failed".to_string())?
}

#[cfg(test)]
mod tests {
    use super::*;

    fn input(c: &mut Client, fields: &str) -> Option<Job> {
        c.accept(Json::parse(&format!(r#"{{"jsonrpc":"2.0",{fields}}}"#)).unwrap())
    }

    #[test]
    fn unchanged_imports_need_no_reads() {
        let mut s = Server::default();
        let stop = Interrupt::default();
        for (file, text) in [
            ("base.no", "x = 1"),
            ("lib.no", "%import base\ny = base::x"),
            ("main.no", "%import lib\n%open lib\nv = y"),
            ("other.no", "%import missing\n%import base"),
        ] {
            s.update(file.into(), 1, Some(text.into()), &stop);
        }
        assert_eq!(s.docs["main.no"].diagnostics, "[]");
        assert!(s.docs["other.no"].diagnostics.contains("missing.no"));

        // Observe real resolver reads, including failed lookups. The body
        // may change all the way up to the first declaration.
        for (file, text) in [
            ("unrelated.no", "u = 1"),
            ("base.no", "# shifted\n x = 1"),
            ("main.no", "%import lib\n%open lib\nw = y\nv = w"),
            ("main.no", "%import lib\n%open lib\nw = y\nv = lib::y"),
        ] {
            let version = s.source(file).map_or(1, |(v, _)| v + 1);
            s.changes.insert(file.into(), (version, Some(text.into())));
            let mut reads = vec![];
            let notices = s.publish(&stop, |s, file| {
                reads.push(file.to_owned());
                s.source(file).map(|(_, t)| t.to_owned())
            });
            assert!(reads.is_empty(), "{file}: {reads:?}");
            assert_eq!(notices, vec![diagnostics(file, version, "[]")]);
        }
        // Resolving `other` stops at `missing` before reaching `base`.
        // Opening `missing` brings `base` into the import closure.
        s.changes
            .insert("base.no".into(), (3, Some("x = 2".into())));
        s.publish(&stop, |s, file| {
            assert_ne!(file, "missing.no");
            s.source(file).map(|(_, t)| t.to_owned())
        });
        s.update("missing.no".into(), 1, Some("".into()), &stop);
        assert_eq!(s.docs["other.no"].diagnostics, "[]");
        s.update("base.no".into(), 3, None, &stop);
        for uri in ["other.no", "lib.no", "main.no"] {
            assert!(s.docs[uri].diagnostics.contains("Open base.no"), "{uri}");
        }
    }

    fn assert_cold(s: &Server) {
        let mut cold = Server::default();
        for (uri, d) in &s.docs {
            cold.changes
                .insert(uri.clone(), (d.version.unwrap(), Some(d.text.clone())));
        }
        let stop = Interrupt::default();
        cold.publish(&stop, |s, file| s.source(file).map(|(_, t)| t.to_owned()));
        let position = Json::parse("{}").unwrap();
        for (uri, d) in &s.docs {
            let expected = &cold.docs[uri];
            assert_eq!(d.diagnostics, expected.diagnostics, "{uri}");
            assert_eq!(d.symbols(), expected.symbols(), "{uri}");
            assert_eq!(
                d.completion(&position, position.root),
                expected.completion(&position, position.root),
                "{uri}"
            );
        }
    }

    #[test]
    fn literate_imports_track_both_extensions_through_the_closure() {
        let mut s = Server::default();
        let stop = Interrupt::default();
        for (uri, version, text, expected) in [
            ("base.no", 1, Some("x = 1"), ""),
            (
                "lib.lno",
                1,
                Some("Prose\n\n> %import base\n> y = base::x"),
                "",
            ),
            ("main.no", 1, Some("%import lib\nv : nat = lib::y"), ""),
            ("base.lno", 1, Some("> x = 1"), "ambiguous"),
            ("base.no", 1, None, ""),
            ("base.lno", 2, Some("\\begin{code}\nx = 1"), "unclosed"),
            (
                "base.lno",
                3,
                Some("\\begin{code}\nx : type\n\\end{code}"),
                "nat",
            ),
            ("base.lno", 4, Some("> x = 3"), ""),
            ("base.lno", 5, Some("> %import lib\n> x = 3"), "cycle"),
            ("base.lno", 5, None, "base.lno"),
            ("base.no", 2, Some("x = 3"), ""),
        ] {
            s.update(uri.into(), version, text.map(str::to_owned), &stop);
            assert_cold(&s);
            if let Some(main) = s.docs.get("main.no") {
                if expected.is_empty() {
                    assert_eq!(main.diagnostics, "[]");
                } else {
                    assert!(main.diagnostics.contains(expected), "{}", main.diagnostics);
                }
            }
        }
    }

    #[test]
    fn edited_import_closures_agree_with_cold_checks() {
        let mut s = Server::default();
        let stop = Interrupt::default();
        for (file, text, error) in [
            ("main.no", "%import mid\nv : nat = mid::x", "Open mid.no"),
            ("mid.no", "%import base\nx = base::n", "Open base.no"),
            ("base.no", "%import main", "import cycle"),
            ("base.no", "n = missing", "base line 1"),
            ("base.no", "# moved\n n = missing", "base line 2"),
            ("base.no", "n = 1", ""),
            ("base.no", "n : type", "nat"),
            ("base.no", "n = 2", ""),
            ("main.no", "%import mid\n%check decide : lt 1 mid::x", ""),
            ("base.no", "n = 1", "wrong polarity"),
            ("base.no", "n = 2", ""),
            ("main.no", "%import mid\nv = base::n", "base::n"),
            ("main.no", "%import mid\n%open mid\nv = x", ""),
            ("main.no", "%import mid\nv = x", "unknown LF name x"),
            ("mid.no", "x = 3", "unknown LF name x"),
            ("base.no", "n = missing", "unknown LF name x"),
            ("main.no", "%import mid\nv = mid::x", ""),
            ("base.no", "alpha : type\nx : alpha", ""),
            (
                "main.no",
                "%import base\n%synth t : base::alpha",
                "unresolved",
            ),
            ("main.no", "%import base\n%open base\n%synth t : alpha", ""),
            ("main.no", "%import base\n%open base\n%synth u : alpha", ""),
            ("base.no", "alpha : type\nx : nat", "unresolved"),
        ] {
            let version = s.source(file).map_or(1, |(v, _)| v + 1);
            s.update(file.into(), version, Some(text.into()), &stop);
            assert_cold(&s);
            let actual = &s.docs["main.no"].diagnostics;
            assert_eq!(actual == "[]", error.is_empty(), "{text}: {actual}");
            assert!(actual.contains(error), "{text}: {actual}");
        }
    }

    #[test]
    fn later_import_edits_recheck_unchanged_dependents() {
        let mut s = Server::default();
        let initial = Interrupt::default();
        for (file, body) in [
            ("before.no", "n = 4"),
            ("private.no", "n = 5"),
            ("last.no", "%import private\nn = private::n"),
            (
                "main.no",
                "%import before\n%import last\n%open last\n%check decide : lt before::n n",
            ),
        ] {
            s.update(file.into(), 1, Some(body.into()), &initial);
        }
        assert_eq!(s.docs["main.no"].diagnostics, "[]");
        initial.cancel();
        let stop = Interrupt::default();
        s.update("private.no".into(), 2, Some("n = 3".into()), &stop);
        assert!(s.docs["main.no"].diagnostics.contains("wrong polarity"));
        assert_cold(&s);
        s.update(
            "main.no".into(),
            2,
            Some("%import before\n%import last\n%open before\n%check decide : lt last::n n".into()),
            &stop,
        );
        assert_eq!(s.docs["main.no"].diagnostics, "[]");
        assert_cold(&s);
        s.update(
            "private.no".into(),
            3,
            Some("%import last\nn = 1".into()),
            &stop,
        );
        assert!(s.docs["main.no"].diagnostics.contains("cycle"));
        assert_cold(&s);
    }

    #[test]
    fn an_imported_mutual_order_survives_forks_and_failed_edits() {
        let mut s = Server::default();
        let stop = Interrupt::default();
        let signature = "tm : type\ns : tm -> tm\nr : tm -> type\nu : tm -> type\n\
                       %mode r +X\n%mode u +X";
        let order = "%import types\n%open types\n%terminates X (r X) (u X)";
        let rules = "%import types\n%import order\n%open types\na : r X -> u (s X)";
        let goal = "%import types\n%import order\n%import rules\n%open types\nb : u X -> r (s X)";
        for (file, text) in [
            ("types.no", signature),
            ("order.no", order),
            ("rules.no", rules),
            ("entry.no", goal),
        ] {
            s.update(file.into(), 1, Some(text.into()), &stop);
        }
        assert_eq!(s.docs["entry.no"].diagnostics, "[]");
        for (version, replacement, issue) in [
            (2, rules.replace("u (s X)", "u X"), "does not decrease"),
            (3, rules.replace("u (s X)", "u (s (s X))"), ""),
        ] {
            s.update("rules.no".into(), version, Some(replacement), &stop);
            let result = &s.docs["entry.no"].diagnostics;
            if issue.is_empty() {
                assert_eq!(result, "[]");
            } else {
                assert!(result.contains(issue), "{result}");
            }
            assert_cold(&s);
        }
        s.update(
            "order.no".into(),
            2,
            Some(order.replace(" (u X)", "")),
            &stop,
        );
        assert!(s.docs["entry.no"]
            .diagnostics
            .contains("outside the declared group"));
        assert_cold(&s);
    }

    #[test]
    fn cancelled_import_reads_leave_the_whole_edit_pending() {
        let mut s = Server::default();
        let stop = Interrupt::default();
        s.update("lib.no".into(), 1, Some("x = 1".into()), &stop);
        s.update("first.no".into(), 1, Some("".into()), &stop);
        s.update(
            "main.no".into(),
            1,
            Some("%import lib\ny : nat = lib::x".into()),
            &stop,
        );
        s.changes.insert(
            "lib.no".into(),
            (2, Some("%import first\n%import new\nx = new::n".into())),
        );
        let notices = s.publish(&stop, |s, file| {
            assert!(!stop.cancelled(), "read {file} after cancellation");
            stop.cancel();
            s.source(file).map(|(_, t)| t.to_owned())
        });
        assert!(stop.cancelled() && notices.is_empty());
        assert_eq!(s.docs["lib.no"].version, Some(1));
        assert_cold(&s);
        // The new batch now contains a dirty importer and a dirty
        // transitive input. No old declarations can be retained in `main`.
        s.changes.insert(
            "main.no".into(),
            (2, Some("%import lib\ny : nat = lib::x\nz = y".into())),
        );
        let notices = s.update(
            "new.no".into(),
            1,
            Some("n : type".into()),
            &Interrupt::default(),
        );
        assert_eq!(notices.len(), 3);
        assert_eq!(s.docs["lib.no"].version, Some(2));
        assert_ne!(s.docs["main.no"].diagnostics, "[]");
        assert_cold(&s);
        s.update(
            "new.no".into(),
            2,
            Some("n = 2".into()),
            &Interrupt::default(),
        );
        assert_eq!(s.docs["main.no"].diagnostics, "[]");
        assert_cold(&s);
    }

    #[test]
    fn action_replay_uses_the_published_import_revision_and_current_interrupt() {
        let mut s = Server::default();
        let msg=Json::parse(r#"{"textDocument":{"uri":"main.no"},"range":{"start":{"line":0,"character":0},"end":{"line":4,"character":0}},"context":{"diagnostics":[]}}"#).unwrap();
        let actions = |s: &Server, stop: &Interrupt| {
            s.query("textDocument/codeAction", &msg, msg.root, true, stop)
        };
        let analysis = Interrupt::default();
        for (file, text) in [
            ("base.no", "u : type\noriginal : u"),
            (
                "lib.no",
                "%import base\nanswer : base::u\nout : type = base::u",
            ),
            (
                "main.no",
                "%import lib\n%open lib\n%synth f : out\nmissing : out = _\n",
            ),
        ] {
            s.update(file.into(), 1, Some(text.into()), &analysis);
        }
        analysis.cancel();
        assert_eq!(actions(&s, &analysis).unwrap_err().0, -32800);
        let live = Interrupt::default();
        let original = actions(&s, &live).unwrap();
        assert!(!original.contains("base::original"));
        assert!(original.contains("answer"), "{original}");
        assert!(original.contains("quickfix"), "{original}");
        assert_eq!(actions(&s, &live).unwrap(), original);
        s.update(
            "lib.no".into(),
            2,
            Some("%import base\ncurrent : base::u\nout : type = base::u".into()),
            &live,
        );
        let changed = actions(&s, &live).unwrap();
        assert!(
            changed.contains("current") && !changed.contains("answer"),
            "{changed}"
        );
        s.update("base.no".into(), 2, Some("v : type".into()), &live);
        assert_eq!(actions(&s, &live).unwrap(), "[]");
    }

    #[test]
    fn filesystem_notifications_preserve_open_buffers() {
        let mut c = Client::default();
        input(&mut c, r#""method":"initialize","id":1"#).unwrap();
        let uri = "file:///C:/my%20project/main.no";
        c.buffers.insert(uri.into(), (2, "unsaved".into()));
        let watch = |file: &str, kind| {
            format!(
                r#""method":"workspace/didChangeWatchedFiles","params":{{"changes":[{{"uri":"{file}","type":{kind}}}]}}"#
            )
        };
        let mut prior = c.pending.lock().unwrap().analysis.clone();
        for file in [
            "untitled:lib.no",
            "file://remote/C:/my%20project/lib.no",
            "file:///C:/other/lib.no",
            "file:///C:/my%20project/lib.txt",
            "file:///C:/my%20project/%6dain.no",
        ] {
            assert!(input(&mut c, &watch(file, 2)).is_none());
        }
        let sibling = "file:///C:/my%20project/lib.lno";
        assert!(input(&mut c, &watch(sibling, 4)).is_none());
        assert!(!prior.cancelled());
        for kind in 1..=3 {
            let Some(Job::Refresh(next)) = input(&mut c, &watch(sibling, kind)) else {
                panic!("missing refresh");
            };
            assert!(prior.cancelled());
            prior = next;
        }
        let save = format!(
            r#""method":"textDocument/didSave","params":{{"textDocument":{{"uri":"{uri}"}},"text":"stale"}}"#
        );
        assert!(matches!(input(&mut c, &save), Some(Job::Refresh(_))));
        assert!(prior.cancelled());
        assert_eq!(c.buffers[uri], (2, "unsaved".into()));
    }

    #[test]
    fn interrupt_between_begin_and_result() {
        let mut c = Client::default();
        let mut s = Server::default();
        let pending = c.pending.clone();
        input(&mut c, r#""method":"initialize","id":0"#).unwrap();
        let request = r#""method":"workspace/symbol","id":0,"params":{"workDoneToken":"t"}"#;
        let cancel = r#""method":"$/cancelRequest","params":{"id":0}"#;
        let edit = r#""method":"textDocument/didOpen","params":{"textDocument":{"uri":"u","version":1,"text":"x=1"}}"#;
        // Deliver the interrupt at the begin notification. No assumptions
        // about CPU speed or the relative scheduling of the two threads.
        for (event, expected) in [(cancel, -32800), (edit, -32801)] {
            let job = input(&mut c, request).unwrap();
            let mut replies = Vec::new();
            s.execute(job, &pending, |body| {
                if replies.is_empty() {
                    assert!(body.contains(r#""kind":"begin""#));
                    input(&mut c, event);
                }
                replies.push(body.to_string());
                Ok(())
            })
            .unwrap();
            assert_eq!(replies.len(), 3);
            assert!(replies[1].contains(r#""kind":"end""#));
            let result = Json::parse(&replies[2]).unwrap();
            assert_eq!(
                result.request_id(result.key(result.root, "id")).unwrap(),
                "0"
            );
            assert_eq!(
                result.int(result.path(result.root, &["error", "code"])),
                Some(expected)
            );
            assert_eq!(result.key(result.root, "result"), 0);
        }
        input(&mut c, cancel);
        let job = input(&mut c, request).unwrap();
        let mut messages = Vec::new();
        s.execute(job, &pending, |body| {
            messages.push(body.to_string());
            Ok(())
        })
        .unwrap();
        assert!(messages[2].contains(r#""result":[]"#));
    }

    #[test]
    fn edits_compose_before_analysis_even_across_imports() {
        let mut c = Client::default();
        let mut s = Server::default();
        input(&mut c, r#""method":"initialize","id":0"#).unwrap();
        let open = input(&mut c, r#""method":"textDocument/didOpen","params":{"textDocument":{"uri":"lib.no","version":1,"text":"x=a"}}"#).unwrap();
        let client = input(&mut c, r#""method":"textDocument/didOpen","params":{"textDocument":{"uri":"app.no","version":1,"text":"%import lib\nv : nat = lib::x"}}"#).unwrap();
        let replace = input(&mut c, r#""method":"textDocument/didChange","params":{"textDocument":{"uri":"lib.no","version":2},"contentChanges":[{"text":"x : nat = a"}]}"#).unwrap();
        let patch = input(&mut c, r#""method":"textDocument/didChange","params":{"textDocument":{"uri":"lib.no","version":3},"contentChanges":[{"range":{"start":{"line":0,"character":10},"end":{"line":0,"character":11}},"text":"2"}]}"#).unwrap();
        // Ignoring an obsolete edit must not cancel the valid revision.
        assert!(input(&mut c, r#""method":"textDocument/didChange","params":{"textDocument":{"uri":"lib.no","version":2},"contentChanges":[{"text":"broken"}]}"#).is_none());
        let mut sent = Vec::new();
        for job in [open, client, replace, patch] {
            s.execute(job, &c.pending, |body| {
                sent.push(body.to_owned());
                Ok(())
            })
            .unwrap();
        }
        assert_eq!(sent.len(), 2);
        assert!(sent.iter().all(|m| m.contains(r#""diagnostics":[]"#)));
        assert!(sent
            .iter()
            .any(|m| m.contains(r#""uri":"lib.no","version":3"#)));
        assert_eq!(s.docs["lib.no"].text, "x : nat = 2");
    }
}
