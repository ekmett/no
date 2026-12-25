//! Stdio server with ordered analysis and independent input processing. Only open buffers are analyzed. No query runs,
//! workspace reads, or ordinary CLI text go to the protocol stream.
use crate::editor::{workspace, Document};
use crate::json::{quote, Json};
use crate::lf::Interrupt;
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::sync::{mpsc, Arc, Mutex};

const CAPABILITIES: &str = r#"{"capabilities":{"positionEncoding":"utf-16","textDocumentSync":{"openClose":true,"change":2},"hoverProvider":true,"definitionProvider":true,"renameProvider":{"prepareProvider":true,"workDoneProgress":true},"documentHighlightProvider":true,"foldingRangeProvider":true,"workspaceSymbolProvider":{"workDoneProgress":true},"semanticTokensProvider":{"legend":{"tokenTypes":["keyword","type","parameter","variable","function","number","string","operator","macro"],"tokenModifiers":["declaration"]},"full":true,"range":true},"referencesProvider":true,"completionProvider":{"triggerCharacters":["%"]},"documentSymbolProvider":true,"documentFormattingProvider":true,"documentRangeFormattingProvider":true,"codeActionProvider":{"workDoneProgress":true,"codeActionKinds":["quickfix","refactor.rewrite"]}},"serverInfo":{"name":"no","version":"0.1.0"}}"#;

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
    // All edits since the last published revision, including closes.
    changes: HashMap<String, (i32, Option<String>)>,
}

fn diagnostics(uri: &str, version: i32, items: &str) -> String {
    format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{{"uri":{},"version":{},"diagnostics":{}}}}}"#,
        quote(uri),
        version,
        items
    )
}

impl Server {
    fn source(&self, uri: &str) -> Option<(i32, &str)> {
        match self.changes.get(uri) {
            Some((v, source)) => source.as_deref().map(|s| (*v, s)),
            None => self.docs.get(uri).map(|d| (d.version, d.text.as_str())),
        }
    }

    fn update(
        &mut self,
        uri: String,
        version: i32,
        text: Option<String>,
        stop: &Interrupt,
    ) -> Vec<String> {
        self.changes.insert(uri, (version, text));
        if stop.cancelled() {
            return vec![];
        }
        let mut batch = Vec::new();
        let mut notices = Vec::new();
        let mut affected: Vec<_> = self.changes.keys().cloned().collect();
        let mut imports: Vec<_> = self
            .docs
            .iter()
            .filter(|(uri, d)| {
                !self.changes.contains_key(*uri)
                    && d.text.contains("%import")
                    && affected.iter().any(|u| {
                        u.rsplit_once('/').map(|v| v.0) == uri.rsplit_once('/').map(|v| v.0)
                    })
            })
            .map(|(uri, _)| uri.clone())
            .collect();
        affected.sort();
        imports.sort();
        for uri in affected.into_iter().chain(imports) {
            if stop.cancelled() {
                return vec![];
            }
            let Some((v, text)) = self.source(&uri) else {
                notices.push(diagnostics(&uri, self.changes[&uri].0, "[]"));
                continue;
            };
            let graph = workspace::resolve(&uri, text, |name| {
                self.source(name).map(|(_, s)| s.to_owned())
            });
            // Only the reusable prefix can move out of the previous snapshot.
            // Losing that cache on cancellation never changes a checked result.
            let changed = self.changes.contains_key(&uri);
            let doc = Document::update(
                text.to_owned(),
                v,
                self.docs.get_mut(&uri).filter(|_| changed),
                graph,
                stop,
            );
            if changed || self.docs[&uri].diagnostics != doc.diagnostics {
                notices.push(diagnostics(&uri, v, &doc.diagnostics));
            }
            batch.push((uri, doc));
        }
        // Commit checked buffers and the matching diagnostics as one batch.
        // If superseded, even the edits to other files remain pending.
        if stop.cancelled() {
            return vec![];
        }
        for (uri, (_, text)) in self.changes.drain() {
            if text.is_none() {
                self.docs.remove(&uri);
            }
        }
        self.docs.extend(batch);
        notices
    }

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
        let Some(doc) = self.docs.get(uri) else {
            if method.starts_with("textDocument/") {
                return Err((-32602, "Expected open document".into()));
            }
            return Err((-32601, "Method not found".into()));
        };
        Ok(match method {
            "textDocument/documentSymbol" => doc.symbols(),
            "textDocument/hover" => doc
                .hover_at(uri, &self.docs, j, p)
                .unwrap_or("null".to_string()),
            "textDocument/completion" => doc.completion(j, p),
            "textDocument/definition" => doc.locations(uri, &self.docs, j, p, false),
            "textDocument/references" => doc.locations(uri, &self.docs, j, p, true),
            "textDocument/codeAction" => doc.actions(uri, j, p, versioned_edits, stop),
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
    fn interrupt_between_begin_and_result() {
        let mut c = Client::default();
        let mut s = Server::default();
        let pending = c.pending.clone();
        input(&mut c, r#""method":"initialize","id":0"#).unwrap();
        let request = r#""method":"workspace/symbol","id":0,"params":{"workDoneToken":"t"}"#;
        let cancel = r#""method":"$/cancelRequest","params":{"id":0}"#;
        let edit = r#""method":"textDocument/didOpen","params":{"textDocument":{"uri":"u","version":1,"text":"x=1."}}"#;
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
        let open = input(&mut c, r#""method":"textDocument/didOpen","params":{"textDocument":{"uri":"Lib.no","version":1,"text":"x=a."}}"#).unwrap();
        let client = input(&mut c, r#""method":"textDocument/didOpen","params":{"textDocument":{"uri":"App.no","version":1,"text":"%import Lib. v : nat = Lib::x."}}"#).unwrap();
        let replace = input(&mut c, r#""method":"textDocument/didChange","params":{"textDocument":{"uri":"Lib.no","version":2},"contentChanges":[{"text":"x : nat = a."}]}"#).unwrap();
        let patch = input(&mut c, r#""method":"textDocument/didChange","params":{"textDocument":{"uri":"Lib.no","version":3},"contentChanges":[{"range":{"start":{"line":0,"character":10},"end":{"line":0,"character":11}},"text":"2"}]}"#).unwrap();
        // Ignoring an obsolete edit must not cancel the valid revision.
        assert!(input(&mut c, r#""method":"textDocument/didChange","params":{"textDocument":{"uri":"Lib.no","version":2},"contentChanges":[{"text":"broken"}]}"#).is_none());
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
            .any(|m| m.contains(r#""uri":"Lib.no","version":3"#)));
        assert_eq!(s.docs["Lib.no"].text, "x : nat = 2.");
    }
}
