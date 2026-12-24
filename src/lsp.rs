//! Synchronous stdio server. Only open buffers are analyzed. No query runs,
//! workspace reads, or ordinary CLI text go to the protocol stream.
use crate::editor::{workspace, Document};
use crate::json::{quote, Json};
use std::collections::HashMap;
use std::io::{BufRead, Write};

const CAPABILITIES: &str = r#"{"capabilities":{"positionEncoding":"utf-16","textDocumentSync":{"openClose":true,"change":2},"hoverProvider":true,"definitionProvider":true,"renameProvider":{"prepareProvider":true},"documentHighlightProvider":true,"foldingRangeProvider":true,"workspaceSymbolProvider":true,"semanticTokensProvider":{"legend":{"tokenTypes":["keyword","type","parameter","variable","function","number","string","operator","macro"],"tokenModifiers":["declaration"]},"full":true,"range":true},"referencesProvider":true,"completionProvider":{"triggerCharacters":["%"]},"documentSymbolProvider":true,"documentFormattingProvider":true,"documentRangeFormattingProvider":true,"codeActionProvider":{"codeActionKinds":["quickfix","refactor.rewrite"]}},"serverInfo":{"name":"no","version":"0.1.0"}}"#;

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
fn failure(id: &str, code: i32, e: &str) -> Result<(), String> {
    send(&format!(
        r#"{{"jsonrpc":"2.0","id":{},"error":{{"code":{},"message":{}}}}}"#,
        id,
        code,
        quote(e)
    ))
}
fn publish(uri: &str, version: i32, diags: &str) -> Result<(), String> {
    send(&format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{{"uri":{},"version":{},"diagnostics":{}}}}}"#,
        quote(uri),
        version,
        diags
    ))
}

#[derive(Default)]
struct Server {
    initialized: bool,
    versioned_edits: bool,
    shutdown: bool,
    docs: HashMap<String, Document>,
}
impl Server {
    fn refresh(&mut self, changed: &str) -> Result<(), String> {
        let mut affected: Vec<_> = self
            .docs
            .iter()
            .filter(|(u, d)| {
                u.as_str() != changed
                    && d.text.contains("%import")
                    && u.rsplit_once('/').map(|v| v.0) == changed.rsplit_once('/').map(|v| v.0)
            })
            .map(|(u, _)| u.clone())
            .collect();
        affected.sort();
        for uri in affected {
            let d = &self.docs[&uri];
            let graph = workspace::resolve(&uri, &d.text, &self.docs, &HashMap::new());
            let current = Document::update(d.text.clone(), d.version, None, graph);
            if d.diagnostics != current.diagnostics {
                publish(&uri, current.version, &current.diagnostics)?;
            }
            self.docs.insert(uri, current);
        }
        Ok(())
    }
    fn update(&mut self, method: &str, j: &Json, p: usize) -> Result<(), String> {
        let td = j.key(p, "textDocument");
        let Some(uri) = j.field(td, "uri") else {
            return Ok(());
        };
        if method == "textDocument/didClose" {
            if let Some(d) = self.docs.remove(uri) {
                publish(uri, d.version, "[]")?;
                self.refresh(uri)?;
            }
            return Ok(());
        }
        let Some(version) = j.int(j.key(td, "version")) else {
            return Ok(());
        };
        let text = if method == "textDocument/didOpen" {
            let Some(s) = j.field(td, "text") else {
                return Ok(());
            };
            s.to_string()
        } else {
            let Some(old) = self.docs.get(uri) else {
                return Ok(());
            };
            if version <= old.version {
                return Ok(());
            }
            let Some(text) = old.apply(j, j.key(p, "contentChanges")) else {
                return send(
                    r#"{"jsonrpc":"2.0","method":"window/logMessage","params":{"type":2,"message":"Ignored invalid No edit range. Send full document contents to resynchronize."}}"#,
                );
            };
            text
        };
        let old = if method == "textDocument/didChange" {
            self.docs.remove(uri)
        } else {
            None
        };
        let graph = workspace::resolve(uri, &text, &self.docs, &HashMap::new());
        let doc = Document::update(text, version, old, graph);
        publish(uri, version, &doc.diagnostics)?;
        self.docs.insert(uri.to_string(), doc);
        self.refresh(uri)
    }
    fn dispatch(&mut self, j: &Json) -> Result<bool, String> {
        let r = j.root;
        let id_field = j.key(r, "id");
        let id = j.request_id(id_field);
        let Some(method) = j.field(r, "method") else {
            if !j.object(r) || j.key(r, "result") == 0 && j.key(r, "error") == 0 {
                failure("null", -32600, "Invalid request")?;
            }
            return Ok(false);
        };
        if j.field(r, "jsonrpc") != Some("2.0") || id_field != 0 && id.is_none() {
            failure("null", -32600, "Invalid request")?;
            return Ok(false);
        }
        let p = j.key(r, "params");
        let Some(id) = id else {
            if method == "exit" {
                if !self.shutdown {
                    std::process::exit(1);
                }
                return Ok(true);
            }
            if self.initialized
                && !self.shutdown
                && matches!(
                    method,
                    "textDocument/didOpen" | "textDocument/didChange" | "textDocument/didClose"
                )
            {
                self.update(method, j, p)?;
            }
            return Ok(false);
        };
        let result = if self.shutdown || method == "initialize" && self.initialized {
            failure(&id, -32600, "Invalid server lifecycle")?;
            return Ok(false);
        } else if method == "initialize" {
            self.initialized = true;
            self.versioned_edits = j.yes(j.path(
                p,
                &[
                    "capabilities",
                    "workspace",
                    "workspaceEdit",
                    "documentChanges",
                ],
            ));
            CAPABILITIES.to_string()
        } else if !self.initialized {
            failure(&id, -32002, "Server not initialized")?;
            return Ok(false);
        } else if method == "shutdown" {
            self.shutdown = true;
            "null".to_string()
        } else if method == "workspace/symbol" {
            let q = j.field(p, "query").unwrap_or("").to_ascii_lowercase();
            let mut items = Vec::new();
            for (uri, doc) in &self.docs {
                doc.workspace_symbols(uri, &q, &mut items);
            }
            items.sort();
            format!("[{}]", items.join(","))
        } else {
            let uri = j.field(j.key(p, "textDocument"), "uri").unwrap_or("");
            let Some(doc) = self.docs.get(uri) else {
                if method.starts_with("textDocument/") {
                    failure(&id, -32602, "Expected open document")?;
                } else {
                    failure(&id, -32601, "Method not found")?;
                }
                return Ok(false);
            };
            match method {
                "textDocument/documentSymbol" => doc.symbols(),
                "textDocument/hover" => doc
                    .hover_at(uri, &self.docs, j, p)
                    .unwrap_or("null".to_string()),
                "textDocument/completion" => doc.completion(j, p),
                "textDocument/definition" => doc.locations(uri, &self.docs, j, p, false),
                "textDocument/references" => doc.locations(uri, &self.docs, j, p, true),
                "textDocument/codeAction" => doc.actions(uri, j, p, self.versioned_edits),
                "textDocument/prepareRename" => doc.prepare(j, p),
                "textDocument/rename" => {
                    match doc.rename_all(uri, &self.docs, j, p, self.versioned_edits) {
                        Ok(edit) => edit,
                        Err(e) => {
                            failure(&id, -32602, &e)?;
                            return Ok(false);
                        }
                    }
                }
                "textDocument/documentHighlight" => doc.highlights(j, p),
                "textDocument/foldingRange" => doc.folding(),
                "textDocument/formatting" | "textDocument/rangeFormatting" => doc.format(j, p),
                "textDocument/semanticTokens/full" | "textDocument/semanticTokens/range" => {
                    doc.semantic(j, p)
                }
                _ => {
                    failure(&id, -32601, "Method not found")?;
                    return Ok(false);
                }
            }
        };
        send(&format!(
            r#"{{"jsonrpc":"2.0","id":{},"result":{}}}"#,
            id, result
        ))?;
        Ok(false)
    }
}
pub fn run() -> Result<(), String> {
    let mut reader = std::io::stdin().lock();
    let mut server = Server::default();
    while let Some(raw) = read(&mut reader)? {
        if let Some(j) = Json::parse(&raw) {
            if server.dispatch(&j)? {
                break;
            }
        } else {
            failure("null", -32700, "Parse error")?;
        }
    }
    Ok(())
}
