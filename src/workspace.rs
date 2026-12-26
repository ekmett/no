//! Workspace resolution operates only on the buffers the client opened.
//! A binding is identified by its owning URI and declaration token.
use super::*;
use crate::lf_parse::Modules;

type Docs = HashMap<String, Document>;
type Binding = (String, usize);

fn sibling(uri: &str, module: &str) -> String {
    let start = uri.rfind('/').map_or(0, |i| i + 1);
    format!("{}{}.no", &uri[..start], module)
}

fn resolve(
    uri: &str,
    text: &str,
    previous: Option<&Document>,
    stop: &Interrupt,
    mut read: impl FnMut(&str) -> Option<String>,
) -> Result<Modules, String> {
    let base = uri.rsplit('/').next().unwrap_or(uri);
    let empty = Modules::default();
    let prior = previous.map_or(&empty, |d| d.modules.as_ref());
    prior.revision(base.trim_end_matches(".no"), text, |name| {
        if stop.cancelled() {
            return Err("LF check cancelled".into());
        }
        let file = sibling(uri, name);
        read(&file).ok_or_else(|| format!("Open {}.no to resolve this import", name))
    })
}

impl Analysis {
    pub fn resolve(
        self,
        uri: &str,
        mut read: impl FnMut(&str) -> Option<String>,
        stop: &Interrupt,
        previous: Option<&Document>,
    ) -> Document {
        self.check(
            |text, dependencies| {
                resolve(uri, text, previous, stop, |file| {
                    // Record even a failed lookup. Opening a missing sibling
                    // can expose further imports on the next check.
                    dependencies.push(file.to_owned());
                    read(file)
                })
                .map(Rc::new)
            },
            stop,
            previous,
        )
    }
}

impl Document {
    pub(super) fn external(&self, i: usize) -> Option<(&str, &str)> {
        let t = &self.tokens[i];
        if t.is_virtual() || t.local.is_some() || i < self.body_start {
            return None;
        }
        self.imports.get(&t.text)?.split_once("::")
    }
    fn binding(&self, uri: &str, i: usize, docs: &Docs) -> Option<Binding> {
        if let Some(j) = self.tokens[i].local {
            return Some((uri.to_string(), j));
        }
        let (module, name) = self.external(i)?;
        let file = sibling(uri, module);
        let owner = docs.get(&file)?;
        let site = owner
            .decls
            .iter()
            .find(|d| owner.tokens[d.name].text == name)?
            .name;
        Some((file, site))
    }
    pub fn hover_at(&self, uri: &str, docs: &Docs, msg: &Json, p: usize) -> Option<String> {
        let i = self.at(msg, p)?;
        if let Some((module, _)) = self.external(i) {
            let (file, site) = self.binding(uri, i, docs)?;
            let d = docs.get(&file)?.decls.iter().find(|d| d.name == site)?;
            let detail = format!("{}::{}", module, d.detail);
            return Some(format!(
                r#"{{"contents":{{"kind":"plaintext","value":{}}},"range":{}}}"#,
                quote(&detail),
                self.token_range(i)
            ));
        }
        self.hover(msg, p)
    }

    pub fn locations(&self, uri: &str, docs: &Docs, msg: &Json, p: usize, refs: bool) -> String {
        let Some(binding) = self.at(msg, p).and_then(|i| self.binding(uri, i, docs)) else {
            return if refs {
                "[]".to_string()
            } else {
                "null".to_string()
            };
        };
        let include = msg.yes(msg.path(p, &["context", "includeDeclaration"]));
        let mut items = Vec::new();
        for (file, doc) in docs {
            for i in 0..doc.tokens.len() {
                let def = file == &binding.0 && i == binding.1;
                let show = if refs {
                    (!def || include) && doc.binding(file, i, docs).as_ref() == Some(&binding)
                } else {
                    def
                };
                if show {
                    items.push(format!(
                        r#"{{"uri":{},"range":{}}}"#,
                        quote(file),
                        doc.token_range(i)
                    ));
                }
            }
        }
        items.sort();
        format!("[{}]", items.join(","))
    }

    pub fn rename_all(
        &self,
        uri: &str,
        docs: &Docs,
        j: &Json,
        p: usize,
        versioned: bool,
        stop: &Interrupt,
    ) -> Result<String, String> {
        let binding = self
            .at(j, p)
            .and_then(|i| self.binding(uri, i, docs))
            .ok_or("No binder here".to_string())?;
        let owner = &docs[&binding.0];
        if !owner.globals.contains(&binding.1) || docs.len() == 1 {
            return self.rename(uri, j, p, versioned, stop);
        }
        let new = j
            .field(p, "newName")
            .ok_or("Expected newName".to_string())?;
        if !ident(new)
            || new == "_"
            || !new
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == 39)
        {
            return Err("Invalid or reserved name".to_string());
        }
        let mut changes = HashMap::new();
        let mut patches = Vec::new();
        for (file, d) in docs {
            if stop.cancelled() {
                return Err("Rename cancelled".into());
            }
            let mut edited = String::new();
            let mut edits = Vec::new();
            let mut cursor = 0;
            for (i, t) in d.tokens.iter().enumerate() {
                if d.binding(file, i, docs).as_ref() != Some(&binding) {
                    continue;
                }
                let value = if let Some((module, _)) = t.text.split_once("::") {
                    format!("{}::{}", module, new)
                } else {
                    new.to_string()
                };
                edited.push_str(&d.text[cursor..t.start]);
                edited.push_str(&value);
                cursor = d.end(i);
                edits.push(format!(
                    r#"{{"range":{},"newText":{}}}"#,
                    d.token_range(i),
                    quote(&value)
                ));
            }
            if edits.is_empty() {
                continue;
            }
            edited.push_str(&d.text[cursor..]);
            changes.insert(file.clone(), edited);
            let edits = edits.join(",");
            patches.push(if versioned {
                format!(
                    r#"{{"textDocument":{{"uri":{},"version":{}}},"edits":[{}]}}"#,
                    quote(file),
                    d.version,
                    edits
                )
            } else {
                format!(r#"{}:[{}]"#, quote(file), edits)
            });
        }
        // Recheck even importers that mention no renamed token. A new
        // short name could mask a formerly inferred parameter there.
        for (file, d) in docs {
            if !changes.contains_key(file)
                && !d.imports.values().any(|q| {
                    q.split_once("::")
                        .is_some_and(|(m, _)| sibling(file, m) == binding.0)
                })
            {
                continue;
            }
            if d.diagnostics != "[]" {
                return Err("Resolve diagnostics in affected modules before renaming".to_string());
            }
            let text = changes.get(file).unwrap_or(&d.text);
            let graph = resolve(file, text, Some(d), stop, |name| {
                changes
                    .get(name)
                    .cloned()
                    .or_else(|| docs.get(name).map(|other| other.text.clone()))
            })?;
            let check = Analysis::new(text.clone(), d.version).check(
                |_, _| Ok(Rc::new(graph)),
                stop,
                Some(d),
            );
            if check.diagnostics != "[]" || check.tokens.len() != d.tokens.len() {
                return Err("Rename would invalidate an affected module".to_string());
            }
            for i in 0..d.tokens.len() {
                let expected = d.external(i).map(|(m, s)| {
                    let label = if d.binding(file, i, docs).as_ref() == Some(&binding) {
                        new
                    } else {
                        s
                    };
                    (m, label)
                });
                if !same_binding(&check.tokens[i], &d.tokens[i]) || check.external(i) != expected {
                    return Err("Rename would capture or redirect a reference".to_string());
                }
            }
        }
        patches.sort();
        let items = patches.join(",");
        Ok(if versioned {
            format!(r#"{{"documentChanges":[{}]}}"#, items)
        } else {
            format!(r#"{{"changes":{{{}}}}}"#, items)
        })
    }
}
