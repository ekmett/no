//! Workspace resolution operates only on the buffers the client opened.
//! A binding is identified by its owning URI and declaration token.
use super::*;
use crate::lf_parse::Modules;

type Docs = HashMap<String, Document>;
type Binding = (String, usize);

// Resolve sibling buffers relative to the document path. Preserve
// schemes such as untitled: even when the URI contains no slash.
fn location(uri: &str) -> (&str, &str) {
    let path = uri.split(['?', '#']).next().unwrap_or(uri);
    let start = path
        .rfind('/')
        .or_else(|| path.find(':'))
        .map_or(0, |i| i + 1);
    path.split_at(start)
}

fn sibling(uri: &str, module: &str, suffix: &str) -> String {
    format!("{}{module}.{suffix}", location(uri).0)
}

fn module_uri(uri: &str, module: &str, docs: &Docs) -> Option<String> {
    let open = |suffix| {
        let file = sibling(uri, module, suffix);
        docs.contains_key(&file).then_some(file)
    };
    Modules::choose_module(module, open("no"), open("lno")).ok()?
}

fn resolve(
    uri: &str,
    text: &str,
    previous: Option<&Document>,
    stop: &Interrupt,
    mut read: impl FnMut(&str) -> Option<String>,
) -> Result<Modules, String> {
    let base = location(uri).1;
    let stem = base
        .strip_suffix(".no")
        .or_else(|| base.strip_suffix(".lno"))
        .unwrap_or(base);
    let empty = Modules::default();
    let prior = previous.map_or(&empty, |d| d.modules.as_ref());
    prior.revision(stem, text, |name| {
        // Both names are dependencies, including the missing alternative.
        // Opening a second representation must invalidate the old import.
        let mut candidate = |suffix| -> Result<_, String> {
            if stop.cancelled() {
                return Err("LF check cancelled".into());
            }
            let file = sibling(uri, name, suffix);
            Ok(read(&file).map(|body| (file, body)))
        };
        let (file, body) = Modules::choose_module(name, candidate("no")?, candidate("lno")?)?
            .ok_or_else(|| format!("Open {name}.no or {name}.lno to resolve this import"))?;
        literate::prepare(&file, body).map_err(|e| format!("{file}: {e}"))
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
        if t.is_virtual()
            || t.is_contextual_keyword()
            || t.local.is_some()
            || i < self.body_start
            || self.labels.contains(&i)
        {
            return None;
        }
        if let Some(methods) = self.method_families.get(&i) {
            return Some((methods.module.as_deref()?, &t.text));
        }
        self.imports.get(&t.text)?.split_once("::")
    }
    fn binding(&self, uri: &str, i: usize, docs: &Docs) -> Option<Binding> {
        if let Some(j) = self.tokens[i].local {
            return Some((uri.to_string(), j));
        }
        let (module, name) = self.external(i)?;
        let file = module_uri(uri, module, docs)?;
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
            let detail = match d.detail.strip_prefix("%class ") {
                Some(class) => format!("%class {module}::{class}"),
                None => format!("{module}::{}", d.detail),
            };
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
        let new = rename_name(j, p)?;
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
                    q.split_once("::").is_some_and(|(m, _)| {
                        module_uri(file, m, docs).as_ref() == Some(&binding.0)
                    })
                })
            {
                continue;
            }
            if d.diagnostics != "[]" {
                return Err("Resolve diagnostics in affected modules before renaming".to_string());
            }
            let text = changes.get(file).unwrap_or(&d.text);
            let check = Analysis::new(file, text.clone(), d.version).resolve(
                file,
                |name| {
                    changes
                        .get(name)
                        .cloned()
                        .or_else(|| docs.get(name).map(|other| other.text.clone()))
                },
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
