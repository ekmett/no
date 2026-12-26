//! Resolve against one snapshot of open buffers and their reachable modules.
//! A binding is identified by its owning URI and declaration token.
use super::*;
use crate::file_uri;
use crate::lf_parse::Modules;

type Docs = HashMap<String, Document>;
type Binding<'a> = (&'a str, usize);

// Compare file URIs by path, but return the client's original spelling for
// all locations and edits. Two open aliases have no unique owner.
pub(crate) struct UriIndex<'a>(HashMap<String, Option<&'a str>>);

impl<'a> UriIndex<'a> {
    pub(crate) fn new(uris: impl Iterator<Item = &'a str>) -> Self {
        let mut names = HashMap::new();
        for uri in uris {
            names
                .entry(file_uri::normalize(uri))
                .and_modify(|v| *v = None)
                .or_insert(Some(uri));
        }
        Self(names)
    }

    pub(crate) fn get(&self, key: &str) -> Result<Option<&'a str>, String> {
        match self.0.get(key) {
            None => Ok(None),
            Some(Some(uri)) => Ok(Some(uri)),
            Some(None) => Err(format!("Multiple open buffers for {key}")),
        }
    }

    fn module(&self, owner: &Document, uri: &str, name: &str) -> Option<&'a str> {
        // Resolution has already checked both suffixes against the same
        // snapshot and recorded only a uniquely selected sibling.
        for suffix in ["no", "lno"] {
            let file = sibling(uri, name, suffix);
            if owner.resolved.contains(&file) {
                return self.get(&file).ok()?;
            }
        }
        None
    }
}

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
    file_uri::sibling(uri, module, suffix)
        .unwrap_or_else(|| format!("{}{module}.{suffix}", location(uri).0))
}

// Probe both representations before opening either file, as in
// Modules::load. An inspection failure or a duplicate open URI is
// an error, not evidence that another representation exists.
pub(crate) enum Source {
    Text(String),
    Disk(crate::file_uri::Body),
}

fn resolve(
    uri: &str,
    text: &str,
    previous: Option<&Document>,
    stop: &Interrupt,
    resolved: &mut Vec<String>,
    mut read: impl FnMut(&str) -> Result<Option<Source>, String>,
) -> Result<Modules, String> {
    let local = file_uri::path(uri);
    let base = local
        .as_ref()
        .and_then(|p| p.file_name()?.to_str())
        .unwrap_or_else(|| location(uri).1);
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
            Ok(read(&file)?.map(|body| (file, body)))
        };
        let (file, body) = Modules::choose_module(name, candidate("no")?, candidate("lno")?)?
            .ok_or_else(|| {
                if local.is_some() {
                    format!("cannot find {name}.no or {name}.lno beside {uri}")
                } else {
                    format!("Open {name}.no or {name}.lno to resolve this import")
                }
            })?;
        let body = match body {
            Source::Text(text) => text,
            Source::Disk(cached) => cached.read(&file)?.to_string(),
        };
        resolved.push(file.clone());
        literate::prepare(&file, body).map_err(|e| format!("{file}: {e}"))
    })
}

impl Analysis {
    pub fn resolve(
        self,
        uri: &str,
        mut read: impl FnMut(&str) -> Result<Option<Source>, String>,
        stop: &Interrupt,
        previous: Option<&Document>,
    ) -> Document {
        self.check(
            |text, dependencies, resolved| {
                resolve(uri, text, previous, stop, resolved, |file| {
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

    fn module_owner<'a>(
        &self,
        uri: &str,
        name: &str,
        docs: &'a Docs,
        index: &UriIndex<'a>,
    ) -> Option<(&'a str, &'a Document)> {
        let file = index.module(self, uri, name)?;
        let doc = docs.get(file)?;
        (doc.version.is_some() || file_uri::path(uri).is_some()).then_some((file, doc))
    }

    // A dependency may have been selected before its own check failed.
    // In that case body_start is unset, but only header directives count.
    fn module_operand(&self, i: usize) -> Option<&str> {
        let header = &self.tokens[..i];
        if !header.last()?.is_module_directive() {
            return None;
        }
        let leading = i < self.body_start
            || header
                .split(Token::ends_declaration)
                .all(|line| line.first().is_some_and(Token::is_module_directive));
        leading.then_some(self.tokens[i].text.as_str())
    }

    fn binding<'a>(
        &self,
        uri: &'a str,
        i: usize,
        docs: &'a Docs,
        index: &UriIndex<'a>,
    ) -> Option<Binding<'a>> {
        if let Some(j) = self.tokens[i].local {
            return Some((uri, j));
        }
        let (module, name) = self.external(i)?;
        let (file, owner) = self.module_owner(uri, module, docs, index)?;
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
            let index = UriIndex::new(docs.keys().map(String::as_str));
            let (file, site) = self.binding(uri, i, docs, &index)?;
            let d = docs.get(file)?.decls.iter().find(|d| d.name == site)?;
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
        let index = UriIndex::new(docs.keys().map(String::as_str));
        let token = self.at(msg, p);
        // A module has a location but no declaration token to rename.
        if !refs {
            if let Some(name) = token.and_then(|i| self.module_operand(i)) {
                let Some((file, owner)) = self.module_owner(uri, name, docs, &index) else {
                    return "null".into();
                };
                return format!(
                    r#"[{{"uri":{},"range":{}}}]"#,
                    quote(file),
                    owner.range(0, 0)
                );
            }
        }
        let Some(binding) = token.and_then(|i| self.binding(uri, i, docs, &index)) else {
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
                let def = file == binding.0 && i == binding.1;
                let show = if refs {
                    (!def || include)
                        && doc.binding(file, i, docs, &index).as_ref() == Some(&binding)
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
        let index = UriIndex::new(docs.keys().map(String::as_str));
        let binding = self
            .at(j, p)
            .and_then(|i| self.binding(uri, i, docs, &index))
            .ok_or("No binder here".to_string())?;
        let key = file_uri::normalize(binding.0);
        index.get(&key)?;
        let owner = &docs[binding.0];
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
                if d.binding(file, i, docs, &index).as_ref() != Some(&binding) {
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
            index.get(&file_uri::normalize(file))?;
            edited.push_str(&d.text[cursor..]);
            changes.insert(file.clone(), edited);
            let edits = edits.join(",");
            patches.push(if versioned {
                d.document_change(file, &edits)
            } else {
                format!(r#"{}:[{}]"#, quote(file), edits)
            });
        }
        // Recheck even importers that mention no renamed token. A new
        // short name could mask a formerly inferred parameter there.
        for (file, d) in docs {
            if !changes.contains_key(file) && !d.dependencies.contains(&key) {
                continue;
            }
            if d.diagnostics != "[]" {
                return Err("Resolve diagnostics in affected modules before renaming".to_string());
            }
            let text = changes.get(file).unwrap_or(&d.text);
            let check = Analysis::new(file, text.clone(), d.version).resolve(
                file,
                |name| {
                    let target = index.get(name)?.filter(|uri| {
                        docs[*uri].version.is_some() || file_uri::path(file).is_some()
                    });
                    Ok(target.map(|uri| {
                        Source::Text(changes.get(uri).unwrap_or(&docs[uri].text).clone())
                    }))
                },
                stop,
                Some(d),
            );
            if check.diagnostics != "[]" || check.tokens.len() != d.tokens.len() {
                return Err("Rename would invalidate an affected module".to_string());
            }
            for i in 0..d.tokens.len() {
                let expected = d.external(i).map(|(m, s)| {
                    let label = if d.binding(file, i, docs, &index).as_ref() == Some(&binding) {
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
