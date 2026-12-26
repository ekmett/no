//! Resolve against one snapshot of open buffers and their reachable modules.
//! A binding is identified by its owning URI and declaration token.
use super::*;
use crate::file_uri;
use crate::lf_parse::Modules;

type Docs = HashMap<String, Document>;
type Binding<'a> = (&'a str, usize);

// A checked entry records its entire resolution closure. Navigation-only
// documents record direct edges, so propagate stale imports through those
// edges before reusing any index in an otherwise unchanged parent.
pub(crate) fn invalidated(docs: &Docs, changes: &HashMap<&str, Change>) -> HashSet<String> {
    let mut stale = HashSet::new();
    if changes.is_empty() {
        return stale;
    }
    let mut parents = HashMap::<&str, Vec<&str>>::new();
    let mut work = Vec::new();
    // A sibling can fail only in the presence of an earlier import
    // (e.g. %freeze). Its line numbers can reach a blocked document
    // through an independently successful entry or index.
    let trace_lines = changes.values().any(|c| matches!(c, Change::Lines))
        && docs.values().any(|d| matches!(d.backing, Backing::Blocked));
    let mut moved = Vec::new();
    for (uri, doc) in docs {
        if doc.invalidated(changes) {
            work.push(file_uri::normalize(uri));
        } else if trace_lines
            && doc
                .dependencies
                .iter()
                .any(|u| matches!(changes.get(u.as_str()), Some(Change::Lines)))
        {
            moved.push(file_uri::normalize(uri));
        }
        if doc.recorded_import() {
            for dep in &doc.resolved {
                parents.entry(dep).or_default().push(uri);
            }
        }
    }
    // Visit strong changes first, consuming each edge at most once.
    for (mut queue, lines_only) in [(work, false), (moved, true)] {
        while let Some(uri) = queue.pop() {
            if let Some(importers) = parents.remove(uri.as_str()) {
                queue.extend(importers.into_iter().map(str::to_owned));
            }
            if !lines_only
                || docs
                    .get(&uri)
                    .is_some_and(|d| matches!(d.backing, Backing::Blocked))
            {
                stale.insert(uri);
            }
        }
    }
    stale
}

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
    Disk {
        cached: crate::file_uri::Body,
        record: bool,
    },
}

struct Selected {
    uri: String,
    disk: Option<Rc<str>>,
}

impl Selected {
    fn block(
        &self,
        imports: &[String],
        files: &HashMap<String, Selected>,
        index: &mut Docs,
        stop: &Interrupt,
        message: impl FnOnce() -> String,
    ) {
        let Some(text) = &self.disk else { return };
        if stop.cancelled() || index.contains_key(&self.uri) {
            return;
        }
        let record = Analysis::new(&self.uri, text.to_string(), None).check(stop, |doc, _| {
            doc.backing = Backing::Blocked;
            for dep in imports {
                doc.direct(&self.uri, dep, files);
            }
            Err(message())
        });
        index.insert(self.uri.clone(), record);
    }
}

// A resolution failure carries no LF evidence. Each active ancestor
// has the same failed suffix when resolved against this sibling snapshot.
#[derive(Default)]
struct Failure {
    missing: Option<String>,
    cause: Option<String>,
    chain: Vec<(String, Vec<String>)>,
}

fn missing(name: &str, uri: &str) -> String {
    format!("cannot find {name}.no or {name}.lno beside {uri}")
}

impl Failure {
    fn record(self, files: &HashMap<String, Selected>, index: &mut Docs, stop: &Interrupt) {
        let Some(cause) = self.cause else { return };
        for (i, (name, imports)) in self.chain.iter().enumerate() {
            if stop.cancelled() {
                return;
            }
            let file = &files[name];
            file.block(imports, files, index, stop, || {
                // Only materialize the path when this closed file needs a diagnostic.
                let mut message = String::new();
                for (child, _) in self.chain[..i].iter().rev() {
                    message.push_str(child);
                    message.push_str(": ");
                }
                match &self.missing {
                    Some(dep) => message.push_str(&missing(dep, &file.uri)),
                    None => message.push_str(&cause),
                }
                message
            });
        }
    }
}

fn resolve(
    uri: &str,
    text: &str,
    previous: Option<&Document>,
    stop: &Interrupt,
    resolved: &mut Vec<String>,
    mut selected: Option<(&mut HashMap<String, Selected>, &mut Docs)>,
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
    let prior = previous.and_then(Document::modules).unwrap_or(&empty);
    let recording = selected.is_some();
    let mut failure = Failure::default();
    let mut failed_probe = false;
    let module = |name: &str| {
        // Both names are dependencies, including the missing alternative.
        // Opening a second representation must invalidate the old import.
        let mut candidate = |suffix| -> Result<_, String> {
            if stop.cancelled() {
                return Err("LF check cancelled".into());
            }
            let file = sibling(uri, name, suffix);
            let entry = read(&file).inspect_err(|_| failed_probe = true)?;
            Ok(entry.map(|body| (file, body)))
        };
        let (file, body) = Modules::choose_module(name, candidate("no")?, candidate("lno")?)?
            .ok_or_else(|| {
                if local.is_some() {
                    failure.missing = Some(name.to_string());
                    missing(name, uri)
                } else {
                    format!("Open {name}.no or {name}.lno to resolve this import")
                }
            })?;
        let (body, disk) = match body {
            Source::Text(text) => (text, None),
            Source::Disk { cached, record } => {
                let raw = cached.read(&file)?;
                (raw.to_string(), record.then_some(raw))
            }
        };
        if let Some((files, _)) = &mut selected {
            files.insert(
                name.to_owned(),
                Selected {
                    uri: file.clone(),
                    disk,
                },
            );
        }
        resolved.push(file.clone());
        literate::prepare(&file, body).map_err(|e| format!("{file}: {e}"))
    };
    if !recording {
        return prior.revision(stem, text, module);
    }
    let result = prior.revision_observed(stem, text, module, |name, imports, cause| {
        failure.cause.get_or_insert_with(|| cause.to_owned());
        failure.chain.push((name.to_owned(), imports.to_vec()));
    });
    // A failed probe may not have consulted both suffixes.
    if failed_probe {
        return result;
    }
    if let Some((files, index)) = selected {
        failure.record(files, index, stop);
    }
    result
}

impl Document {
    fn direct(&mut self, file: &str, dep: &str, files: &HashMap<String, Selected>) {
        if let Some(target) = files.get(dep) {
            self.resolved.push(target.uri.clone());
        }
        for ext in ["no", "lno"] {
            self.dependencies.push(sibling(file, dep, ext));
        }
    }
}

impl Analysis {
    pub fn resolve(
        self,
        uri: &str,
        read: impl FnMut(&str) -> Result<Option<Source>, String>,
        stop: &Interrupt,
        previous: Option<&Document>,
    ) -> Document {
        self.with_imports(uri, read, stop, previous, None)
    }

    pub fn resolve_recording(
        self,
        uri: &str,
        read: impl FnMut(&str) -> Result<Option<Source>, String>,
        stop: &Interrupt,
        previous: Option<&Document>,
        index: &mut Docs,
    ) -> Document {
        self.with_imports(uri, read, stop, previous, Some(index))
    }

    fn with_imports(
        self,
        uri: &str,
        mut read: impl FnMut(&str) -> Result<Option<Source>, String>,
        stop: &Interrupt,
        previous: Option<&Document>,
        mut index: Option<&mut Docs>,
    ) -> Document {
        self.check(stop, |doc, parser| {
            let mut files = HashMap::new();
            let modules = resolve(
                uri,
                doc.literate.as_ref().map_or(&doc.text, |l| &l.source),
                previous,
                stop,
                &mut doc.resolved,
                index.as_deref_mut().map(|docs| (&mut files, docs)),
                |file| {
                    // Record even failed lookups. Opening a missing sibling
                    // can expose further imports on the next check.
                    doc.dependencies.push(file.to_owned());
                    read(file)
                },
            )?;
            let modules = Rc::new(modules);
            doc.backing = Backing::Entry(modules.clone());
            let prior = previous.and_then(|d| d.prefix.as_ref());
            // Entirely open or already indexed closures need no observations.
            let Some(index) = index.filter(|docs| {
                files
                    .values()
                    .any(|f| f.disk.is_some() && !docs.contains_key(&f.uri))
            }) else {
                return Prefix::prepare_after(parser, &modules, stop, prior);
            };
            Prefix::prepare_recording(
                parser,
                &modules,
                stop,
                prior,
                Some(&mut |name, kernel, mut unit, decls| {
                    let file = &files[name];
                    let Some(text) = &file.disk else { return };
                    if index.contains_key(&file.uri) || stop.cancelled() {
                        return;
                    }
                    let (mut doc, valid) = Document::blank(&file.uri, text.to_string(), None);
                    if valid.is_err() {
                        return;
                    }
                    doc.backing = Backing::Indexed;
                    // Entry documents track the entire import closure.
                    // Indexes retain only direct edges, even in a long chain.
                    for header in unit.tokens[..unit.at].windows(2) {
                        if header[0].text == "%import" {
                            doc.direct(&file.uri, &header[1].text, &files);
                        }
                    }
                    let pass = Pass::Import(name, kernel, decls.into_iter());
                    let indexed = Self::index(doc, &mut unit, pass, stop);
                    index.insert(file.uri.clone(), indexed);
                }),
            )
            .map_err(|error| {
                error.record(|name, imports, message| {
                    files[name].block(imports, &files, index, stop, || message.to_owned());
                })
            })
        })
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
        let mut edited_keys = Vec::new();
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
            let file_key = file_uri::normalize(file);
            index.get(&file_key)?;
            edited_keys.push(file_key);
            edited.push_str(&d.text[cursor..]);
            changes.insert(file.clone(), edited);
            let edits = edits.join(",");
            patches.push(if versioned {
                d.document_change(file, &edits)
            } else {
                format!(r#"{}:[{}]"#, quote(file), edits)
            });
        }
        // Check the whole affected closure, even importers with no edit.
        // A new short name can change a binding in a dependency.
        let affected = invalidated(
            docs,
            &edited_keys
                .iter()
                .map(|file| (file.as_str(), Change::Tokens))
                .collect(),
        );
        for (file, d) in docs {
            if !changes.contains_key(file) && !affected.contains(&file_uri::normalize(file)) {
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
