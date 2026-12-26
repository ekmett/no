//! A batch reads only siblings requested by the LF resolver. The same
//! body (including a failed lookup) is used throughout the transaction.
use super::{diagnostics, Analysis, Change, HashMap, HashSet, Interrupt, Server};
use crate::editor::{invalidated, Document, Source, UriIndex};
use crate::file_uri::{self, normalize, Body, Stamp};
use std::collections::VecDeque;
use std::rc::Rc;

#[derive(Clone)]
pub(super) struct File {
    stamp: Result<Option<Stamp>, String>,
    body: Body,
}

impl File {
    fn source(&self, record: bool) -> Result<Option<Source>, String> {
        match &self.stamp {
            Ok(Some(_)) => Ok(Some(Source::Disk {
                cached: self.body.clone(),
                record,
            })),
            Ok(None) => Ok(None),
            Err(error) => Err(error.clone()),
        }
    }
}

impl Server {
    pub(super) fn source(&self, uri: &str) -> Option<(i32, &str)> {
        match self.changes.get(uri) {
            Some((v, source)) => source.as_deref().map(|s| (*v, s)),
            None => self
                .docs
                .get(uri)
                .and_then(|d| Some((d.version?, d.text.as_str()))),
        }
    }

    // Rebuild a full checking context only for operations that need it.
    // Use exactly the snapshot that supplied the binding locations.
    pub(super) fn check_index(&self, uri: &str, doc: &Document, stop: &Interrupt) -> Document {
        let names = UriIndex::new(self.docs.keys().map(String::as_str));
        Analysis::new(uri, doc.text.clone(), None).resolve(
            uri,
            |key| {
                Ok(names
                    .get(key)?
                    .map(|file| Source::Text(self.docs[file].text.clone())))
            },
            stop,
            None,
        )
    }

    pub(super) fn update(
        &mut self,
        uri: String,
        version: i32,
        text: Option<String>,
        stop: &Interrupt,
    ) -> Vec<String> {
        self.changes.insert(uri, (version, text));
        self.refresh(stop, false)
    }

    pub(super) fn refresh(&mut self, stop: &Interrupt, force: bool) -> Vec<String> {
        // A superseding edit must not lose an explicit save/watch signal.
        self.force |= force;
        if stop.cancelled()
            || (!self.force
                && self.changes.is_empty()
                && self
                    .disk
                    .iter()
                    .all(|(uri, file)| stop.cancelled() || file_uri::stamp(uri) == file.stamp))
        {
            return vec![];
        }
        self.publish(stop, |s, file| s.source(file).map(|(_, t)| t.to_owned()))
    }

    pub(super) fn publish(
        &mut self,
        stop: &Interrupt,
        mut read: impl FnMut(&Self, &str) -> Option<String>,
    ) -> Vec<String> {
        // Preserve the client's URI for responses but compare file identities
        // in the same spelling as the resolver's dependency lists.
        let mut roots = self
            .docs
            .iter()
            .filter(|(uri, d)| d.version.is_some() && !self.changes.contains_key(*uri))
            .map(|(uri, _)| uri.clone())
            .collect::<Vec<_>>();
        roots.sort();
        let mut edits: Vec<_> = self
            .changes
            .iter()
            .map(|(uri, (v, s))| (uri, normalize(uri), *v, s))
            .collect();
        edits.sort_by_key(|(uri, ..)| *uri);
        let mut notices = Vec::new();
        let mut parsed = HashMap::new();
        let mut changes = HashMap::new();
        let mut open = Vec::new();
        for (uri, key, version, source) in &edits {
            if stop.cancelled() {
                return vec![];
            }
            let change = if let Some(text) = source {
                let input = Analysis::new(uri, text.clone(), *version);
                let change = self
                    .docs
                    .get(*uri)
                    .filter(|d| d.version.is_some())
                    .map_or(Change::Tokens, |d| input.change(d));
                open.push((*uri).clone());
                parsed.insert(uri.as_str(), input);
                change
            } else {
                notices.push(diagnostics(uri, *version, "[]"));
                Change::Tokens
            };
            if changes.insert(key.as_str(), change).is_some() {
                changes.insert(key, Change::Tokens);
            }
        }
        open.extend(roots);
        let overlays = UriIndex::new(open.iter().map(String::as_str));
        let local_roots = open.iter().any(|uri| file_uri::path(uri).is_some());
        let mut disk = HashMap::new();
        for (uri, old) in &self.disk {
            if stop.cancelled() {
                return vec![];
            }
            if !local_roots || !matches!(overlays.get(uri), Ok(None)) {
                continue;
            }
            let stamp = file_uri::stamp(uri);
            if stamp != old.stamp {
                changes.insert(uri.as_str(), Change::Tokens);
            } else if !self.force && old.body.loaded().is_some() {
                disk.insert(uri.clone(), old.clone());
                continue;
            }
            disk.insert(
                uri.clone(),
                File {
                    stamp,
                    body: Body::default(),
                },
            );
        }
        // With unchanged metadata a save can still signal new bytes.
        // Compare only previously selected files. If availability changed,
        // let the resolver choose between extensions before any read.
        if self.force {
            let stable = changes.is_empty();
            for (uri, old) in &self.disk {
                if stop.cancelled() {
                    return vec![];
                }
                if let (Some(prior), Some(file)) = (old.body.loaded(), disk.get(uri)) {
                    if !stable || file.body.read(uri) != *prior {
                        changes.insert(uri.as_str(), Change::Tokens);
                    }
                }
            }
        }

        // Only a selected sibling gets a document. Both possible
        // extensions remain watched even when the import is ambiguous.
        let stale = invalidated(&self.docs, &changes);
        let mut indexed = HashMap::<String, Document>::new();
        let mut batch = HashMap::new();
        let mut watched = HashSet::new();
        let mut reachable: HashSet<_> = open.iter().cloned().collect();
        let mut queue: VecDeque<(_, Option<Rc<str>>)> =
            open.iter().map(|uri| (uri.clone(), None)).collect();
        while let Some((uri, body)) = queue.pop_front() {
            if stop.cancelled() {
                return vec![];
            }
            let local = file_uri::path(&uri).is_some();
            let (version, text) = match &body {
                Some(source) => (None, source.as_ref()),
                None => {
                    let (v, text) = self.source(&uri).expect("queued open document");
                    (Some(v), text)
                }
            };
            let old = self.docs.get(&uri);
            let edited = version.is_some() && self.changes.contains_key(&uri);
            let changed = edited
                || old.is_none_or(|d| d.version != version)
                || version.is_none() && changes.contains_key(uri.as_str());
            if changed || stale.contains(&normalize(&uri)) {
                // Open documents always receive an independent editor check.
                // A closed sibling may have a navigation index from a successful
                // check or a diagnostic from the same failed resolution path.
                let doc = if let Some(doc) = indexed
                    .remove(&uri)
                    .filter(|doc| version.is_none() && doc.recorded_import())
                {
                    doc
                } else {
                    let mut input = parsed
                        .remove(uri.as_str())
                        .unwrap_or_else(|| Analysis::new(&uri, text.to_owned(), version));
                    // A prefix is only an optimization. Cancellation can cost
                    // a cache hit but must not publish a partial document graph.
                    if let Some(old) = self.docs.get_mut(&uri).filter(|_| changed) {
                        input.resume(old, &changes);
                    }
                    let old = self.docs.get(&uri);
                    input.resolve_recording(
                        &uri,
                        |key| {
                            if let Some(file) = overlays.get(key)? {
                                return Ok(read(self, file).map(Source::Text));
                            }
                            if !local {
                                return Ok(None);
                            }
                            disk.entry(key.to_owned())
                                .or_insert_with(|| File {
                                    stamp: file_uri::stamp(key),
                                    body: Body::default(),
                                })
                                .source(
                                    !self.docs.contains_key(key)
                                        || changes.contains_key(key)
                                        || stale.contains(key),
                                )
                        },
                        stop,
                        old,
                        &mut indexed,
                    )
                };
                let old = self.docs.get(&uri);

                if edited
                    || old
                        .filter(|d| d.version.is_some() == version.is_some())
                        .map_or("[]", |d| d.diagnostics.as_str())
                        != doc.diagnostics
                {
                    notices.push(diagnostics(&uri, version, &doc.diagnostics));
                }
                batch.insert(uri.clone(), doc);
            }
            let doc = batch.get(&uri).unwrap_or_else(|| &self.docs[&uri]);
            if local {
                watched.extend(doc.dependencies.iter().cloned());
                for key in &doc.resolved {
                    if let Some(Ok(body)) = disk.get(key).and_then(|f| f.body.loaded()) {
                        if reachable.insert(key.clone()) {
                            queue.push_back((key.clone(), Some(body.clone())));
                        }
                    }
                }
            }
        }
        if stop.cancelled() {
            return vec![];
        }
        // Discard the now-unreachable slice, including negative watches.
        self.docs.retain(|uri, d| {
            let keep = reachable.contains(uri);
            if !keep && d.version.is_none() && d.diagnostics != "[]" {
                notices.push(diagnostics(uri, None, "[]"));
            }
            keep
        });
        disk.retain(|uri, _| watched.contains(uri));
        self.disk = disk;
        self.docs.extend(batch);
        self.changes.clear();
        self.force = false;
        notices
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn import_indexes_follow_transitive_changes() {
        let dir = std::env::temp_dir().join(format!("no-lsp-index-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let uri = |name| file_uri::name(&dir.join(name)).unwrap();
        let entry = uri("entry.no");
        let top = uri("top.no");
        let middle = uri("middle.no");
        let leaf = uri("leaf.no");
        let source = "%import middle\nid : nat -o nat = x => x\nn = id middle::n";
        fs::write(dir.join("leaf.no"), "n = 1").unwrap();
        fs::write(dir.join("middle.no"), "%import leaf\nn = leaf::n").unwrap();
        fs::write(dir.join("top.no"), source).unwrap();
        let live = Interrupt::default();
        let mut s = Server::default();
        s.update(
            entry.clone(),
            1,
            Some("%import top\nx = top::n".into()),
            &live,
        );
        assert_eq!(s.docs[&entry].diagnostics, "[]");
        for key in [&top, &middle, &leaf] {
            assert!(s.docs[key].is_index(), "{key}");
        }
        assert!(!s.docs[&top].dependencies.contains(&leaf));

        // A checked edit must use the published snapshot, even if the
        // next refresh will discover a change on disk.
        fs::write(dir.join("leaf.no"), "n : type").unwrap();
        let full = s.check_index(&top, &s.docs[&top], &live);
        assert!(!full.is_index());
        assert_eq!(full.diagnostics, "[]");
        assert_eq!(full.symbols(), s.docs[&top].symbols());
        s.refresh(&live, false);
        assert!(!s.docs[&top].is_index());
        assert!(s.docs[&top].diagnostics.contains("type mismatch"));
        assert!(s.docs[&entry].diagnostics.contains("type mismatch"));

        fs::write(dir.join("leaf.no"), "n = 2").unwrap();
        s.refresh(&live, false);
        assert_eq!(s.docs[&entry].diagnostics, "[]");
        assert_eq!(s.docs[&top].diagnostics, "[]");
        s.update(top.clone(), 3, Some(source.into()), &live);
        assert_eq!(s.docs[&top].version, Some(3));
        assert!(!s.docs[&top].is_index());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn blocked_imports_agree_with_independent_entry_checks() {
        let dir = std::env::temp_dir().join(format!("no-lsp-blocked-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let uri = |name: &str| file_uri::name(&dir.join(name)).unwrap();
        let live = Interrupt::default();
        let mut s = Server::default();
        let leaf = uri("leaf.no");
        fs::write(dir.join("empty.no"), "").unwrap();
        let mut dep = "leaf".to_owned();
        let mut chain = Vec::new();
        for i in 0..16 {
            let file = format!("level{i}.no");
            let text = format!("%import empty\n%import {dep}\nid : nat -o nat = x => x");
            fs::write(dir.join(&file), text).unwrap();
            chain.push(uri(&file));
            dep = format!("level{i}");
        }
        let check = |s: &Server| {
            for key in &chain {
                let doc = &s.docs[key];
                let cold = Analysis::new(key, doc.text.clone(), None).resolve(
                    key,
                    |k| match s.source(k) {
                        Some((_, text)) => Ok(Some(Source::Text(text.into()))),
                        None => Ok(file_uri::read(k)?.map(Source::Text)),
                    },
                    &live,
                    None,
                );
                assert_eq!(doc.diagnostics, cold.diagnostics, "{key}");
                assert_eq!(doc.symbols(), cold.symbols(), "{key}");
                assert!(doc.recorded_import() && !doc.is_index());
            }
        };
        s.update(
            uri("main.no"),
            1,
            Some(format!("%import {dep}\nx = {dep}::id 1")),
            &live,
        );
        check(&s);
        s.update(leaf.clone(), 1, Some("x = ?".into()), &live);
        check(&s);
        s.update(leaf.clone(), 2, Some("x = 1".into()), &live);
        assert!(chain.iter().all(|key| s.docs[key].is_index()));

        // The unopened alternative causes ambiguity. Rechecking against
        // just the loaded documents would overlook it and allow a rename.
        let alternative = dir.join("leaf.lno");
        fs::write(&alternative, "> x = 2").unwrap();
        s.refresh(&live, false);
        check(&s);
        let req = crate::json::Json::parse(&format!(
            r#"{{"textDocument":{{"uri":"{}"}},
                "position":{{"line":2,"character":18}},"newName":"arg"}}"#,
            chain[0]
        ))
        .unwrap();
        let rename = |s: &Server| s.query("textDocument/rename", &req, req.root, true, &live);
        assert!(rename(&s).is_err());
        fs::remove_file(alternative).unwrap();
        s.refresh(&live, false);
        assert!(rename(&s).is_ok());
        s.update(leaf, 2, None, &live);
        check(&s);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn import_refusals_depend_on_the_exact_checked_prefix() {
        let dir = std::env::temp_dir().join(format!("no-lsp-refusal-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let uri = |name: &str| file_uri::name(&dir.join(format!("{name}.no"))).unwrap();
        let live = Interrupt::default();
        let mut s = Server::default();
        for (name, text) in [
            ("base", "p : nat -> type"),
            ("guard", "%import base\n%freeze base::p"),
            ("both", "%import guard\n%import middle"),
            ("short", "%import middle"),
            ("diamond", "%import guard\n%import middle\n%import short"),
        ] {
            fs::write(dir.join(format!("{name}.no")), text).unwrap();
        }
        let check = |s: &Server| {
            for (key, doc) in &s.docs {
                let cold = Analysis::new(key, doc.text.clone(), doc.version).resolve(
                    key,
                    |k| match s.source(k) {
                        Some((_, text)) => Ok(Some(Source::Text(text.into()))),
                        None => Ok(file_uri::read(k)?.map(Source::Text)),
                    },
                    &live,
                    None,
                );
                assert_eq!(doc.diagnostics, cold.diagnostics, "{key}");
                assert_eq!(doc.symbols(), cold.symbols(), "{key}");
            }
        };
        let leaf = "%import base\nextra : base::p 3";
        s.update(uri("leaf"), 1, Some(leaf.into()), &live);
        s.update(uri("middle"), 1, Some("%import leaf".into()), &live);
        s.update(
            uri("main"),
            1,
            Some("%import both\n%import diamond".into()),
            &live,
        );
        check(&s);
        for name in ["both", "diamond"] {
            let doc = &s.docs[&uri(name)];
            assert!(doc.recorded_import() && !doc.is_index());
            assert!(doc.diagnostics.contains("frozen"));
            assert!(!doc.dependencies.contains(&uri("leaf")));
        }
        for name in ["short", "middle", "leaf"] {
            assert_eq!(s.docs[&uri(name)].diagnostics, "[]");
        }

        // The failing declaration moved through an independently successful
        // open importer. Only the blocked ancestors need a new import error.
        s.update(uri("leaf"), 2, Some(format!("\n{leaf}")), &live);
        check(&s);
        s.update(uri("guard"), 1, Some("%import base\ntag = 0".into()), &live);
        check(&s);
        assert!(s.docs.values().all(|d| d.diagnostics == "[]"));
        s.update(uri("guard"), 1, None, &live);
        check(&s);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn refresh_publishes_one_consistent_disk_revision() {
        let dir = std::env::temp_dir().join(format!("no-lsp-revision-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let uri = |name| file_uri::name(&dir.join(name)).unwrap();
        let entry = uri("entry.no");
        let dep = uri("dep.no");
        let leaf = uri("leaf.no");
        let live = Interrupt::default();
        let mut s = Server::default();
        fs::write(dir.join("dep.no"), "%import leaf\nx = leaf::n").unwrap();
        s.update(leaf.clone(), 1, Some("n = 1".into()), &live);
        s.update(
            entry.clone(),
            1,
            Some("%import dep\ny : nat = dep::x".into()),
            &live,
        );
        assert_eq!(s.docs[&entry].diagnostics, "[]");
        assert_eq!(s.docs[&dep].version, None);
        assert!(!s.disk.contains_key(&leaf));
        let original = s.disk[&dep].body.read(&dep).unwrap();
        let input = s.docs[&entry].text.as_ptr();
        for _ in 0..2 {
            assert!(s.refresh(&live, false).is_empty());
            let cached = s.disk[&dep].body.loaded().unwrap().as_ref().unwrap();
            assert!(Rc::ptr_eq(&original, cached));
            assert_eq!(s.docs[&entry].text.as_ptr(), input);
        }

        // Stop after reading the new disk bytes but before processing
        // the overlaid leaf. Neither snapshot nor diagnostics may escape.
        fs::write(dir.join("dep.no"), "%import leaf\nx : type").unwrap();
        let stop = Interrupt::default();
        stop.cancel();
        assert!(s.refresh(&stop, true).is_empty());
        let stop = Interrupt::default();
        assert!(s
            .publish(&stop, |_, file| {
                assert_eq!(file, leaf);
                stop.cancel();
                None
            })
            .is_empty());
        assert!(stop.cancelled() && s.force);
        assert_eq!(&s.docs[&dep].text, original.as_ref());
        assert_eq!(s.docs[&entry].diagnostics, "[]");
        assert!(Rc::ptr_eq(
            &original,
            s.disk[&dep].body.loaded().unwrap().as_ref().unwrap()
        ));

        let changes = s.refresh(&live, false);
        assert_eq!(changes.len(), 1);
        assert!(!s.force);
        assert_ne!(s.docs[&entry].diagnostics, "[]");
        assert!(s.refresh(&live, false).is_empty());

        // Closing an overlay exposes the invalid disk bytes. The missing
        // alternate remains watched even when the first read failed.
        let plain = dir.join("leaf.no");
        let book = dir.join("leaf.lno");
        fs::write(&plain, [0xff]).unwrap();
        let closed = s.update(leaf.clone(), 1, None, &live);
        assert_eq!(closed[0], diagnostics(&leaf, 1, "[]"));
        assert!(s.docs[&dep].diagnostics.contains("cannot read"));
        assert!(!s.docs.contains_key(&leaf));
        fs::write(&book, "> n = 2").unwrap();
        s.refresh(&live, true);
        assert!(s.docs[&entry].diagnostics.contains("ambiguous"));
        assert!(s.disk[&leaf].body.loaded().is_none());
        assert!(s.disk[&uri("leaf.lno")].body.loaded().is_none());
        // A duplicate overlay has no unique identity. Report that error
        // before choosing a representation of the imported module.
        let alias = leaf.replacen("file://", "file://localhost", 1);
        for path in [&leaf, &alias] {
            s.update(path.clone(), 1, Some("n = 4".into()), &live);
        }
        assert!(s.docs[&entry].diagnostics.contains("Multiple open buffers"));
        for path in [alias, leaf.clone()] {
            s.update(path, 1, None, &live);
        }
        fs::remove_file(&book).unwrap();
        fs::write(plain, "n = 3").unwrap();
        s.refresh(&live, false);
        assert_eq!(s.docs[&dep].diagnostics, "[]");
        assert_eq!(s.docs[&leaf].version, None);

        // A URI with a query has no local backing even if dropping the
        // query would produce the same directory as the valid root.
        let virtual_uri = format!("{entry}?preview");
        s.update(virtual_uri.clone(), 1, Some("%import leaf".into()), &live);
        assert!(s.docs[&virtual_uri].diagnostics.contains("Open leaf.no"));
        // The remaining unrelated open file retains no disk reachability.
        s.update(entry, 1, None, &live);
        assert!(!s.docs.contains_key(&dep));
        assert!(s.disk.is_empty());
        fs::remove_dir_all(dir).unwrap();
    }
}
