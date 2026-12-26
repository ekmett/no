//! A module is a sibling .no or .lno file. Resolve an immutable snapshot first.
//! Only the checker can turn it into an in-process checked interface.
//! Certificates supply terms only, never paths, dependencies or imports.
use super::{ident, Id, Kernel, Parser, Scope, Token};
use crate::frontend::Program;
use crate::lf::{Interrupt, Mark, Relocation};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;

#[derive(Clone, Default, Eq, PartialEq)]
struct Header {
    imports: Vec<String>,
    opens: Vec<String>,
}

impl Token {
    pub fn is_module_directive(&self) -> bool {
        matches!(self.text.as_str(), "%import" | "%open")
    }
}

fn header(p: &mut Parser) -> Result<Header, String> {
    let mut h = Header::default();
    // Keep declaration order in the header, and index each import by
    // name and whether it has been opened.
    let mut opened = HashMap::new();
    while p.tokens[p.at].is_module_directive() {
        let line = p.tokens[p.at].line;
        let open = p.peek() == "%open";
        p.at += 1;
        let context = |err: String| format!("line {line}: {err}");
        let name = p.name().map_err(context)?;
        p.expect(".").map_err(context)?;
        let duplicate = if open {
            let Some(seen) = opened.get_mut(&name) else {
                return Err(format!("line {line}: import {name} before opening it"));
            };
            std::mem::replace(seen, true)
        } else {
            opened.insert(name.clone(), false).is_some()
        };
        if duplicate {
            return Err(format!(
                "line {line}: duplicate module directive for {name}"
            ));
        }
        let names = if open { &mut h.opens } else { &mut h.imports };
        names.push(name);
    }
    Ok(h)
}

#[derive(Clone, Default)]
pub struct Modules {
    entry: Header,
    files: Vec<Arc<File>>,
}

#[derive(Eq, PartialEq)]
struct File {
    name: String,
    text: String,
    header: Header,
    start: usize,
}

impl File {
    // The verifier and CLI instantiate this loop with an empty callback.
    fn declarations(
        &self,
        unit: &mut Parser,
        k: &mut Kernel,
        mut record: impl FnMut(&mut Parser, &Kernel),
    ) -> Result<bool, String> {
        let name = &self.name;
        let mut plain = true;
        while !unit.peek().is_empty() {
            let line = unit.tokens[unit.at].line;
            match unit.peek() {
                "%check" => (),
                "%use" | "%data" | "%mode" | "%terminates" | "%block" | "%worlds"
                | "%apply" | "%freeze" | "%covers" | "%class" | "%instance" => plain = false,
                token if ident(token) => (),
                _ => return Err(format!(
                    "{} line {}: imported files accept LF declarations, classes, instances, %use, modes, orders, context schemas and %check",
                    name, line
                )),
            }
            unit.decl(k)
                .map_err(|e| format!("{} line {}: {}", name, line, e))?;
            record(unit, k);
        }
        Ok(plain)
    }
}

// Visibility is direct, but arena addresses, modes and termination
// orders depend on the whole checked prefix, including private imports.
struct Interface {
    file: Arc<File>,
    names: Arc<Vec<String>>,
    objects: Vec<Id>,
    plain: bool,
    before: Mark,
    after: Mark,
}

#[derive(Default, Clone)]
pub(super) struct History(Vec<Arc<Interface>>);

// A changed or reordered sibling can move a module's own addresses.
// A dependency is stable after the shared prefix only if
// its old addresses have been translated or checked against fresh ones.
// Stop at the first ambient command in either suffix, since it could
// affect even a file which does not import the changed module.
struct Siblings<'a> {
    kernel: &'a Kernel,
    moved: Relocation,
    stable: HashSet<&'a str>,
    files: HashMap<&'a str, (&'a Interface, bool)>,
}

impl Siblings<'_> {
    // Retain the actual check, including its costs, scope and objects.
    // Only clients may use an exact correspondence.
    fn compare(&mut self, k: &Kernel, name: &str, before: Mark, names: &[String], objects: &[Id]) {
        let Some(&(prior, true)) = self.files.get(name) else {
            return;
        };
        if prior.names.as_slice() == names
            && k.backdate(
                self.kernel,
                &mut self.moved,
                (prior.before, prior.after),
                before,
                prior.objects.iter().copied(),
                objects,
            )
            .is_some()
        {
            self.stable.insert(prior.file.name.as_str());
        }
    }
}

#[derive(Default)]
struct Start<'a> {
    history: History,
    siblings: Option<Siblings<'a>>,
}

impl History {
    fn reuse<'a>(
        &'a self,
        next: &Modules,
        kernel: &'a Kernel,
        stop: Option<&Interrupt>,
    ) -> Option<(Kernel, Start<'a>)> {
        let n = self
            .0
            .iter()
            .zip(&next.files)
            .take_while(|(old, new)| old.file.as_ref() == new.as_ref())
            .count();
        let common = &self.0[..n];
        let mark = common.last().map_or(self.0.first()?.before, |m| m.after);
        let mut start = Start {
            history: Self(common.to_vec()),
            siblings: None,
        };
        if n < self.0.len() && n < next.files.len() {
            let stable: HashSet<_> = common.iter().map(|m| m.file.name.as_str()).collect();
            let mut files: HashMap<_, _> = self.0[n..]
                .iter()
                .take_while(|m| m.plain)
                .map(|m| (m.file.name.as_str(), (m.as_ref(), false)))
                .collect();
            // A fresh leaf has no client for a comparison to help.
            for file in &next.files[n..] {
                for dep in &file.header.imports {
                    if let Some((_, used)) = files.get_mut(dep.as_str()) {
                        *used = true;
                    }
                }
            }
            start.siblings = Some(Siblings {
                kernel,
                moved: Relocation::new(mark),
                stable,
                files,
            });
        }
        Some((kernel.fork_at(mark, stop), start))
    }
}

/// A revision belongs to one resolved source graph and this checker. Forks
/// start with the same arena and remaining fuel, with no discovery state.
/// Only the imports are checked here. Each entry body and proof is new.
#[derive(Clone)]
pub struct CheckedImports<'a> {
    source: &'a Modules,
    kernel: Kernel,
    scope: Scope,
    history: History,
    budget: usize,
}

impl CheckedImports<'_> {
    /// Check a new import revision under the same step limit. The old
    /// revision remains available even when the new declarations fail.
    pub fn recheck<'next>(&self, next: &'next Modules) -> Result<CheckedImports<'next>, String> {
        let Some((kernel, history)) = self.history.reuse(next, &self.kernel, None) else {
            return next.checked(self.budget);
        };
        next.verify(kernel, history, self.budget)
    }

    pub(super) fn enter(self, source: &str) -> Result<(Parser, Kernel), String> {
        let mut input = Parser::new(source)?;
        self.source.check_header(&mut input)?;
        input.scope = self.scope;
        Ok((input, self.kernel))
    }
}

/// An editor error may identify a failed slot in this resolved postorder.
/// It carries no checked interface and cannot seed another check.
pub struct ImportFailure<'a> {
    message: String,
    failed: Option<(&'a Modules, usize)>,
}

impl From<ImportFailure<'_>> for String {
    fn from(error: ImportFailure<'_>) -> Self {
        error.message
    }
}

impl From<String> for ImportFailure<'_> {
    fn from(message: String) -> Self {
        Self {
            message,
            failed: None,
        }
    }
}

impl ImportFailure<'_> {
    /// Visit sibling entries that would check exactly the same imports
    /// through the refusal, under the same editor settings and snapshot.
    pub fn record(self, mut blocked: impl FnMut(&str, &[String], &str)) -> String {
        let Some((graph, failed)) = self.failed else {
            return self.message;
        };
        let end = failed + 1;
        let mut prior = HashMap::with_capacity(graph.files.len());
        for (j, file) in graph.files.iter().enumerate() {
            // The walk must start with at least 'need' modules done.
            // Each child extends that prefix up to its own slot. Only
            // gaps not already covered by an earlier child matter.
            let mut need = 0;
            let mut covered = 0;
            for name in &file.header.imports {
                let (extent, required) = prior[name.as_str()];
                if required > covered {
                    need = need.max(required);
                }
                covered = covered.max(extent);
            }
            if j.min(end) > covered {
                need = need.max(j.min(end));
            }
            prior.insert(file.name.as_str(), ((j + 1).min(end), need));
            // The failing file's own entry body has different rules.
            if j > failed && need == 0 {
                blocked(&file.name, &file.header.imports, &self.message);
            }
        }
        self.message
    }
}

struct Exports {
    interface: Arc<Interface>,
    // Transient: never part of the reusable checked interface.
    program: Program,
}

struct Loaded {
    by_name: HashMap<String, Exports>,
    history: History,
    projection: usize,
}
impl Modules {
    /// Decode an LF source file. Proofs and other data are read separately.
    pub fn read_source(path: impl AsRef<Path>) -> Result<String, String> {
        let path = path.as_ref();
        let raw = std::fs::read_to_string(path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        crate::literate::prepare_path(path, raw).map_err(|e| format!("{}: {e}", path.display()))
    }

    /// Files and editor buffers share a module namespace. An import
    /// names the stem only, so neither representation takes precedence.
    pub fn choose_module<A>(
        name: &str,
        plain: Option<A>,
        literate: Option<A>,
    ) -> Result<Option<A>, String> {
        if plain.is_some() && literate.is_some() {
            return Err(format!(
                "ambiguous module {name}: both {name}.no and {name}.lno exist"
            ));
        }
        Ok(plain.or(literate))
    }

    /// Resolve siblings of an entry already decoded by [Self::read_source].
    pub fn load(path: &str, text: &str) -> Result<Self, String> {
        let file = Path::new(path);
        let dir = file
            .parent()
            .ok_or("missing source directory".to_string())?;
        let root = file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        Self::resolve(root, text, |name| {
            let candidate = |suffix: &str| {
                let path = dir.join(format!("{name}.{suffix}"));
                path.try_exists()
                    .map_err(|e| format!("cannot inspect {}: {e}", path.display()))
                    .map(|found| found.then_some(path))
            };
            let path = Self::choose_module(name, candidate("no")?, candidate("lno")?)?.ok_or_else(
                || format!("cannot read module {name}: expected {name}.no or {name}.lno"),
            )?;
            Self::read_source(path)
        })
    }

    /// In-memory roots and callbacks supply already decoded LF source.
    pub fn resolve(
        root: &str,
        text: &str,
        read: impl FnMut(&str) -> Result<String, String>,
    ) -> Result<Self, String> {
        Self::default().revision(root, text, read)
    }

    /// Resolve every dependency again. An unchanged file can reuse its
    /// parsed header even when an import of its own needs rechecking.
    pub fn revision(
        &self,
        root: &str,
        text: &str,
        read: impl FnMut(&str) -> Result<String, String>,
    ) -> Result<Self, String> {
        self.revision_observed(root, text, read, |_, _, _| {})
    }

    /// For a fixed snapshot of siblings, report each ancestor of a
    /// failed read or parse, innermost first. Include only dependencies
    /// consulted before the fault. Cycles depend on the entry path.
    pub fn revision_observed(
        &self,
        root: &str,
        text: &str,
        mut read: impl FnMut(&str) -> Result<String, String>,
        mut blocked: impl FnMut(&str, &[String], &str),
    ) -> Result<Self, String> {
        if !text.contains("%import") && !text.contains("%open") {
            return Ok(Self::default());
        }
        let entry = header(&mut Parser::new(text)?)?;
        if entry.imports.is_empty() {
            return Ok(Self::default());
        }
        let previous: HashMap<_, _> = self.files.iter().map(|f| (f.name.as_str(), f)).collect();
        // Each frame owns the current file and its parent's resume position.
        // Only completed files enter the checker, in left-to-right postorder.
        enum Visit {
            Active,
            Done,
        }
        let mut state = HashMap::from([(root.to_owned(), Visit::Active)]);
        let mut stack: Vec<(Arc<File>, usize)> = Vec::new();
        let mut files = Vec::new();
        let mut next = 0;
        loop {
            let current = stack.last().map_or(&entry, |(file, _)| &file.header);
            let Some(name) = current.imports.get(next) else {
                let Some((file, resume)) = stack.pop() else {
                    return Ok(Self { entry, files });
                };
                *state.get_mut(&file.name).unwrap() = Visit::Done;
                files.push(file);
                next = resume;
                continue;
            };
            next += 1;
            // Report the path once, only on failure. A reader supplies its
            // own leaf diagnostic; a parser error also needs the leaf name.
            let context = |message: String| {
                let mut out = String::new();
                for (parent, _) in &stack {
                    out.push_str(&parent.name);
                    out.push_str(": ");
                }
                out.push_str(&message);
                out
            };
            match state.get(name) {
                Some(Visit::Done) => continue,
                Some(Visit::Active) => {
                    let mut path = vec![root];
                    path.extend(stack.iter().map(|(f, _)| f.name.as_str()));
                    path.push(name);
                    return Err(context(format!("import cycle {}", path.join(" -> "))));
                }
                None => (),
            }
            // Starting again at an active ancestor only changes which
            // completed siblings are revisited. A completed subtree is
            // acyclic and cannot lead back to an active ancestor.
            let mut fault = |message: String| {
                let mut end = next;
                for (parent, resume) in stack.iter().rev() {
                    blocked(&parent.name, &parent.header.imports[..end], &message);
                    end = *resume;
                }
                context(message)
            };
            let body = read(name).map_err(&mut fault)?;
            let file = match previous.get(name.as_str()) {
                Some(old) if old.text == body => Arc::clone(old),
                _ => {
                    let mut parse_error = |e: String| fault(format!("{name}: {e}"));
                    let mut parser = Parser::new(&body).map_err(&mut parse_error)?;
                    let header = header(&mut parser).map_err(parse_error)?;
                    Arc::new(File {
                        name: name.clone(),
                        text: body,
                        header,
                        start: parser.at,
                    })
                }
            };
            state.insert(name.clone(), Visit::Active);
            stack.push((file, next));
            next = 0;
        }
    }

    fn check_header(&self, p: &mut Parser) -> Result<(), String> {
        if header(p)? != self.entry {
            return Err("module header differs from resolved imports".into());
        }
        Ok(())
    }

    // Imported search projections are transient. Record an editor mark
    // with their costs, or a standalone verifier mark without those costs.
    fn check(
        &self,
        k: &mut Kernel,
        discovery: Option<super::Discovery>,
        start: Start<'_>,
        checkpoint: fn(&Kernel, usize) -> Mark,
        mut observe: Option<&mut super::ImportObserver<'_>>,
    ) -> Result<Loaded, ImportFailure<'_>> {
        let Start {
            mut history,
            mut siblings,
        } = start;
        let mut checked = HashMap::new();
        for prior in &history.0 {
            checked.insert(
                prior.file.name.clone(),
                Exports {
                    interface: prior.clone(),
                    program: Program::default(),
                },
            );
        }
        let mut projection = 0;
        for file in &self.files[history.0.len()..] {
            let name = &file.name;
            let before = checkpoint(k, projection);
            let fault = |message| ImportFailure {
                message,
                failed: Some((self, history.0.len())),
            };
            // Rebind using the current header even when only the checked
            // arena segment is needed. No discovery program is reusable.
            let scope = bind(&file.header, &checked, k).map_err(fault)?;
            let relocated = siblings.as_mut().and_then(|old| {
                let (prior, _) = *old.files.get(name.as_str())?;
                // Only the current direct imports and opens grant visibility.
                // An old checked body can refer through them to a private
                // dependency. Its addresses are stable by the same test.
                if prior.file != *file
                    || !file
                        .header
                        .imports
                        .iter()
                        .all(|dep| old.stable.contains(dep.as_str()))
                {
                    return None;
                }
                let objects = k.relocate(
                    old.kernel,
                    &mut old.moved,
                    prior.before,
                    prior.after,
                    prior.objects.iter().copied(),
                )?;
                old.stable.insert(prior.file.name.as_str());
                Some((prior.names.clone(), objects))
            });
            let (names, objects, plain, program) = if let Some((names, objects)) = relocated {
                (names, objects, true, Program::default())
            } else {
                let mut unit = Parser::new(&file.text).map_err(fault)?;
                unit.discovery = discovery;
                unit.prefix = format!("{}::", name);
                unit.at = file.start;
                let mut snapshot = observe
                    .as_deref_mut()
                    .map(|emit| (emit, scope.clone(), Vec::new()));
                unit.scope = scope;
                // Later declarations in this file can use its own instances.
                // A client gets a fresh scope from its direct imports below.
                Arc::make_mut(&mut unit.scope).include(name);
                let mut names = Vec::new();
                let plain = if let Some((_, _, declarations)) = &mut snapshot {
                    file.declarations(&mut unit, k, |unit, k| {
                        declarations.push(super::ImportedDecl {
                            print_scope: k.print_scope(),
                            end: unit.at,
                            members: std::mem::take(&mut unit.members),
                            method_family: unit.method_family.take(),
                            inferred: std::mem::take(&mut unit.inferred),
                        });
                    })
                } else {
                    file.declarations(&mut unit, k, |_, _| {})
                }
                .map_err(fault)?;
                projection += unit.projection;
                for (key, value) in unit.scope.iter() {
                    if !key.contains("::") && value.starts_with(&unit.prefix) {
                        names.push(key.clone());
                    }
                }
                names.sort();
                if let Some(old) = siblings.as_mut().filter(|_| plain) {
                    old.compare(k, name, before, &names, &unit.objects);
                }
                let (objects, program) = if let Some((emit, imports, declarations)) = snapshot {
                    let loaded = (
                        std::mem::take(&mut unit.objects),
                        std::mem::take(&mut unit.program),
                    );
                    unit.at = file.start;
                    unit.scope = imports;
                    emit(name, k, unit, declarations);
                    loaded
                } else {
                    (unit.objects, unit.program)
                };
                // Keep the checked constants and their reductions. The direct
                // imports of the next file do not open this file's bundles.
                k.close_libraries();
                (Arc::new(names), objects, plain, program)
            };
            if !plain {
                siblings = None;
            }
            let interface = Arc::new(Interface {
                file: file.clone(),
                names,
                objects,
                plain,
                before,
                after: checkpoint(k, projection),
            });
            history.0.push(interface.clone());
            checked.insert(name.clone(), Exports { interface, program });
        }
        Ok(Loaded {
            by_name: checked,
            history,
            projection,
        })
    }

    pub fn checked(&self, budget: usize) -> Result<CheckedImports<'_>, String> {
        self.verify(Kernel::new(budget), Start::default(), budget)
    }

    fn verify(
        &self,
        mut kernel: Kernel,
        history: Start<'_>,
        budget: usize,
    ) -> Result<CheckedImports<'_>, String> {
        let checked = self.check(&mut kernel, None, history, Kernel::replay_mark, None)?;
        let scope = bind(&self.entry, &checked.by_name, &mut kernel)?;
        Ok(CheckedImports {
            source: self,
            kernel,
            scope,
            history: checked.history,
            budget,
        })
    }

    // Editor checkpoints include discovery costs. They can seed only
    // another editor check and never a CheckedImports value.
    pub(super) fn editor(
        &self,
        p: &mut Parser,
        stop: &Interrupt,
        previous: Option<&super::Prefix>,
        observe: Option<&mut super::ImportObserver<'_>>,
    ) -> Result<(Kernel, History), ImportFailure<'_>> {
        if stop.cancelled() {
            return Err("LF check cancelled".to_owned().into());
        }
        let prior = previous
            .filter(|old| old.discovery == p.discovery.is_some())
            .and_then(|old| old.history.reuse(self, &old.kernel, Some(stop)));
        let fresh = p.discovery.is_some() && prior.is_none();
        let (mut kernel, history) = prior.unwrap_or_else(|| {
            let mut k = Kernel::new(1_000_000);
            k.set_interrupt(stop);
            (k, Start::default())
        });
        // A relocated or reused prefix is not a fresh editor walk. Keep
        // its diagnostic local, as with interrupts and depleted budgets.
        let checked = self
            .check(&mut kernel, p.discovery, history, |k, _| k.mark(), observe)
            .map_err(|mut error| {
                if !fresh || kernel.check_budget().is_err() {
                    error.failed = None;
                }
                error
            })?;
        self.check_header(p)?;
        p.scope = bind(&self.entry, &checked.by_name, &mut kernel)?;
        for name in &self.entry.opens {
            p.objects.extend(&checked.by_name[name].interface.objects);
        }
        Ok((kernel, checked.history))
    }

    // Start only from a fresh kernel. Never capture a caller-supplied
    // signature, or a program, a producer or a declaration from the entry.
    pub fn for_proof(
        &self,
        p: &mut Parser,
        budget: usize,
    ) -> Result<(Kernel, CheckedImports<'_>), String> {
        let mut k = Kernel::new(budget);
        let loaded = self.install(p, &mut k)?;
        let checked = CheckedImports {
            source: self,
            kernel: k.replay_fork(loaded.projection),
            scope: p.scope.clone(),
            history: loaded.history,
            budget,
        };
        Ok((k, checked))
    }

    pub fn prepare(&self, p: &mut Parser, k: &mut Kernel) -> Result<(), String> {
        // This entry point borrows its kernel. A rejected import graph
        // cannot leave aliases or a partial signature with its caller.
        let start = p.at;
        let mark = k.mark();
        self.install(p, k).map(drop).inspect_err(|_| {
            p.at = start;
            k.discard_failed(mark);
        })
    }

    fn install(&self, p: &mut Parser, k: &mut Kernel) -> Result<Loaded, String> {
        let mut loaded = self.check(k, p.discovery, Start::default(), Kernel::replay_mark, None)?;
        self.check_header(p)?;
        p.scope = bind(&self.entry, &loaded.by_name, k)?;
        for name in &self.entry.opens {
            let unit = loaded.by_name.remove(name).unwrap();
            p.objects.extend(&unit.interface.objects);
            let offset = p.program.clauses.len();
            p.program.clauses.extend(unit.program.clauses);
            p.program.offers.extend(
                unit.program
                    .offers
                    .into_iter()
                    .map(|(i, id, line)| (offset + i, id, line)),
            );
            for (family, ids) in unit.program.resolution {
                p.program.resolution.entry(family).or_default().extend(ids);
            }
            for mut candidate in unit.program.candidates {
                candidate.clause += offset;
                p.program.candidates.push(candidate);
            }
        }
        Ok(loaded)
    }
}

fn bind(h: &Header, checked: &HashMap<String, Exports>, k: &mut Kernel) -> Result<Scope, String> {
    let mut scope = crate::scope::Symbols::default();
    for name in &h.imports {
        let unit = checked
            .get(name)
            .ok_or_else(|| format!("unresolved import {}", name))?;
        scope.include(name);
        for short in unit.interface.names.iter() {
            let full = format!("{}::{}", name, short);
            scope.insert(full.clone(), full);
        }
    }
    for name in &h.opens {
        for short in checked[name].interface.names.iter() {
            let full = format!("{}::{}", name, short);
            if k.lookup(short).is_ok() || scope.contains_key(short) {
                return Err(format!("ambiguous open name {} from {}", short, name));
            }
            scope.insert(short.clone(), full);
        }
    }
    Ok(Scope::new(scope))
}

#[cfg(all(test, feature = "bench"))]
#[path = "../../tests/bench/revision.rs"]
mod revision;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf_parse::Discovery;

    #[cfg(feature = "bench")]
    #[test]
    #[ignore = "compare actual checked revisions and scopes with Lean"]
    fn checked_revision_cases() {
        super::revision::cases()
    }

    #[test]
    fn sibling_choice_requires_one_spelling() -> Result<(), String> {
        let choose = |a, b| Modules::choose_module("lib", a, b);
        assert_eq!(choose(Some("lib.no"), None)?, Some("lib.no"));
        assert_eq!(choose(None, Some("lib.lno"))?, Some("lib.lno"));
        assert_eq!(choose(None, None)?, None);
        let err = choose(Some("lib.no"), Some("lib.lno")).unwrap_err();
        assert!(err.contains("lib.no") && err.contains("lib.lno"));
        Ok(())
    }

    fn discovery(src: &str) -> Parser {
        Parser::new(src).unwrap().with_discovery(Discovery {
            produce: |_, _, _| panic!("replay invoked a producer"),
            lower: |_, _, _, _, _, _| (),
        })
    }

    #[test]
    fn header_layout_preserves_body_positions_and_ignores_comments() -> Result<(), String> {
        let source = "# %import missing.\r\n%import lib # trailing comment\r\n\r\n\
                      %open lib\r\n# %open other\r\n%synth goal : nat";
        let modules = Modules::resolve("main", source, |file| match file {
            "base" => Ok("one = 1".into()),
            "lib" => Ok("%import base\n%open base # from sibling\nresult = add one\n  2".into()),
            _ => panic!("unexpected import {file}"),
        })?;
        let mut parser = Parser::new(source)?;
        modules.check_header(&mut parser)?;
        let body = &parser.tokens[parser.at];
        assert_eq!(body.line, 6);
        assert_eq!(&source[body.start..], "%synth goal : nat");
        let mut statement = modules.statement(source, 100_000)?;
        assert_eq!(statement.replay("goal = result"), Ok(1));
        assert!(statement.replay("goal = result.").is_err());
        Ok(())
    }

    // Check the attribution in order, independent of diagnostic wording.
    fn mentions(error: &str, expected: &[&str]) {
        let mut words = error.split(|c: char| !c.is_alphanumeric());
        for &name in expected {
            assert!(words.any(|word| word == name), "{error}: missing {name}");
        }
    }

    #[test]
    fn depth_first_resolution_keeps_read_order_and_error_paths() -> Result<(), String> {
        let source = "%import left\n%import right";
        let mut reads = Vec::new();
        let files = Modules::resolve("main", source, |name| {
            reads.push(name.to_owned());
            Ok(match name {
                "left" | "right" => "%import common".into(),
                "common" => "item : type".into(),
                _ => unreachable!(),
            })
        })?;
        assert_eq!(reads, ["left", "common", "right"]);
        let order = files.files.iter().map(|f| f.name.as_str());
        assert!(order.eq(["common", "left", "right"]));
        let reject = |leaf: Result<&str, &str>| {
            files
                .revision("main", source, |name| match name {
                    "left" => Ok("%import common".into()),
                    "common" => leaf.map(str::to_owned).map_err(str::to_owned),
                    _ => panic!("unexpected read of {name}"),
                })
                .err()
                .unwrap()
        };
        for ancestor in ["main", "left"] {
            let error = reject(Ok(&format!("%import {ancestor}")));
            mentions(&error, &["main", "left", "common", ancestor]);
        }
        mentions(&reject(Ok("%open absent")), &["left", "common", "absent"]);
        mentions(&reject(Err("unavailable")), &["left", "unavailable"]);
        Ok(())
    }

    #[test]
    fn deep_import_revision_reuses_headers() -> Result<(), String> {
        let chain = |name: &str| {
            let i: usize = name[1..].parse().unwrap();
            Ok(if i == 0 {
                "base : type".into()
            } else {
                format!("%import m{}", i - 1)
            })
        };
        let n = 4096;
        let root = &format!("%import m{}", n - 1);
        let cold = Modules::resolve("main", root, chain)?;
        let warm = cold.revision("main", root, chain)?;
        assert_eq!(cold.files.len(), n);
        assert_eq!(warm.files.len(), cold.files.len());
        for (i, (old, new)) in cold.files.iter().zip(&warm.files).enumerate() {
            assert_eq!(old.name, format!("m{i}"));
            assert!(Arc::ptr_eq(old, new));
        }
        Ok(())
    }

    #[test]
    fn wide_header_checks_imports_and_opens_in_source_order() {
        let mut entry = String::from("%import root\n%open root\n");
        for i in 0..64 {
            entry.push_str(&format!("%import dep{i}\n"));
        }
        for (directive, name) in [("import", "dep8"), ("open", "root"), ("open", "missing")] {
            let text = format!("{entry}%{directive} {name}");
            let bad = Modules::resolve("main", &text, |_| panic!("read before header validation"));
            mentions(
                &bad.err().unwrap(),
                &[&text.lines().count().to_string(), name],
            );
        }
    }

    #[test]
    fn import_requires_a_layout_boundary() {
        for source in [
            "%import lib.",
            "%import lib. %open lib.",
            "%import lib %open lib",
            "%import lib\n  %open lib",
        ] {
            assert!(
                Modules::resolve("main", source, |_| panic!("read before header validation"))
                    .is_err(),
                "{source}"
            );
        }
    }

    const ACTION: &str = "color : type\nred : color\nblue : color\n\
        %class action a where\n  start : a\n  step : a -o a";

    fn palette(entry: &str, start: &str, body: &str) -> Modules {
        Modules::resolve("main", entry, |name| {
            Ok(match name {
                "defs" => ACTION.into(),
                "palette" => format!(
                    "%import defs\n%instance defs::action defs::color where\n  start = defs::{start}\n  step x = x\n\
                      %check defs::step defs::red : defs::color"
                ),
                "view" => "%import defs\n%import palette\nitem : defs::color = defs::start".into(),
                "other" => body.into(),
                "facade" => "%import other".into(),
                _ => unreachable!(),
            })
        })
        .unwrap()
    }

    #[test]
    fn observing_fresh_imports_preserves_the_editor_charge() -> Result<(), String> {
        let entry = "%import defs\n%import view\n%open view\n%check item : defs::color";
        let graph = palette(entry, "red", "");
        let mut seen = Vec::new();
        let mut observe =
            |name: &str, k: &Kernel, parser: Parser, ds: Vec<super::super::ImportedDecl>| {
                seen.push((name.to_owned(), ds.len()));
                assert_eq!(ds.last().unwrap().end + 1, parser.tokens.len());
                let family = k.lookup("defs::action").unwrap();
                match name {
                    "defs" => {
                        assert_eq!(parser.at, 0);
                        assert_eq!(ds[3].members.len(), 2);
                        assert!(!parser.scope.contains_key("color"));
                    }
                    "palette" => {
                        assert_eq!(parser.tokens[parser.at].text, "%instance");
                        assert_eq!(ds[0].method_family, Some(family));
                        assert_eq!(ds[0].members.len(), 2);
                        assert_eq!(ds[1].method_family, None);
                    }
                    "view" => {
                        assert!(parser.scope.contains_key("defs::color"));
                        assert!(!parser.scope.contains_key("item"));
                    }
                    _ => unreachable!(),
                }
            };
        let charge = |watch: Option<&mut super::super::ImportObserver<'_>>| {
            let mut spent = 0;
            let mut k = Kernel::new(1_000_000);
            k.project(&mut spent, |k| {
                graph.check(
                    k,
                    discovery(entry).discovery,
                    Start::default(),
                    |k, _| k.mark(),
                    watch,
                )
            })?;
            Ok::<_, String>(spent)
        };
        let cold = charge(None)?;
        assert!(cold > 0);
        assert_eq!(charge(Some(&mut observe))?, cold);
        assert_eq!(
            seen,
            [
                ("defs".into(), 4),
                ("palette".into(), 2),
                ("view".into(), 1)
            ]
        );
        Ok(())
    }

    #[test]
    fn only_fresh_editor_import_errors_are_shared() -> Result<(), String> {
        use crate::lf_parse::Prefix;
        let entry = "%import top";
        let graph = |body: &str| {
            Modules::resolve("main", entry, |name| {
                Ok(match name {
                    "top" => "%import first\n%import failing".into(),
                    "first" => "x = 1".into(),
                    "failing" => body.into(),
                    _ => unreachable!(),
                })
            })
        };
        let live = Interrupt::default();
        let prior = Prefix::prepare(&mut discovery(entry), &graph("x = 2")?, &live)?;
        let bad = graph("x : nat = type")?;
        let report = |graph: &Modules, mut p: Parser, stop: &Interrupt, old: Option<&Prefix>| {
            let mut names = Vec::new();
            let error = Prefix::prepare_recording(&mut p, graph, stop, old, None)
                .err()
                .unwrap();
            let message = error.record(|name, _, _| names.push(name.to_owned()));
            (message, names)
        };
        let (message, names) = report(&bad, discovery(entry), &live, None);
        assert_eq!(names, ["top"]);
        assert!(message.contains("type mismatch"));
        assert_eq!(
            report(&bad, discovery(entry), &live, Some(&prior)),
            (message, vec![])
        );
        assert!(report(&bad, Parser::new(entry)?, &live, None).1.is_empty());
        let stop = Interrupt::default();
        stop.cancel();
        assert!(report(&bad, discovery(entry), &stop, None).1.is_empty());

        let mut source = "f : nat -> nat\nf x = t24\n  where\n    t0 = x".to_string();
        for i in 0..24 {
            source.push_str(&format!("\n    t{} = add t{i} t{i}", i + 1));
        }
        let (message, names) = report(&graph(&source)?, discovery(entry), &live, None);
        assert!(message.contains("step budget exhausted"), "{message}");
        assert!(names.is_empty());
        Ok(())
    }

    #[test]
    fn editor_observer_skips_reuse_relocation_and_failed_units() -> Result<(), String> {
        use crate::lf_parse::Prefix;
        let entry = "%import left\n%import right\n%check right::item : nat";
        let files = |edit: &str| {
            Modules::resolve("main", entry, |name| {
                Ok(match name {
                    "base" => "value = 7".into(),
                    "left" => format!("%import base\nitem = base::value\n{edit}"),
                    "right" => "%import base\nid : A -o A = x => x\nitem = id base::value".into(),
                    _ => unreachable!(),
                })
            })
        };
        let mut seen = Vec::new();
        let mut run = |graph: &Modules, prior: Option<&Prefix>| {
            seen.clear();
            let p = Prefix::prepare_observed(
                &mut discovery(entry),
                graph,
                &Interrupt::default(),
                prior,
                &mut |name, _, _, ds| {
                    if name == "right" {
                        assert_eq!(ds[0].inferred.len(), 1);
                    }
                    seen.push(name.to_owned());
                },
            );
            (p, seen.clone())
        };
        let old = files("")?;
        let (cold, visits) = run(&old, None);
        let cold = cold?;
        assert_eq!(visits, ["base", "left", "right"]);
        let (warm, visits) = run(&old, Some(&cold));
        let warm = warm?;
        assert!(visits.is_empty());
        let (new, visits) = run(&files("extra = 8")?, Some(&warm));
        new?;
        assert_eq!(visits, ["left"]);
        let (bad, visits) = run(&files("extra = missing")?, Some(&warm));
        assert!(bad.is_err());
        assert!(visits.is_empty());
        Ok(())
    }

    #[test]
    fn instance_visibility_is_rebound_even_on_a_shared_import_history() -> Result<(), String> {
        let indirect = "%import defs\n%import view\n%synth get : defs::color";
        let direct = "%import defs\n%import view\n%import palette\n%synth get : defs::color";
        let source = palette(indirect, "red", "");
        let imports = source.checked(100_000)?;
        let term = "get = defs::step defs::red";
        // The exported object may depend on an instance whose provider
        // is private. It does not re-export that instance for lookup.
        let mut entry = imports.clone().statement(indirect)?;
        entry.replay("get = view::item")?;
        assert!(entry.replay(term).is_err());

        let exposed = palette(direct, "red", "");
        let visible = imports.recheck(&exposed)?;
        assert!(Arc::ptr_eq(&visible.history.0[2], &imports.history.0[2]));
        assert!(visible.history.0[1].names.is_empty());
        assert_eq!(visible.scope.len(), imports.scope.len());
        let graph = visible.clone().compile_proof(direct, term)?;
        assert_eq!(
            graph,
            exposed.checked(100_000)?.compile_proof(direct, term)?
        );
        assert_eq!(visible.clone().replay(direct, &graph), Ok(1));
        let hidden = visible.recheck(&source)?;
        assert!(hidden.clone().replay(indirect, term).is_err());
        assert!(hidden.replay(indirect, &graph).is_err());
        Ok(())
    }

    #[test]
    fn replacing_an_instance_invalidates_clients_and_conflicts_fail_closed() -> Result<(), String> {
        let entry = "%import defs\n%import palette\n%import view\n%synth get : defs::color";
        let original = palette(entry, "red", "");
        let checked = original.checked(100_000)?;
        let term = "get = view::item";
        let old = checked.clone().compile_proof(entry, term)?;
        let edited = palette(entry, "blue", "");
        let warm = checked.recheck(&edited)?;
        let current = warm.clone().compile_proof(entry, term)?;
        assert_ne!(old, current);
        assert_eq!(
            current,
            edited.checked(100_000)?.compile_proof(entry, term)?
        );
        assert!(warm.replay(entry, &old).is_err());

        // Even a change to a method type must invalidate a cached
        // provider. Check the enclosing signature again from scratch.
        let changed = original.revision("main", entry, |name| {
            let file = original.files.iter().find(|f| f.name == name).unwrap();
            Ok(file.text.replace("step : a -o a", "step : a -o nat"))
        })?;
        let cold = changed.checked(100_000).err().unwrap();
        assert_eq!(checked.recheck(&changed).err(), Some(cold));

        // Neither instance is directly imported by the entry. The
        // second carrier is a transparent alias. No lookup is requested.
        let duplicate = "%import defs\nhue : type = defs::color\n\
            %instance defs::action hue where\n  start = defs::blue\n  step x = x";
        for source in [
            "%import view\n%import facade",
            "%import facade\n%import view",
        ] {
            let conflict = palette(source, "red", duplicate);
            let cold = conflict.checked(100_000).err().unwrap();
            assert!(cold.contains("duplicate instance"), "{cold}");
            assert_eq!(checked.recheck(&conflict).err(), Some(cold));
        }
        assert_eq!(checked.replay(entry, &old), Ok(1));
        Ok(())
    }

    #[test]
    fn a_resolved_snapshot_cannot_be_rebound_to_a_different_header() {
        let source = "%import lib\n%synth goal : nat";
        let modules = Modules::resolve("main", source, |file| match file {
            "base" => Ok("hidden = 7".into()),
            "lib" => Ok("%import base\npublic = base::hidden".into()),
            _ => unreachable!(),
        })
        .unwrap();
        let replay = |src, proof| super::super::replay(&modules, src, proof, 100_000);
        assert_eq!(replay(source, "goal = lib::public"), Ok(1));
        assert!(replay(source, "goal = base::hidden").is_err());
        assert!(replay("%import base\n%synth goal : nat", "goal = base::hidden").is_err());
        assert!(replay("%import lib\n%open lib\n%synth goal : nat", "goal = public").is_err());
    }

    #[test]
    fn moved_sibling_rebases_closed_syntax_and_editor_objects() {
        let source = "%import small\n%import big\n%open big\n%synth use : nat";
        let large = "9".repeat(90);
        let big = format!(
            "%import base\n%open base\n\
             id : {{0 a : type}} -> a -o a = a x => x\n\
             keep : (0 a : type) -> (1 y : a) -> a = a y => y\n\
             local = {large}\nnegative : int = -{large}\n\
             result = add (keep nat (id local)) offset\n\
             at : index result\n%check at : index (add {large} offset)"
        );
        let files = |prior: &Modules, main: &str, small: &str| {
            prior
                .revision("main", main, |name| {
                    Ok(match name {
                        "base" => "offset = 3\nindex : nat -> type".to_string(),
                        "small" => format!("%import base\n{small}"),
                        "big" => big.clone(),
                        _ => unreachable!(),
                    })
                })
                .unwrap()
        };
        // The old literal shares a pool address with the first file.
        // The edited module assigns that address a different integer.
        let before = files(&Modules::default(), source, &format!("x = {large}"));
        let now = files(
            &before,
            source,
            &format!(
                "rename : nat -> nat = n => n\nx = rename {}",
                "8".repeat(90)
            ),
        );
        let prior = before.checked(100_000).unwrap();
        let next = prior.recheck(&now).unwrap();
        let fresh = now.checked(100_000).unwrap();
        assert!(Arc::ptr_eq(
            &prior.history.0[2].names,
            &next.history.0[2].names
        ));
        assert_ne!(
            prior.kernel.lookup("big::id"),
            next.kernel.lookup("big::id")
        );
        for name in ["id", "keep", "local", "negative", "result", "at"] {
            let make = |c: &CheckedImports<'_>| {
                let id = c.kernel.lookup(&format!("big::{name}")).unwrap();
                (
                    id,
                    c.kernel.pretty(c.kernel.constant_type(id), &mut vec![], 12),
                )
            };
            assert_eq!(make(&next), make(&fresh));
        }
        let text = "use = result";
        let negative = source.replace("use : nat", "use : int");
        let signed = |c: &CheckedImports<'_>| {
            c.clone()
                .compile_proof(&negative, "use = negative")
                .unwrap()
        };
        assert_eq!(signed(&fresh), signed(&next));
        let graph = fresh.clone().compile_proof(source, text).unwrap();
        assert_eq!(next.clone().compile_proof(source, text).unwrap(), graph);
        assert_eq!(next.clone().replay(source, &graph), Ok(1));
        assert!(next.replay(source, "use = base::offset").is_err());
        assert_eq!(prior.replay(source, &graph), Ok(1));

        let edit = |m: &Modules, previous: Option<&super::super::Prefix>, stop: &Interrupt| {
            let mut parser = discovery(source);
            let p = super::super::Prefix::prepare_after(&mut parser, m, stop, previous)?;
            Ok::<_, String>((parser.objects, p))
        };
        let old_stop = Interrupt::default();
        let (old_objects, old) = edit(&before, None, &old_stop).unwrap();
        old_stop.cancel();
        assert!(edit(&now, Some(&old), &old_stop).is_err());
        let (moved, p) = edit(&now, Some(&old), &Interrupt::default()).unwrap();
        let (cold, _) = edit(&now, None, &Interrupt::default()).unwrap();
        assert_ne!(moved, old_objects);
        assert_eq!(moved, cold);
        assert!(Arc::ptr_eq(&old.history.0[2].names, &p.history.0[2].names));
    }

    #[test]
    fn fresh_exports_can_preserve_a_client_without_reusing_their_charge() {
        let main = "%import consumer\n%synth use : consumer::family 3";
        let load = |changed| {
            let n = if changed { 4 } else { 3 };
            let (header, check) = if changed {
                (
                    "%import extra\n%open extra",
                    "%check add secret::value z : nat",
                )
            } else {
                ("", "%check secret::value : nat")
            };
            Modules::resolve("main", main, |m| {
                Ok(match m {
                    "extra" => format!("z = {}", "8".repeat(90)),
                    "secret" => format!("value = {n}"),
                    "bridge" => format!(
                        "%import secret\n{header}\nn = 3\n\
                   signed : int = -{}\nkeep : (1 x : nat) -> nat = x => x\n{check}",
                        "9".repeat(90)
                    ),
                    "consumer" => "%import bridge\n%open bridge\nfamily : nat -> type\n\
                    c : family (keep n)\n%check signed : int"
                        .into(),
                    _ => unreachable!(),
                })
            })
            .unwrap()
        };
        let old = load(false);
        let new = load(true);
        let initial = old.checked(100_000).unwrap();
        let graph = initial
            .clone()
            .compile_proof(main, "use = consumer::c")
            .unwrap();
        let next = initial.recheck(&new).unwrap();
        let cold = new.checked(100_000).unwrap();
        let remaining = |c: &CheckedImports<'_>| {
            let mut k = c.kernel.clone();
            std::iter::from_fn(|| k.tick().ok()).count()
        };
        assert_eq!(remaining(&next), remaining(&cold));
        for name in ["bridge", "consumer"] {
            let names = |c: &CheckedImports<'_>| {
                c.history
                    .0
                    .iter()
                    .find(|m| m.file.name == name)
                    .unwrap()
                    .names
                    .clone()
            };
            assert_eq!(
                Arc::ptr_eq(&names(&initial), &names(&next)),
                name == "consumer"
            );
        }
        assert_eq!(
            next.clone()
                .compile_proof(main, "use = consumer::c")
                .unwrap(),
            graph
        );
        assert_eq!(next.replay(main, &graph), Ok(1));
        let boundary = 100_000 - remaining(&cold);
        for budget in [boundary - 1, boundary, boundary + 1] {
            let prior = old.checked(budget).unwrap();
            assert_eq!(
                prior.recheck(&new).as_ref().map(remaining),
                new.checked(budget).as_ref().map(remaining)
            );
        }
    }

    #[test]
    fn identical_alias_addresses_do_not_hide_a_changed_definition() {
        let main = "%import consumer\n%synth use : consumer::family 3";
        let load = |n: usize, extra: &str| {
            Modules::resolve("main", main, |m| {
                Ok(match m {
                    "secret" => format!("value = {n}"),
                    "bridge" => "%import secret\nn : nat = secret::value".into(),
                    "consumer" => format!(
                        "%import bridge\nfamily : nat -> type\n\
                c : family bridge::n\n{extra}"
                    ),
                    _ => unreachable!(),
                })
            })
            .unwrap()
        };
        let raw = |c: &CheckedImports<'_>| {
            let id = c.kernel.lookup("bridge::n").unwrap();
            (id, c.kernel.constant_type(id), c.kernel.definition(id))
        };
        for guard in ["", "%check c : family 3"] {
            let old = load(3, guard);
            let next = load(4, guard);
            let initial = old.checked(100_000).unwrap();
            let graph = initial
                .clone()
                .compile_proof(main, "use = consumer::c")
                .unwrap();
            let warm = initial.recheck(&next);
            let cold = next.checked(100_000);
            if guard.is_empty() {
                let warm = warm.unwrap();
                assert_eq!(raw(&initial), raw(&warm));
                let error = cold.unwrap().replay(main, &graph).unwrap_err();
                assert_eq!(warm.replay(main, &graph), Err(error));
            } else {
                assert_eq!(warm.err().unwrap(), cold.err().unwrap());
            }
            assert_eq!(initial.replay(main, &graph), Ok(1));
        }
    }

    #[test]
    fn moved_diamond_tracks_private_bodies_and_current_scope() {
        let header = "%import noise\n%import other";
        let main = |first| {
            format!("{header}\n%import {first}\n%import join\n%open join\n%synth goal : family 4")
        };
        let before = main("right");
        let after = main("left");
        let files = |main: &str, noise: &str, n: usize| {
            Modules::resolve("main", main, |name| {
                Ok(match name {
                    "noise" => noise.to_owned(),
                    "other" => "n = 99\nwitness = 0".into(),
                    "probe" => "%import join\ndenied = other::n".into(),
                    "base" => format!("n = {n}\nkeep : (0 a : type) -> (1 x : a) -> a = a x => x"),
                    "left" => "%import base\npick = base::keep".into(),
                    "right" => "%import base\n%open base\nvalue = add n 1".into(),
                    "join" => "%import left\n%import right\n%open left\n\
                    result = pick nat right::value\nfamily : nat -> type\nwitness : family result"
                        .into(),
                    _ => unreachable!(),
                })
            })
            .unwrap()
        };
        let changed = "identity : nat -> nat = x => x\nn = identity 1";
        let old = files(&before, "n = 1", 3);
        let now = files(&after, changed, 3);
        let initial = old.checked(100_000).unwrap();
        let warm = initial.recheck(&now).unwrap();
        let fresh = now.checked(100_000).unwrap();
        let names = |c: &CheckedImports<'_>, name: &str| {
            c.history
                .0
                .iter()
                .find(|m| m.file.name == name)
                .unwrap()
                .names
                .clone()
        };
        for file in ["other", "base", "left", "right", "join"] {
            assert!(
                Arc::ptr_eq(&names(&initial, file), &names(&warm, file)),
                "{file}"
            );
        }
        let graph = fresh
            .clone()
            .compile_proof(&after, "goal = witness")
            .unwrap();
        assert_eq!(
            warm.clone()
                .compile_proof(&after, "goal = join::witness")
                .unwrap(),
            graph
        );
        assert_eq!(warm.clone().replay(&after, &graph), Ok(1));
        for (entry, reason) in [
            (
                after.replace("%open join", "%open other\n%open join"),
                "ambiguous open",
            ),
            (
                after.replace("family 4", "family base::n"),
                "unknown LF name base::n",
            ),
            (after.replace("family 4", "family n"), "unknown LF name n"),
            // The checked module `other` remains out of scope for `probe`.
            (
                format!("{header}\n%import probe"),
                "unknown LF name other::n",
            ),
        ] {
            let invalid = files(&entry, changed, 3);
            let check = |run: Result<CheckedImports<'_>, String>| {
                run.and_then(|c| c.replay(&entry, &graph))
            };
            let cold = check(invalid.checked(100_000)).unwrap_err();
            assert!(cold.contains(reason), "{cold}");
            assert_eq!(check(initial.recheck(&invalid)).unwrap_err(), cold);
        }
        let editor = |m: &Modules, main: &str, prev: Option<&super::super::Prefix>| {
            let mut p = discovery(main);
            let checked =
                super::super::Prefix::prepare_after(&mut p, m, &Interrupt::default(), prev)
                    .unwrap();
            (p.objects, checked)
        };
        let (_, previous) = editor(&old, &before, None);
        let (objects, moved) = editor(&now, &after, Some(&previous));
        assert!(!objects.is_empty());
        assert_eq!(objects, editor(&now, &after, None).0);
        assert!(Arc::ptr_eq(
            &moved.history.0.last().unwrap().names,
            &previous.history.0.last().unwrap().names
        ));
        // Same exported names and types. A private value used by both
        // branches changed. The old graph no longer proves family 4.
        let bad = files(&after, changed, 9);
        let updated = warm.recheck(&bad).unwrap();
        for file in ["base", "left", "right", "join"] {
            assert!(
                !Arc::ptr_eq(&names(&warm, file), &names(&updated, file)),
                "{file}"
            );
        }
        let rejection = bad
            .checked(100_000)
            .unwrap()
            .replay(&after, &graph)
            .unwrap_err();
        assert_eq!(updated.replay(&after, &graph), Err(rejection));
        assert_eq!(warm.replay(&after, &graph), Ok(1));
    }

    #[test]
    fn sibling_changes_can_restrict_a_family_without_being_imported() {
        let source = "%import guard\n%import more\n%open more\n%synth use : nat";
        let load = |guard: &str| {
            Modules::resolve("main", source, |m| {
                Ok(match m {
                    "base" => "p : nat -> type\nq : nat -> type".into(),
                    "guard" => format!("%import base\n{guard}"),
                    "more" => "%import base\nextra : base::p 3\nanswer = 4".into(),
                    _ => unreachable!(),
                })
            })
            .unwrap()
        };
        let plain = load("tag = 0");
        let initial = plain.checked(10_000).unwrap();
        let frozen = load("%freeze base::p");
        let failure = frozen.checked(10_000).err().unwrap();
        assert!(failure.contains("frozen"));
        assert_eq!(initial.recheck(&frozen).err().unwrap(), failure);
        // Even a successful directive on an unrelated family closes
        // the relocation window, whether added or removed.
        let other = load("%freeze base::q");
        let forward = initial.recheck(&other).unwrap();
        let back = forward.recheck(&plain).unwrap();
        assert!(!Arc::ptr_eq(
            &initial.history.0[2].names,
            &forward.history.0[2].names
        ));
        assert!(!Arc::ptr_eq(
            &forward.history.0[2].names,
            &back.history.0[2].names
        ));
        assert_eq!(initial.replay(source, "use = answer"), Ok(1));
    }

    #[test]
    fn binder_dot_is_independent_of_module_qualification() -> Result<(), String> {
        let entry = |ty: &str| format!("%import A\nfoo : type\nhere : foo\n%synth goal : {ty}");
        let tight = entry("0 A : type, x : A.foo");
        let modules = Modules::resolve("Main", &tight, |name| {
            assert_eq!(name, "A");
            Ok("foo : type\nthere : foo".into())
        })?;
        let checked = modules.checked(100_000)?;
        let proof = "goal = A x => here";
        let graph = checked.clone().compile_proof(&tight, proof)?;
        for ty in ["0 A : type, x : A. foo", "0 T : type, y : T.foo"] {
            let source = entry(ty);
            assert_eq!(checked.clone().compile_proof(&source, proof)?, graph);
            assert_eq!(checked.clone().replay(&source, &graph)?, 1);
        }

        // A is both the module name and a local type parameter.
        let qualified = entry("0 A : type, x : A. A::foo");
        let imported = "goal = A x => A::there";
        assert_eq!(checked.clone().replay(&qualified, imported)?, 1);
        assert!(checked.clone().replay(&tight, imported).is_err());
        assert!(checked.replay(&qualified, &graph).is_err());
        Ok(())
    }

    #[test]
    fn private_dependencies_and_entry_declarations_stay_scoped() {
        let source = "%import lib\n%synth goal : nat";
        let load = |index: &str| {
            Modules::resolve("main", source, |file| match file {
                "base" => Ok(format!("k = {index}")),
                "lib" => Ok("%import base\nsized : nat -> type\nentry : sized base::k\n\
                            forget : {0 n : nat} -> sized n -o nat"
                    .into()),
                _ => unreachable!(),
            })
            .unwrap()
        };
        let modules = load("1");
        let mut p = discovery(source);
        Scope::make_mut(&mut p.scope).insert("base::k".into(), "base::k".into());
        let (mut k, imports) = modules.for_proof(&mut p, 100_000).unwrap();
        k.declare("extra", crate::lf::NAT, None).unwrap();
        for name in ["base::k", "extra", "goal"] {
            let proof = format!("goal = {name}");
            assert!(imports.clone().replay(source, &proof).is_err());
        }

        let proof = "goal = lib::forget lib::entry";
        let graph = imports.clone().compile_proof(source, proof).unwrap();
        assert!(graph.contains("base::k"));
        assert_eq!(imports.clone().replay(source, &graph), Ok(1));
        assert_eq!(
            imports.clone().compile_proof(source, &graph),
            Ok(graph.clone())
        );
        // A new revision changes the private definition but preserves its
        // type. It still accepts the text and rejects the old graph.
        let other = load("2");
        let revised = other.checked(100_000).unwrap();
        assert_eq!(revised.clone().replay(source, proof), Ok(1));
        assert!(revised.replay(source, &graph).is_err());
        assert_eq!(imports.replay(source, &graph), Ok(1));
    }

    #[test]
    fn replay_rechecks_the_transitive_revision_and_current_visibility() {
        let source = "%import left\n%import right\n%open right\n%synth use : nat";
        let revision = |old: &Modules, src: &str, hidden: &str| {
            old.revision("main", src, |file| match file {
                "shared" => Ok("z = 1".into()),
                "left" => Ok("%import shared\nv = shared::z".into()),
                "hidden" => Ok(hidden.into()),
                "right" => Ok("%import shared\n%import hidden\nv = add shared::z hidden::x".into()),
                _ => unreachable!(),
            })
            .unwrap()
        };
        let base = revision(&Modules::default(), source, "x = 7");
        let original = base.checked(50_000).unwrap();
        let text = "use = v";
        let right = original.clone().compile_proof(source, text).unwrap();
        let left = original
            .clone()
            .compile_proof(source, "use = left::v")
            .unwrap();
        assert_ne!(left, right);

        // An unchanged importer still sees the new private definition.
        // The other branch of the diamond remains a valid proof.
        let changed = revision(&base, source, "x = add 3 4");
        let mut current = original
            .recheck(&changed)
            .unwrap()
            .statement(source)
            .unwrap();
        assert!(current.replay(&right).is_err());
        assert_eq!(current.replay(&left), Ok(1));
        assert_eq!(
            current.compile_proof(text),
            changed.checked(50_000).unwrap().compile_proof(source, text)
        );
        assert!(current.replay("use = hidden::x").is_err());

        // The verifier selects the open set and entry independently.
        let opened = source.replace("%open right", "%open left");
        let other = revision(&base, &opened, "x = 7");
        let edited = original.recheck(&other).unwrap();
        assert_eq!(edited.clone().compile_proof(&opened, text).unwrap(), left);
        assert!(edited.replay(source, &right).is_err());
        let reordered = "%import right\n%import left\n%open right\n%synth use : nat";
        let reverse = revision(&base, reordered, "x = 7");
        assert_eq!(
            original
                .recheck(&reverse)
                .unwrap()
                .compile_proof(reordered, text)
                .unwrap(),
            right
        );
        let conflict = source.replace("%open right", "%open right\n%open left");
        let ambiguous = revision(&base, &conflict, "x = 7");
        assert!(original
            .recheck(&ambiguous)
            .err()
            .unwrap()
            .contains("ambiguous"));
        let invalid = revision(&base, source, "x = 7\nimpossible : void = 0");
        assert!(original.recheck(&invalid).is_err());
        assert_eq!(original.replay(source, &right), Ok(1));
    }

    #[test]
    fn a_retained_order_checks_new_clauses_and_a_new_order_checks_retained_source() {
        let entry = "%import rules\n%open rules\n%synth use : nat";
        let syntax = "tm : type\ns : tm -> tm\nr : tm -> tm -> type\nu : tm -> tm -> tm -> type\n\
                    %mode r +X -Y\n%mode u +K +X -Y";
        let group = "%import syntax\n%open syntax\n%terminates X (r X _) (u _ X _)";
        let clauses = "%import syntax\n%import group\n%open syntax\n\
                     rs : u (s X) X Y -> r (s X) Y\nus : r X Y -> u K (s X) Y\nanswer = 7";
        let revision = |old: &Modules, order: &str, rules: &str| {
            old.revision("main", entry, |file| {
                Ok(match file {
                    "syntax" => syntax,
                    "group" => order,
                    "rules" => rules,
                    _ => unreachable!(),
                }
                .into())
            })
            .unwrap()
        };
        let base = revision(&Modules::default(), group, clauses);
        let prior = base.checked(50_000).unwrap();
        let proof = "use = answer";
        let graph = prior.clone().compile_proof(entry, proof).unwrap();
        // The imported order precedes a changed member clause. Then
        // move one member's decreasing input and leave both clauses alone.
        for invalid in [
            revision(&base, group, &clauses.replace("u (s X) X", "u X (s X)")),
            revision(&base, &group.replace("u _ X _", "u X _ _"), clauses),
        ] {
            let cold = invalid.checked(50_000).err().unwrap();
            assert!(cold.contains("does not decrease"), "{cold}");
            assert_eq!(prior.recheck(&invalid).err().unwrap(), cold);
        }
        let edited = revision(
            &base,
            group,
            &clauses.replace("u K (s X) Y", "u K (s (s X)) Y"),
        );
        let current = prior.recheck(&edited).unwrap();
        assert_eq!(current.clone().replay(entry, &graph), Ok(1));
        assert!(current.replay(entry, "use = syntax::s").is_err());
        assert_eq!(prior.replay(entry, &graph), Ok(1));
    }

    #[test]
    fn a_reused_discovery_prefix_charges_exactly_the_cold_verification_budget() {
        for source in [
            "%import left\n%import right\n%synth use : nat",
            // The module `left` depends only on `types` and can move.
            "%import types\n%import right\n%import left\n%synth use : nat",
        ] {
            let graph = |rhs: &str| {
                Modules::resolve("main", source, |file| match file {
                    "types" => Ok("alias : type = nat\np : nat -> type".into()),
                    "left" => Ok("%import types\nrule : (n : types::alias) -> types::p n".into()),
                    "right" => Ok(format!("answer = {rhs}")),
                    _ => unreachable!(),
                })
                .unwrap()
            };
            let before = graph("7");
            let after = graph("add 3 4");
            let proof = "use = add right::answer 0";
            let verify = |checked: CheckedImports| checked.replay(source, proof);
            let mut enough = 100_000;
            let mut small = 0;
            while enough - small > 1 {
                let budget = (small + enough) / 2;
                let cold = after.checked(budget).and_then(verify);
                if let Ok(previous) = before.checked(budget) {
                    assert_eq!(previous.recheck(&after).and_then(verify), cold);
                }
                if let Ok((_, previous)) = before.for_proof(&mut discovery(source), budget) {
                    assert_eq!(previous.recheck(&after).and_then(verify), cold);
                }
                if cold.is_ok() {
                    enough = budget;
                } else {
                    small = budget;
                }
            }
            assert!(enough < 100_000 && small > 0);
        }
    }

    #[test]
    fn library_activation_belongs_to_one_file_and_revision() {
        let source = "%import first\n%import second\n%use lists\n%use foundation\n\
                      %synth answer : eq (list nat) [] []";
        let proof = "answer = refl (list nat) []";
        let graph = |imports: CheckedImports| imports.compile_proof(source, proof);
        let revision = |old: &Modules, second: &str| {
            old.revision("main", source, |file| match file {
                "first" => Ok("%use lists\n%use foundation".into()),
                "second" => Ok(second.into()),
                _ => unreachable!(),
            })
            .unwrap()
        };
        let base = revision(&Modules::default(), "extra : nat");
        let repeated = revision(&base, "%use foundation\n%use lists\nextra : nat");
        let original = base.checked(100_000).unwrap();
        for bad in [
            "x : list nat = []",
            "list_ind : nat\n%use lists",
            "refl : nat\n%use foundation",
        ] {
            let broken = revision(&base, bad);
            assert!(original.recheck(&broken).is_err());
        }
        let expected = graph(original.clone()).unwrap();
        let mut statement = original
            .recheck(&repeated)
            .unwrap()
            .statement(source)
            .unwrap();
        assert_eq!(statement.replay(&expected), Ok(1));
        assert_eq!(statement.compile_proof(proof), Ok(expected));

        // Opening the same checked declarations costs no second installation.
        // The retained prefix and either cold path agree at the fuel boundary.
        let (mut lo, mut hi) = (0, 100_000);
        while hi - lo > 1 {
            let fuel = (lo + hi) / 2;
            let cold = base.checked(fuel).and_then(graph);
            assert_eq!(cold, repeated.checked(fuel).and_then(graph));
            if let Ok(prior) = base.checked(fuel) {
                assert_eq!(cold, prior.recheck(&repeated).and_then(graph));
            }
            if cold.is_ok() {
                hi = fuel;
            } else {
                lo = fuel;
            }
        }
        assert!(lo > 0 && hi < 100_000);
    }

    #[test]
    fn failed_import_restores_the_callers_signature() {
        let source = "%import broken";
        let modules = Modules::resolve("main", source, |_| {
            Ok("%use lists\n%use foundation\njunk : nat\nbroken : void = 0".into())
        })
        .unwrap();
        let mut k = Kernel::new(100_000);
        let mut p = Parser::new(source).unwrap();
        assert!(modules.prepare(&mut p, &mut k).is_err());
        assert!(!k.declared("junk") && !k.declared("broken::junk"));
        assert!(!k.declared("eq") && k.list_ops().is_none());
        Parser::new("eq : nat\nlist : nat")
            .unwrap()
            .run(&mut k, false)
            .unwrap();
    }

    #[test]
    fn imported_projection_preserves_the_standalone_fuel_boundary() {
        // Discovery normalizes alias domains to emit natural-number
        // guards. Verification never pays for this projection.
        let source = "%import a\n%import b\n%open b\n%open a\n%synth goal : nat";
        let modules = Modules::resolve("main", source, |file| match file {
            "types" => Ok("alias : type = nat\np : nat -> type".into()),
            "a" => Ok("%import types\na : (n : types::alias) -> types::p n".into()),
            "b" => Ok("%import types\nb : (n : types::alias) -> types::p n".into()),
            _ => unreachable!(),
        })
        .unwrap();
        let proof = "goal = add 1 (mul 2 3)";
        let mut p = discovery(source);
        let (_, checked) = modules.for_proof(&mut p, 100_000).unwrap();
        let labels: Vec<_> = p.program.clauses.iter().map(|c| c.label.as_str()).collect();
        assert_eq!(labels, ["b::b", "a::a"]);
        let graph = checked.compile_proof(source, proof).unwrap();
        for certificate in [proof, &graph] {
            let mut failed = 0;
            let mut enough = 100_000;
            while enough - failed > 1 {
                let budget = (enough + failed) / 2;
                let verify = |imports: CheckedImports| imports.replay(source, certificate);
                let fresh = modules.checked(budget).and_then(verify);
                if let Ok((_, warm)) = modules.for_proof(&mut discovery(source), budget) {
                    assert_eq!(verify(warm), fresh, "budget {budget}");
                } else {
                    assert!(fresh.is_err());
                }
                if fresh.is_ok() {
                    enough = budget;
                } else {
                    failed = budget;
                }
            }
            assert!(enough < 100_000);
        }
    }
}
