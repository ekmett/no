//! Entry checkpoints are reusable at checked declaration boundaries.
//! Restoring after any suffix is equivalent to starting that suffix
//! afresh, except for work spent and cancellation. Inner branches must
//! finish before restoring their enclosing prefix.
use super::{library, Id, Kernel, Member, Parser, Scope, Search};
use crate::lf::Mark;

#[derive(Default)]
pub(super) struct Journal {
    pub(super) rules: Vec<String>,
    pub(super) heads: Vec<String>,
    pub(super) renames: Vec<library::Rename>,
}

pub(super) struct Checkpoint {
    kernel: Mark,
    at: usize,
    scope: Scope,
    inferred: Vec<(usize, Id)>,
    members: Vec<Member>,
    method_family: Option<Id>,
    projection: usize,
    reports: usize,
    certificates: usize,
    objects: usize,
    pending: usize,
    rules: usize,
    heads: usize,
    renames: usize,
    offers: usize,
    clauses: usize,
    candidates: usize,
    constraints: std::ops::Range<usize>,
}

impl Checkpoint {
    pub(super) fn capture(p: &Parser, k: &Kernel) -> Self {
        Self {
            kernel: k.mark(),
            at: p.at,
            scope: p.scope.clone(),
            inferred: p.inferred.clone(),
            members: p.members.clone(),
            method_family: p.method_family,
            projection: p.projection,
            reports: p.reports.len(),
            certificates: p.certificates.len(),
            objects: p.objects.len(),
            pending: p.pending_search.len(),
            rules: p.journal.rules.len(),
            heads: p.journal.heads.len(),
            renames: p.journal.renames.len(),
            offers: p.program.offers.len(),
            clauses: p.program.clauses.len(),
            candidates: p.program.candidates.len(),
            constraints: p.program.constraint_clauses.clone(),
        }
    }

    pub(super) fn restore(&self, p: &mut Parser, k: &mut Kernel) {
        k.discard_failed(self.kernel);
        for change in p.journal.renames.drain(self.renames..).rev() {
            change.undo(&mut p.program.clauses);
        }
        for name in p.journal.rules.drain(self.rules..) {
            p.rules.remove(&name);
        }
        for head in p.journal.heads.drain(self.heads..) {
            p.search_heads.remove(&head);
        }
        if p.at != self.at || p.objects.len() != self.objects {
            p.program
                .discard_declarations(k, &p.objects[self.objects..]);
        }
        p.program.offers.truncate(self.offers);
        p.program.clauses.truncate(self.clauses);
        p.program.candidates.truncate(self.candidates);
        p.program.constraint_clauses = self.constraints.clone();
        p.objects.truncate(self.objects);
        p.pending_search.truncate(self.pending);
        p.reports.truncate(self.reports);
        p.certificates.truncate(self.certificates);
        p.projection = self.projection;
        p.scope = self.scope.clone();
        p.members.clone_from(&self.members);
        p.method_family = self.method_family;
        p.inferred.clone_from(&self.inferred);

        // A malformed declaration can leave open local definitions or
        // move the error site back inside a block already read.
        if p.at != self.at {
            p.written.retain(|&id| k.contains_node(id));
            for (offset, token) in p.tokens[self.at..].iter_mut().enumerate() {
                token.local = None;
                if self.at + offset >= p.at && token.ends_declaration() {
                    break;
                }
            }
        }
        p.at = self.at;
        p.locals.clear();
        p.blocks.clear_scopes();
        p.bindings.clear();
        p.search = false;
        p.query = None;
        p.markers = None;
        p.free = None;
    }
}

// Only a complete entry can consume pending search rows. Lowering a rule
// appends a clause. Queries can also rewrite existing clauses and indexes,
// so project those into a separate output only at a query leaf.
pub(super) fn finalize<T>(
    p: &mut Parser,
    k: &mut Kernel,
    finish: impl FnOnce(&mut Parser, &mut Kernel) -> Result<Option<T>, String>,
) -> Result<Option<T>, String> {
    k.charge(p.pending_search.len());
    k.check_budget()?;
    let queries = p
        .pending_search
        .iter()
        .any(|(_, _, form)| matches!(form, Search::Query { .. }));
    let original = if queries {
        let input = p.program.projection_input(k)?;
        Some(std::mem::replace(&mut p.program, input))
    } else {
        None
    };
    let pending = p.pending_search.clone();
    let result = finish(p, k).and_then(|value| k.check_budget().map(|()| value));
    if !matches!(result, Ok(Some(_))) {
        if let Some(source) = original {
            p.program = source;
        }
        p.pending_search = pending;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf_parse::{Discovery, Modules};

    #[test]
    fn cancellation_rejects_even_the_last_query_result() -> Result<(), String> {
        use crate::lf::Interrupt;
        use crate::lf_parse::Obligation;
        let stop = Interrupt::default();
        let mut k = Kernel::new(10_000);
        k.set_interrupt(&stop);
        let mut p = Parser::new("%synth x : nat\n%query lt x 2")?.with_discovery(Discovery {
            produce: |_, _, _| unreachable!(),
            lower: |_, _, _, _, _, _| (),
        });
        let mut walk = p.synthesis(&mut k, true)?.unwrap();
        let mut left = walk.remaining();
        let result = walk.follow(&mut left, true, |_, request| {
            if matches!(request, Obligation::Queries(..)) {
                stop.cancel();
            }
            Ok(Some("1".into()))
        });
        assert!(result.unwrap_err().contains("cancelled"));
        assert!(!k.declared("x"));
        assert!(p.certificates.is_empty() && p.program.queries.is_empty());
        assert!(k.check_budget().unwrap_err().contains("cancelled"));
        Ok(())
    }

    #[test]
    fn nested_retries_match_a_fresh_entry() -> Result<(), String> {
        let source = "%import a\n%open a\n%rule r : path 1\n%use relations\n\
                      %synth x : nat\n%rule s : path 2\n\
                      %class action a where\n  start : a\n\
                      %instance action nat where\n  start = x\n\
                      %query path X";
        let modules = Modules::resolve("main", source, |_| {
            Ok("%use relations\nfact : append {nat} [] [] []".into())
        })?;
        let entry = || -> Result<_, String> {
            let mut p = Parser::new(source)?.with_discovery(Discovery {
                produce: |_, _, _| Ok("1".into()),
                lower: |_, _, _, _, _, _| (),
            });
            let mut k = Kernel::new(1_000_000);
            modules.prepare(&mut p, &mut k)?;
            Ok((p, k))
        };
        let (mut fresh, mut control) = entry()?;
        fresh.run(&mut control, true)?;
        let (mut p, mut k) = entry()?;
        p.start(&mut k)?;
        let outer = Checkpoint::capture(&p, &k);
        for _ in 0..2 {
            p.start(&mut k)?;
            let inner = Checkpoint::capture(&p, &k);
            for _ in 0..2 {
                while !p.peek().is_empty() {
                    p.declaration(&mut k, None)?;
                }
                let before = k.remaining_steps();
                finalize(&mut p, &mut k, |p, k| {
                    p.finish_program(k)?;
                    assert_eq!(p.program.queries.len(), 1);
                    Ok(None::<()>)
                })?;
                inner.restore(&mut p, &mut k);
                assert!(k.remaining_steps() < before);
                assert!(!k.declared("x"));
            }
            outer.restore(&mut p, &mut k);
            assert!(!k.declared("append"));
            assert_eq!(p.program.clauses[0].name, "@relations::append");
        }
        p.run(&mut k, true)?;
        assert_eq!(p.certificates, fresh.certificates);
        assert_eq!(p.objects, fresh.objects);
        assert_eq!(p.program.resolution, fresh.program.resolution);
        assert_eq!(p.program.queries.len(), fresh.program.queries.len());
        let names = |p: &Parser| {
            p.program
                .clauses
                .iter()
                .map(|c| c.name.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(names(&p), names(&fresh));
        Ok(())
    }
}
