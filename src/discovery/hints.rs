//! Read only the typed requests reached on a rejected ordinary walk.
//! No suffix parser, Cartesian enumeration or negative verdict.
use crate::lf::{Id, Kernel, Node};
use crate::lf_parse::Candidates;
use crate::matching::Work;
use std::collections::HashMap;

// One compatible public fact links the positions of previous fills
// to offsets in the original declaration prefix. No trial IDs survive.
type Pin = (usize, usize);
type Row = Vec<Vec<Pin>>;

struct Problem {
    slots: usize,
    rows: Vec<Row>,
}

#[derive(Default)]
pub(super) struct Hints {
    base: Option<usize>,
    picks: Vec<Option<usize>>,
    pending: Option<Problem>,
    active: Option<Problem>,
    spent: usize,
    retry: usize,
}

impl Hints {
    // Spend at most one eighth of the actual non-advisory work so
    // far, and one thirty-second of the total walk. Leave both the
    // current probe and the global budget room to continue.
    fn credit(&self, k: &Kernel, budget: usize) -> usize {
        let paid = budget
            .saturating_sub(k.remaining_steps())
            .saturating_sub(self.spent);
        (paid / 8)
            .min(budget / 32)
            .saturating_sub(self.spent)
            .min(k.remaining_steps() / 32)
            .min(k.available_steps().saturating_sub(1))
    }

    pub(super) fn contiguous(&mut self, slot: usize, n: usize) -> bool {
        n.checked_sub(slot) == Some(*self.base.get_or_insert(n))
    }

    pub(super) fn hint(
        &mut self,
        k: &mut Kernel,
        budget: usize,
        source: Candidates<'_>,
        slot: usize,
    ) -> Option<Id> {
        let objects = source.objects;
        let base = self.base?;
        let index = match *self.picks.get(slot)? {
            Some(index) => index,
            None => {
                let plan = self.active.as_ref()?;
                let credit = self.credit(k, budget);
                let mut work = Work::new(credit, credit);
                let offer = plan.offer(slot, |i, p| source.binds(k, base + i, p), &mut work);
                self.spent += work.spent();
                k.charge(work.spent());
                offer?
            }
        };
        // Prepay the bounded scan for this declaration in the actual
        // plan order. An inapplicable proposal buys no rejection.
        let cost = objects.len() + usize::from(!source.scope.is_empty());
        if cost > self.credit(k, budget) {
            return None;
        }
        self.spent += cost;
        k.charge(cost);
        let id = *objects[..base].get(index)?;
        (source.scope.is_empty() || source.visible_name(k, id)).then_some(id)
    }

    pub(super) fn rejected(
        &mut self,
        k: &mut Kernel,
        budget: usize,
        source: Candidates<'_>,
        ty: Id,
        slot: usize,
    ) {
        let credit = self.credit(k, budget);
        let mut work = Work::new(credit, credit);
        // A later trial might fail earlier. A solved prefix needs no
        // revision until we reach another dependent request.
        if slot > self.picks.len()
            && self.pending.as_ref().is_none_or(|p| slot > p.slots)
            && matches!(k.node(ty), Node::App(..))
            && credit >= self.retry.max(source.objects.len())
        {
            if let Some(problem) = collect(k, source, slot, ty, &mut work) {
                self.pending = Some(problem);
                self.retry = 0;
            } else {
                self.retry = credit.saturating_mul(2);
            }
        }
        // Save the reached rows even if we need another paid rejection
        // before enough credit exists to propagate their constraints.
        if let Some(problem) = self.pending.as_mut() {
            match problem.solve(&mut work) {
                Some(Ok(picks)) => {
                    self.picks = picks;
                    self.active = self.pending.take().filter(|p| !p.rows.is_empty());
                }
                Some(Err(())) => {
                    self.picks.clear();
                    self.active = None;
                    self.pending = None;
                    self.retry = usize::MAX;
                }
                None => {}
            }
        }
        self.spent += work.spent();
        k.charge(work.spent());
    }
}

// Both sides read application spines in the same outside-in order.
fn spine(k: &Kernel, mut t: Id, work: &mut Work) -> Option<(Id, Vec<Id>)> {
    work.take(1)?;
    let mut args = Vec::new();
    while let Node::App(f, x) = k.node(t) {
        work.take(1)?;
        args.push(x);
        t = f;
    }
    Some((t, args))
}

fn collect(
    k: &Kernel,
    source: Candidates<'_>,
    slot: usize,
    ty: Id,
    work: &mut Work,
) -> Option<Problem> {
    let (catalog, earlier) = source.objects.split_at(source.objects.len() - slot);
    work.take(source.objects.len())?;
    // Only the original local and explicitly opened objects can be
    // proposed. A qualified name alone need not be a search candidate.
    let scoped = !source.scope.is_empty();
    if scoped {
        // Check one spelling per catalog entry and goal head.
        work.take(source.objects.len() + 1)?;
    }
    let visible = |id| !scoped || source.visible_name(k, id);
    let ids: HashMap<_, _> = catalog
        .iter()
        .copied()
        .enumerate()
        .filter(|&(_, id)| visible(id))
        .map(|(i, id)| (id, i))
        .collect();
    let slots: HashMap<_, _> = earlier
        .iter()
        .copied()
        .enumerate()
        .map(|(i, id)| (id, i))
        .collect();
    let mut requests = HashMap::new();
    let mut rows = Vec::new();
    let mut linked = vec![false; earlier.len() + 1];
    for (i, goal) in earlier
        .iter()
        .map(|&x| k.constant_type(x))
        .chain([ty])
        .enumerate()
    {
        let (head, args) = spine(k, goal, work)?;
        if !matches!(k.node(head), Node::Const) || !visible(head) {
            return None;
        }
        // A nullary goal contributes a slot but no relation. Its type
        // can have a public alias. Never inspect that alias's body.
        if args.is_empty() {
            continue;
        }
        k.rigid_head(head)?;
        if scoped {
            work.take(args.len())?;
        }
        for x in &args {
            if let Some(&slot) = slots.get(x) {
                linked[slot] = true;
            } else if !visible(*x) {
                return None;
            }
        }
        requests
            .entry((head, args.len()))
            .or_insert_with(Vec::new)
            .push((rows.len(), i, args));
        rows.push(Row::new());
    }
    for (j, &id) in catalog.iter().enumerate() {
        if scoped && !ids.contains_key(&id) {
            continue;
        }
        let (head, values) = spine(k, k.constant_type(id), work)?;
        let Some(needs) = requests.get(&(head, values.len())) else {
            continue;
        };
        if k.rigid_head(id).is_none() {
            continue;
        }
        'need: for (i, goal, args) in needs {
            work.take(1 + args.len())?;
            let mut pins = Vec::new();
            for (x, value) in args.iter().zip(&values) {
                if let Some(&a) = slots.get(x) {
                    let Some(&p) = ids.get(value) else {
                        continue 'need;
                    };
                    work.take(pins.len())?;
                    if pins.iter().any(|&(b, q)| a == b && p != q) {
                        continue 'need;
                    }
                    pins.push((a, p));
                } else if value != x || !matches!(k.node(*x), Node::Const) {
                    continue 'need;
                }
            }
            if linked[*goal] {
                pins.push((*goal, j));
            }
            rows[*i].push(pins);
        }
    }
    Some(Problem {
        slots: earlier.len(),
        rows,
    })
}

impl Problem {
    // Filter a flexible relation against what the live prefix actually
    // selected this trial, even when it overrode an earlier preference.
    fn offer(
        &self,
        slot: usize,
        binds: impl Fn(usize, usize) -> bool,
        work: &mut Work,
    ) -> Option<usize> {
        if slot == 0 {
            return None;
        }
        for row in &self.rows {
            work.take(1)?;
            let first = row.first()?;
            work.take(first.len())?;
            if !first.iter().any(|&(i, _)| i == slot) || !first.iter().any(|&(i, _)| i < slot) {
                continue;
            }
            for pins in row {
                work.take(1 + pins.len())?;
                if pins.iter().all(|&(i, p)| i >= slot || binds(i, p)) {
                    return pins.iter().find(|&&(i, _)| i == slot).map(|pin| pin.1);
                }
            }
        }
        None
    }

    fn solve(&mut self, work: &mut Work) -> Option<Result<Vec<Option<usize>>, ()>> {
        work.take(self.slots + self.rows.len())?;
        let mut picks = vec![None; self.slots];
        loop {
            let mut progress = false;
            for row in self.rows.iter_mut().rev() {
                work.take(row.len() + 1)?;
                let mut j = 0;
                while j < row.len() {
                    work.take(row[j].len())?;
                    if row[j]
                        .iter()
                        .any(|&(slot, id)| picks[slot].is_some_and(|p| p != id))
                    {
                        row.swap_remove(j);
                    } else {
                        j += 1;
                    }
                }
                if row.is_empty() {
                    return Some(Err(()));
                }
                if row.len() == 1 {
                    for &(slot, id) in &row[0] {
                        progress |= picks[slot].is_none();
                        picks[slot] = Some(id);
                    }
                }
            }
            if !progress || self.rows.iter().all(|r| r.len() == 1) {
                self.rows.retain(|r| r.len() > 1);
                return Some(Ok(picks));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::discovery::{entry, parser};
    use crate::lf_parse::{Modules, Obligation, Request};
    use crate::DEFAULT_STEPS;

    #[test]
    fn checked_offsets_follow_the_current_trial() -> Result<(), String> {
        let source = "a : type\nx : a\ny : a\nf : a -> a\np : a -> a -> type\n\
                      left : p x y\nright : p y x\n\
                      %synth first : a\n%synth second : a\n%synth ticket : p first second";
        let mut input = parser(source)?;
        let mut kernel = Kernel::new(DEFAULT_STEPS);
        let mut request = input.synthesis(&mut kernel, false)?.unwrap();
        // Model an already paid search when testing the advisory budget.
        let mut left = request.remaining() / 2;
        let mut hints = Hints::default();
        // A different-sized first body shifts arena addresses on replay.
        // Only the exact checked atom can select a matching second one.
        for (initial, expected) in [
            ("f x", None),
            ("x", Some("y")),
            ("f x", None),
            ("y", Some("x")),
        ] {
            let mut slot = 0;
            request.follow(&mut left, false, |k, goal| {
                let Obligation::Fill(src, Request::Synthesize(ty)) = goal else {
                    panic!()
                };
                assert!(hints.contiguous(slot, src.objects.len()));
                slot += 1;
                match slot {
                    1 => Ok(Some(initial.into())),
                    2 => {
                        if !hints.picks.is_empty() {
                            let next = hints.hint(k, DEFAULT_STEPS, src, 1);
                            assert_eq!(next.and_then(|id| k.spelling(id)), expected);
                        }
                        Ok(Some("x".into()))
                    }
                    _ => {
                        if hints.picks.is_empty() {
                            let mut problem = collect(
                                k,
                                src,
                                slot - 1,
                                ty,
                                &mut Work::new(DEFAULT_STEPS, DEFAULT_STEPS),
                            )
                            .unwrap();
                            assert_eq!(problem.solve(&mut Work::new(0, 0)), None);
                            hints.pending = Some(problem);
                            // Retry on a shorter failed prefix.
                            let catalog = Candidates {
                                objects: &src.objects[..hints.base.unwrap()],
                                ..src
                            };
                            hints.rejected(k, DEFAULT_STEPS, catalog, ty, 0);
                            assert!(hints.active.is_some());
                        }
                        Ok(None)
                    }
                }
            })?;
            assert_eq!(slot, 3);
        }
        Ok(())
    }

    #[test]
    fn unsupported_alternative_survives_bad_singleton() -> Result<(), String> {
        // The only direct fact for p points at y. A later request
        // instead needs z, whose p witness requires an application.
        let source = "a : type\nx : a\ny : a\nz : a\np : a -> type\npy : p y\n\
                      b : type\nw : b\nalt : b -o p z\nq : a -> type\nqz : q z\n\
                      %synth pick : a\n%synth prior : p pick\n%synth later : q pick";
        // Verify this really is a misleading advisory singleton,
        // independent of the order chosen by ordinary search.
        let mut trial = parser(source)?;
        let mut kernel = Kernel::new(DEFAULT_STEPS);
        let mut request = trial.synthesis(&mut kernel, false)?.unwrap();
        let mut left = request.remaining() / 2;
        let mut hints = Hints::default();
        let mut first = true;
        request.follow(&mut left, false, |k, goal| {
            let Obligation::Fill(src, Request::Synthesize(ty)) = goal else {
                panic!()
            };
            if first {
                first = false;
                assert!(hints.contiguous(0, src.objects.len()));
                return Ok(Some("x".into()));
            }
            hints.rejected(k, DEFAULT_STEPS, src, ty, 1);
            let suggested = hints.picks[0].unwrap();
            assert_eq!(k.spelling(src.objects[suggested]), Some("y"));
            Ok(None)
        })?;
        assert!(!hints.picks.is_empty());

        let mut input = parser(source)?;
        let text = entry(
            &mut input,
            &mut Kernel::new(DEFAULT_STEPS),
            &crate::cli::Output::Proof(crate::cli::ProofFormat::Text),
            false,
            None,
            None,
            DEFAULT_STEPS,
        )?
        .unwrap();
        assert_eq!(
            crate::lf_parse::replay(&Modules::default(), source, &text, DEFAULT_STEPS)?,
            3
        );
        assert!(text.contains("pick = z"));
        Ok(())
    }

    #[test]
    fn open_offers_preserve_declaration_identities() -> Result<(), String> {
        for direct in [false, true] {
            let import = if direct { "%import vault\n" } else { "" };
            let source = format!(
                "{import}%import shelf\n%open shelf\n%synth pick : token\n\
                 %synth ticket : p pick\n%synth gate : q pick"
            );
            let modules = Modules::resolve("client", &source, |name| {
                Ok(match name {
                    "vault" => "token : type\nx : token",
                    "shelf" => {
                        "%import vault\ntoken : type = vault::token\n\
                    z : token\nx : token = vault::x\ny : token\np : token -> type\n\
                    px : p vault::x\npy : p y\nq : token -> type\nqx : q x"
                    }
                    _ => unreachable!(),
                }
                .into())
            })?;
            let setup = || -> Result<_, String> {
                let mut input = parser(&source)?;
                let mut k = Kernel::new(DEFAULT_STEPS);
                modules.prepare(&mut input, &mut k)?;
                Ok((input, k))
            };
            let (mut input, mut k) = setup()?;
            let mut request = input.synthesis(&mut k, false)?.unwrap();
            let mut left = request.remaining() / 2;
            let mut hints = Hints::default();
            request.follow(&mut left, false, |k, goal| {
                let Obligation::Fill(src, Request::Synthesize(ty)) = goal else {
                    panic!()
                };
                if hints.base.is_none() {
                    assert!(hints.contiguous(0, src.objects.len()));
                    return Ok(Some("shelf::z".into()));
                }
                // A direct import permits naming vault::x but never
                // offers it. The open shelf::x is a different declaration.
                let original = k.lookup("vault::x")?;
                assert_eq!(src.visible_name(k, original), direct);
                assert!(!src.objects.contains(&original));
                hints.rejected(k, DEFAULT_STEPS, src, ty, 1);
                Ok(None)
            })?;
            request.follow(&mut left, false, |k, goal| {
                let Obligation::Fill(src, _) = goal else {
                    panic!()
                };
                assert_eq!(
                    hints.hint(k, DEFAULT_STEPS, src, 0),
                    Some(k.lookup("shelf::y")?)
                );
                Ok(None)
            })?;

            // The advice cannot close the only successful alternative.
            // Conversion through the public alias makes px usable there.
            let (mut input, mut k) = setup()?;
            let answer = entry(
                &mut input,
                &mut k,
                &crate::cli::Output::Proof(crate::cli::ProofFormat::Text),
                false,
                None,
                None,
                DEFAULT_STEPS,
            )?
            .unwrap();
            assert!(answer.contains("pick = shelf::x"));
            assert_eq!(
                crate::lf_parse::replay(&modules, &source, &answer, DEFAULT_STEPS)?,
                3
            );
        }
        Ok(())
    }
}
