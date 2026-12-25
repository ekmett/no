//! Observe the numeric overlay that supplies both sweeps. The slot
//! indices below stay local to the Rust and Lean comparisons.
use super::{Checked, Digits, Event, Field, Layout, Plan, RevisionProver, Stage, Tape, Visit};
use crate::{
    field::Element,
    tape::pressure::{self, Bytes},
    Producer,
};
use std::{
    cell::RefCell,
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

fn bank<T>(words: &super::Words<T>) -> Bytes {
    Bytes::from(&words.slots) + Bytes::from(&words.tokens) + Bytes::from(&words.digits)
}

pub(super) fn stage(edits: &super::Edits<'_>, delayed: &Vec<(usize, &str)>) {
    let numeric = Bytes::from(&edits.slots)
        + Bytes::from(&edits.tokens)
        + Bytes::from(&edits.digits.prefix)
        + Bytes::from(&edits.digits.active);
    if edits.tokens.is_empty() {
        assert_eq!(numeric, Bytes::default());
    }
    pressure::stage(numeric + Bytes::from(delayed));
}

// Exclude the fixed session/recipe from the per-assignment payload.
// The retained bank owns its text. A proposal borrows every spelling.
fn retained(session: &RevisionProver<'_>) -> usize {
    let bytes = bank(&session.previous);
    let text = session
        .previous
        .tokens
        .iter()
        .map(|s| s.len())
        .sum::<usize>();
    assert_eq!(
        session.retained_bytes(),
        size_of_val(session) + session.tape.bytes() + bytes.reserved + text
    );
    bytes.used + text
}

#[derive(Debug, PartialEq)]
struct Sweeps {
    forward: Vec<usize>,
    rows: Vec<[Element; 5]>,
    slots: Vec<(usize, Vec<Element>)>,
    reverse: Vec<usize>,
    opening: ([Element; 5], usize),
}

fn sweeps<'a, W: Into<Digits<'a>>>(
    tape: &Tape<'_>,
    layout: Layout,
    field: &Field,
    load: impl Fn(usize) -> W,
) -> Result<Sweeps, String> {
    let reads = RefCell::new(Vec::new());
    let at = |id| {
        reads.borrow_mut().push(id);
        load(id)
    };
    let mut slots = Vec::new();
    let rows: Vec<_> = tape
        .sweep(layout, field, at, |step, live| {
            slots.push((step.index, live.to_vec()))
        })
        .collect();
    let forward = reads.take();
    let weights = (1..=rows.len()).map(|i| field.project(&[i as u64]));
    let opening = tape.reverse_with(layout, field, at, weights, &[])?;
    Ok(Sweeps {
        forward,
        rows,
        slots,
        reverse: reads.into_inner(),
        opening,
    })
}

fn decimal<T: Into<u64> + Copy>(word: &[T]) -> String {
    no_numbers::decimal_limbs(
        word.chunks(2)
            .map(|p| {
                p[0].into() as u32 | (p.get(1).copied().map(Into::into).unwrap_or(0) as u32) << 16
            })
            .collect(),
    )
}

// Independently enumerate the physical slices in staging order.
pub(super) fn staged_slot(digits: &super::Staged, slot: usize, width: usize) -> &[u16] {
    digits
        .prefix
        .chunks_exact(width)
        .chain(digits.active.chunks_exact(width))
        .nth(slot)
        .unwrap()
}

// Compare equal-valued wires by actual storage address as well as by
// contents. A spelling change can reuse a word without staging a slot.
fn observe(view: Checked<'_>, f: &Field, text: &str) -> Result<(String, String, String), String> {
    let tape = &view.session.tape;
    let plan = tape.graph;
    let full = if text.starts_with("$boundary") {
        Tape::compile(plan)?.decode_boundary(text)?.materialize()
    } else {
        plan.words(text)?
    };
    let width = plan.bits / 16;
    let mut ids = Vec::new();
    let mut values = Vec::new();
    let mut literals = tape.literals.chunks_exact(width);
    for (id, word) in full.iter().enumerate() {
        match view.word(id) {
            Digits::Wide(got) => {
                assert!(plan.wires[id].is_some());
                assert_eq!(got, word);
                assert!(std::ptr::eq(got, literals.next().unwrap()));
                ids.push("l".to_owned());
                values.push(decimal(got));
            }
            Digits::Narrow(got) => {
                assert!(plan.wires[id].is_none());
                assert!(got.iter().copied().map(u64::from).eq(word.iter().copied()));
                let old = &view.session.previous;
                let (label, source) = if let Some(slot) = view.edits.slot(id) {
                    assert_ne!(old.word(id, width), Some(got));
                    (
                        format!("s{slot}"),
                        staged_slot(&view.edits.digits, slot, width),
                    )
                } else {
                    let slot = old.slot(id).unwrap();
                    (
                        format!("p{slot}"),
                        &old.digits[slot * width..(slot + 1) * width],
                    )
                };
                assert!(std::ptr::eq(got, source));
                ids.push(label);
                values.push(decimal(got));
            }
        }
    }
    assert_eq!(literals.len(), 0);
    let bytes = plan.bits / 8;
    let whole = super::BATCH_BYTES / bytes * bytes;
    let mut emitted = Vec::new();
    view.emit(|block| {
        let left = full.len() * bytes - emitted.len();
        assert_eq!(block.len(), whole.min(left));
        emitted.extend_from_slice(block);
    });
    let expected = full
        .iter()
        .flatten()
        .flat_map(|&digit| (digit as u16).to_le_bytes());
    assert!(emitted.iter().copied().eq(expected));
    let emitted: Vec<_> = emitted.iter().map(u8::to_string).collect();
    let packed = tape.compact(full)?;
    for layout in [Layout::Expanded, Layout::Residual] {
        let revised = sweeps(tape, layout, f, |id| view.word(id))?;
        let fresh = sweeps(tape, layout, f, |id| tape.input(id, &packed))?;
        assert_eq!(revised, fresh);
    }
    Ok((ids.join(" "), values.join(" "), emitted.join(" ")))
}

#[derive(Clone, Copy, PartialEq)]
enum Outcome {
    Accept,
    Fail,
    Reject,
}
use Outcome::*;

fn attempt(
    session: &mut RevisionProver<'_>,
    outcome: Outcome,
    text: &str,
    i: usize,
    layout: Layout,
) -> Result<(String, bool), String> {
    let nonce = [i as u8; 32];
    let plan = session.tape.graph;
    let record = plan.record(text);
    let pin = record.as_ref().map_or([0; 32], |r| r.root(&nonce));
    let snapshot = |s: &RevisionProver<'_>| {
        (
            s.previous.slots.clone(),
            s.previous.digits.clone(),
            s.previous.tokens.clone(),
            s.retained_bytes(),
            s.parsed_words(),
            s.exact_reused(),
        )
    };
    let before = snapshot(session);
    let owners: Vec<_> = session.previous.tokens.iter().map(|s| s.as_ptr()).collect();
    let mut trace = None;
    let mut generated_across_split = false;
    let mut decoded = Vec::new();
    let mut visits = Vec::new();
    let mut staged = Vec::new();
    let mut seen = vec![false; plan.wires.len()];
    let mut next_slot = 0;
    let mut writes = Vec::new();
    let mut copied = vec![false; before.1.len()];
    let width = plan.bits / 16;
    let watch = |event| match event {
        Event::Parsed(id) => {
            assert!(visits.is_empty() && writes.is_empty());
            assert!(plan.wires[id].is_none());
            decoded.push(id.to_string());
        }
        Event::Invalid(id) => {
            assert!(visits.is_empty() && writes.is_empty());
            assert!(plan.wires[id].is_none());
            decoded.push(format!("!{id}"));
        }
        Event::Stage(kind, id, slot) => {
            assert!(writes.is_empty() && plan.wires[id].is_none());
            assert!(!seen[id]);
            seen[id] = true;
            if kind == Stage::Deferred {
                assert_eq!(slot, usize::from(before.0[id]));
            } else {
                assert_eq!(slot, next_slot);
                next_slot += 1;
            }
            if kind == Stage::Generated {
                assert_eq!(plan.gates[visits.len()].reads()[2], id);
            } else {
                assert!(visits.is_empty());
                assert_eq!(decoded.last(), Some(&id.to_string()));
            }
            let tag = match kind {
                Stage::Supplied => 'a',
                Stage::Deferred => 'd',
                Stage::Generated => 'g',
            };
            staged.push(format!("{tag}{id}:{slot}"));
        }
        Event::Gate(i, result) => {
            assert!(writes.is_empty());
            assert_eq!(visits.len(), i);
            visits.push(result);
        }
        Event::Adopt => {
            assert!(before.0.is_empty() && writes.is_empty());
            writes.push("adopt".to_owned());
        }
        Event::Copy { id, src, dst } => {
            let slot = usize::from(before.0[id]);
            assert_eq!(dst, slot * width..(slot + 1) * width);
            assert_eq!(src.len(), width);
            assert!(!copied[dst.clone()].contains(&true));
            copied[dst.clone()].fill(true);
            writes.push(format!("m{id}:{src:?}:{dst:?}"));
        }
        Event::Spelling(slot) => writes.push(format!("s{slot}")),
    };
    let prior = retained(session);
    let (result, log) = pressure::measure(|| {
        session.prove_using(pin, &nonce, layout, text, watch, |view, f, table, point| {
            trace = Some(pressure::measure(|| observe(view, f, text)).0?);
            let cut = view.edits.digits.prefix.len() / width;
            let (first, last) = view.edits.tokens.split_at(cut);
            generated_across_split = first.contains(&"") && last.contains(&"");
            if outcome == Fail {
                return Err("injected after forward sweep".into());
            }
            f.extend(table, point)
        })
    });
    let mut payload = vec![prior, log.proposal.used];
    let field = std::iter::once(Bytes::default()).chain(log.samples);
    for cells in field {
        let extra = log.proposal + cells;
        assert!(extra.used <= extra.reserved);
        assert!(prior + extra.used <= before.3 + extra.reserved);
        payload.push(prior + extra.used);
    }
    payload.push(retained(session));
    let status = match outcome {
        Accept => {
            let proof = result?;
            assert_eq!(session.parsed_words(), decoded.len());
            assert_eq!(
                session.exact_reused(),
                visits.iter().filter(|&&e| e == Visit::Reuse).count()
            );
            let expected = record?.prove_with_layout(pin, &nonce, layout, Producer::Horner)?;
            assert_eq!(proof.statement, expected.statement);
            assert!(proof.proof == expected.proof);
            if !before.0.is_empty() {
                assert_eq!(session.previous.slots, before.0);
                // Independently mark whole destination words containing
                // any unequal digit. No other limb should be touched.
                let retained = &session.previous.digits;
                assert_eq!(retained.len(), before.1.len());
                for (k, mask) in copied.chunks_exact(width).enumerate() {
                    let block = k * width..(k + 1) * width;
                    let changed = retained[block.clone()] != before.1[block];
                    assert!(mask.iter().all(|&b| b == changed));
                }
            }
            "accept"
        }
        Fail | Reject => {
            assert!(writes.is_empty());
            assert_eq!(snapshot(session), before);
            let msg = result.err().expect("unexpected success");
            if outcome == Fail {
                assert_eq!(msg, "injected after forward sweep");
                "fail"
            } else {
                assert_ne!(msg, "integer commitment mismatch");
                "reject"
            }
        }
    };
    // Count payload changes from the two retained banks, independently
    // of the update events. Unchanged spellings keep their owner too.
    let (mut acquired, mut released, mut reused) = (0, 0, 0);
    for (i, current) in session.previous.tokens.iter().enumerate() {
        let Some(old) = before.2.get(i) else {
            acquired += current.len();
            continue;
        };
        if old.len() == current.len() {
            if !current.is_empty() {
                assert_eq!(current.as_ptr(), owners[i], "retained spelling {i}");
            }
            if old != current {
                reused += current.len();
            }
        } else {
            acquired += current.len();
            released += old.len();
        }
    }
    payload.extend([acquired, released, reused]);
    assert_eq!(trace.is_none(), outcome == Reject);
    if outcome == Reject {
        assert!(
            visits.is_empty() || matches!(visits.last(), Some(Visit::Failed | Visit::Overflow))
        );
    } else {
        assert_eq!(visits.len(), plan.gates.len());
    }
    let events: Vec<_> = visits
        .iter()
        .enumerate()
        .map(|(i, event)| {
            let kind = match event {
                Visit::Reuse => "r",
                Visit::Generated => "g",
                Visit::Same => "s",
                Visit::Checked => "c",
                Visit::Failed => "x",
                Visit::Overflow => "o",
            };
            format!("{kind}{i}")
        })
        .collect();
    let (sources, words, emitted) = trace.unwrap_or_default();
    let mut slots = Vec::new();
    let mut tokens = Vec::new();
    let mut values = Vec::new();
    for id in 0..plan.wires.len() {
        if let Some(s) = session.previous.slot(id) {
            slots.push(s.to_string());
            let token = std::str::from_utf8(&session.previous.tokens[s]).unwrap();
            tokens.push(if token.is_empty() { "-" } else { token });
            values.push(decimal(session.previous.word(id, plan.bits / 16).unwrap()));
        } else {
            slots.push("-".to_owned());
            tokens.push("-");
            if let Some(k) = &plan.wires[id] {
                values.push(k.clone());
            }
        }
    }
    if outcome == Accept {
        assert_eq!(values.join(" "), words);
    }
    let line = format!(
        "{status}|{sources}|{words}|{}|{}|{}|{}|{}|{emitted}|{}|{}",
        slots.join(" "),
        tokens.join(" "),
        events.join(" "),
        writes.join(" "),
        decoded.join(" "),
        staged.join(" "),
        payload
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(" ")
    );
    Ok((line, generated_across_split))
}

// The same full and compact records run against alternating sessions.
// Wire 5 is unused. The boundary supplies 1,4,5 before computing 0,3,2.
fn histories() -> Result<(String, String), String> {
    let program = |bits| {
        format!("NO-NAT-1 {bits}\nv\nv\nv\nv\nv\nv\nk 1\nk 1\nk 400\neq 6 7\nadd 4 1 0\nle 4 1\nmul 0 0 3\nadd 3 6 2\nlt 3 2\neq 0 0\nne 1 8\n")
    };
    let sources = [program(16), program(512)];
    let plans = [Plan::parse(&sources[0])?, Plan::parse(&sources[1])?];
    let mut sessions = [plans[0].prover()?, plans[1].prover()?];
    let huge = format!("$boundary 2{0} 1{0} 0", "0".repeat(70));
    let steps = [
        [(Fail, "$boundary 5 2 90"); 2],
        // Establish the retained slots in different orders.
        [
            (Accept, "$boundary 5 2 90"),
            (Accept, "$values 7 5 50 49 2 90"),
        ],
        // Observe the full prefix before an arity or spelling error.
        [(Reject, "$values ? 5 50 49 2 90"); 2],
        [(Reject, "$boundary ? 2 90"); 2],
        [(Reject, "$boundary 6 3 ?"); 2],
        [(Reject, "$boundary 6 3"); 2],
        [(Reject, "$boundary 6 3 91 0"); 2],
        [(Reject, "$values 007 6 82 81"); 2],
        [(Reject, "$values 9 6 82 81 3 91 0"); 2],
        [(Reject, "$values 9 6 82 81 3 ?"); 2],
        [(Fail, "$values 007 05 0050 49 02 91"); 2],
        [(Reject, "$boundary 05 2 90"); 2],
        [(Accept, "$values 007 05 0050 49 02 90"); 2],
        // Wire 1 was decoded. The cached spelling at 4 must still
        // pass the compact leading-zero test before a possible hit.
        [(Reject, "$boundary 6 02 90"); 2],
        // The sum stays 7. Its previous valid spelling must stay live.
        [(Accept, "$boundary 4 3 91"); 2],
        [(Fail, "$boundary 5 3 91"); 2],
        [(Reject, "$values 8 5 65 63 3 91"); 2],
        [(Accept, "$values 007 4 0050 49 3 91"); 2],
        [(Accept, "$boundary 5 3 91"); 2],
        [(Reject, "$values 8 5 65 64 3"); 2],
        [(Fail, "$values 8 5 65 64 3 92"); 2],
        [(Accept, "$boundary 5 3 92"); 2],
        // Both records yield the same sum. The first comparison must
        // reject before attempting a square that overflows at 16 bits.
        [(Reject, "$boundary 1 300 91"); 2],
        [
            (Reject, "$boundary 300 1 91"),
            (Accept, "$boundary 300 1 91"),
        ],
        // The reverse precedence: the narrow square overflows before
        // the final disequality, while the wider session reaches it.
        [(Reject, "$boundary 400 1 91"); 2],
        [(Reject, huge.as_str()), (Accept, huge.as_str())],
        [(Fail, "$boundary 4 4 91"); 2],
        [(Accept, "$boundary 4 4 91"); 2],
        // Equal operands occupy independent addresses. The last
        // spelling-only change follows a changed sum and square.
        [(Fail, "$values 9 5 82 81 04 091"); 2],
        [(Accept, "$values 9 5 82 81 04 091"); 2],
        [(Accept, "$values 9 5 82 81 04 091"); 2],
        [(Accept, "$boundary 4 4 91"); 2],
        // Keep record framing separate from whitespace between fields.
        [(Accept, "  $values\t008 4 65 64 4 91\r\n"); 2],
        [(Accept, "$values\u{85}8\u{2003}4 65 64 4\u{3000}91"); 2],
        [(Reject, "$values 8 4 65\n64 4 91"); 2],
        [(Reject, "$values 8 4 65 64 4 91\n\n"); 2],
        [(Reject, "$values 8 4 65 64 4 9\u{200b}1"); 2],
        [(Accept, "$boundary 4 4 91\n"); 2],
        [(Reject, "$boundary 4 4 91\r\n"); 2],
        [(Reject, "$boundary 4  4 91"); 2],
        [(Reject, "$boundary 4\t4 91"); 2],
        [(Reject, " $boundary 4 4 91"); 2],
    ];
    let mut input = [const { String::new() }; 5];
    let mut expected = [const { String::new() }; 5];
    let mut probe = |j: usize,
                     session: &mut RevisionProver<'_>,
                     i: usize,
                     action: Outcome,
                     text: &str|
     -> Result<bool, String> {
        let name = match action {
            Accept => "accept",
            Fail => "fail",
            Reject => "reject",
        };
        // Encode original bytes so LF, CR and non-ASCII separators
        // reach the independent reader unchanged.
        let layout = if i.is_multiple_of(2) {
            Layout::Expanded
        } else {
            Layout::Residual
        };
        write!(input[j], "{name} {layout:?}").unwrap();
        for byte in text.as_bytes() {
            write!(input[j], " {byte}").unwrap();
        }
        input[j].push('\n');
        let (line, crossed) = attempt(session, action, text, i, layout)?;
        writeln!(expected[j], "{line}").unwrap();
        Ok(crossed)
    };
    for (i, pair) in steps.into_iter().enumerate() {
        for (j, (action, text)) in pair.into_iter().enumerate() {
            probe(j, &mut sessions[j], i, action, text)?;
        }
    }
    // The only arithmetic row is omitted by the residual layout.
    // A read-only comparison may stop before that destination exists.
    let only = "NO-NAT-1 512\nv\nv\nv\nv\nv\nv\nv\nv\nle 0 1\nadd 0 1 2\n";
    let plan = Plan::parse(only)?;
    let mut affine = plan.prover()?;
    for (i, (action, text)) in [
        (Reject, "$boundary ?"),
        (Accept, "$boundary 2 5 1 1 1 1 1"),
        (Reject, "$boundary 6 3 2 2 2 2 ?"),
        (Reject, "$boundary 6 3 2 2 2 2 2"),
        (Accept, "$values 02 05 007 01 1 1 1 1"),
        (Accept, "$boundary 2 5 1 1 1 1 1"),
    ]
    .into_iter()
    .enumerate()
    {
        probe(2, &mut affine, i, action, text)?;
    }
    // A compact root can supply no words. Even then every generated
    // destination must fit, including one after a growth boundary.
    let generated = "NO-NAT-1 16\nk 0\nk 1\nv\nv\nv\nv\nv\nadd 0 1 2\nadd 2 1 3\nadd 3 1 4\nadd 4 1 5\nadd 5 1 6\n";
    let plan = Plan::parse(generated)?;
    let mut built = plan.prover()?;
    probe(3, &mut built, 0, Accept, "$boundary")?;
    probe(3, &mut built, 1, Accept, "$boundary")?;
    // A single changed input propagates through enough compact
    // equal-valued destinations to span both physical buffers.
    // Fail after the sweep, then check the predecessor and retry.
    let mut chain = String::from("NO-NAT-1 512\nv\nk 0\nv\nmul 0 0 2\n");
    for id in 3..=13 {
        writeln!(chain, "v\nadd {} 1 {id}", id - 1).unwrap();
    }
    let plan = Plan::parse(&chain)?;
    let mut cascaded = plan.prover()?;
    for (i, (action, text)) in [
        (Accept, "$boundary 2"),
        (Fail, "$boundary 3"),
        (Accept, "$boundary 2"),
        (Accept, "$boundary 3"),
    ]
    .into_iter()
    .enumerate()
    {
        let crossed = probe(4, &mut cascaded, i, action, text)?;
        if action == Fail {
            assert!(crossed);
        }
    }
    for (buffer, source) in input.iter_mut().zip([
        sources[0].as_str(),
        sources[1].as_str(),
        only,
        generated,
        &chain,
    ]) {
        buffer.insert_str(0, &format!("{}\n", buffer.lines().count()));
        buffer.push_str(source);
    }
    Ok((input.join("\n"), expected.concat()))
}

#[test]
fn alternating_revisions() -> Result<(), String> {
    histories()?;
    Ok(())
}

// With ten private slots the second request on the later side
// needs only one additional entry. Exercise both orders, including
// a rejected prefix, failure before publication and a successful retry.
#[test]
fn disjoint_edits_on_retry() -> Result<(), String> {
    let plan = Plan::parse(&format!("NO-NAT-1 16\n{}eq 0 0\n", "v\n".repeat(10)))?;
    let old = "$values 1 1 1 1 1 1 1 1 1 1";
    for changed in [
        "$values 01 01 01 01 01 2 2 2 2 2",
        "$values 2 2 2 2 2 01 01 01 01 01",
    ] {
        let mut session = plan.prover()?;
        for (i, (action, text)) in [
            (Accept, old),
            (Reject, changed.rsplit_once(' ').unwrap().0),
            (Fail, changed),
            (Accept, old),
            (Accept, changed),
            (Accept, changed),
        ]
        .into_iter()
        .enumerate()
        {
            attempt(&mut session, action, text, i, Layout::Residual)?;
            if i == 3 || i == 5 {
                // Retry the predecessor after both failures, then the
                // published candidate. Neither must stage another edit.
                assert_eq!(session.parsed_words(), 0);
                assert_eq!(session.exact_reused(), 1);
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "compare staged words, retained slots and published spellings with Lean"]
fn compare_arenas() -> Result<(), String> {
    let (input, expected) = histories()?;
    let mut lean = Command::new("lake")
        .current_dir("../formal")
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "RevisionArenaCases.lean",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = lean.stdin.take().unwrap();
    // Compare every Unicode scalar in the classifier used by Rust's
    // split_whitespace, including separators absent from the examples.
    for c in (char::MIN..=char::MAX).filter(|c| c.is_whitespace()) {
        write!(stdin, "{} ", u32::from(c)).unwrap();
    }
    writeln!(stdin).unwrap();
    writeln!(
        stdin,
        "{} {} {} {}",
        size_of::<Box<[u8]>>(),
        size_of::<&str>(),
        size_of::<(usize, &str)>(),
        size_of::<Element>()
    )
    .unwrap();
    stdin.write_all(input.as_bytes()).unwrap();
    drop(stdin);
    let out = lean.wait_with_output().unwrap();
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
    Ok(())
}

#[test]
fn private_words_fit_the_declared_width() -> Result<(), String> {
    for bits in [16usize, 64, 512] {
        let near_max = |below: u32| {
            let mut limbs = vec![u32::MAX; bits.div_ceil(32)];
            *limbs.last_mut().unwrap() >>= (32 - bits % 32) % 32;
            limbs[0] -= below;
            no_numbers::decimal_limbs(limbs)
        };
        let (max, prev, first) = (near_max(0), near_max(1), near_max(2));
        let plan = Plan::parse(&format!(
            "NO-NAT-1 {bits}\nv\nk 1\nv\nv\nk {max}\nadd 0 1 2\nmul 1 2 3\nle 3 4\nlt 1 0\n"
        ))?;
        let nonce = [31; 32];
        let layout = Layout::Residual;
        let mut session = plan.prover()?;
        for (input, result) in [(&first, &prev), (&prev, &max)] {
            let compact = format!("$boundary {input}");
            let full = format!("$values {input} {result} {result}");
            let record = plan.record(&full)?;
            let pin = record.root(&nonce);
            let expected = record.prove_with_layout(pin, &nonce, layout, Producer::Horner)?;
            let (out, log) = pressure::measure(|| session.prove(pin, &nonce, layout, &compact));
            let actual = out?;
            assert_eq!(actual.statement, expected.statement);
            assert!(actual.proof == expected.proof);
            // Three private words and five declaration indices. Only
            // initialized payload is fixed across allocators.
            assert_eq!(
                size_of_val(session.previous.digits.as_slice()),
                3 * (bits / 8)
            );
            assert_eq!(
                log.proposal.used,
                5 * size_of::<u16>() + 3 * (size_of::<&str>() + bits / 8)
            );
            let overflow = format!("$boundary {max}");
            assert_eq!(
                session
                    .prove(pin, &nonce, layout, &overflow)
                    .err()
                    .as_deref(),
                Some("overflow reconstructing wire")
            );
            let retry = session.prove(pin, &nonce, layout, &compact)?;
            assert!(retry.proof == actual.proof);
            assert_eq!((session.parsed_words(), session.exact_reused()), (0, 4));
        }
    }
    Ok(())
}

// The last declaration feeds the first. At six bytes per word the
// first batch has two spare bytes and the tail contains one whole
// word. Also exercise a completely full batch with no tail.
#[test]
fn declaration_batches_across_publication() -> Result<(), String> {
    for (bits, count) in [(48, 1366), (512, 128)] {
        let last = count - 1;
        let plan = Plan::parse(&format!(
            "NO-NAT-1 {bits}\nv\nk 1\n{}add 2 1 {last}\nmul {last} 1 0\n",
            "v\n".repeat(count - 2)
        ))?;
        let mut session = plan.prover()?;
        let input = |x| {
            let mut text = format!("$boundary {x}");
            for id in 3..last {
                write!(text, " {id}").unwrap();
            }
            text
        };
        let (old, new) = (input(2), input(3));
        for (i, (outcome, text)) in [
            (Accept, &old),
            (Fail, &new),
            (Accept, &old),
            (Accept, &new),
            (Accept, &new),
        ]
        .into_iter()
        .enumerate()
        {
            attempt(&mut session, outcome, text, i, Layout::Residual)?;
            if i == 2 || i == 4 {
                assert_eq!((session.parsed_words(), session.exact_reused()), (0, 2));
            }
        }
    }
    Ok(())
}
