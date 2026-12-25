//! Only the compared columns are observed. A successful comparison
//! stops at its first strict coordinate, even for longer measures.
use super::{Id, Kernel, Order};
use std::cell::RefCell;
use std::fmt::Write as _;

#[derive(Default)]
pub(crate) struct Premise {
    rule: String,
    caller: Id,
    callee: Id,
    ordinal: usize,
    position: usize,
    depth: usize,
    columns: Vec<(usize, usize)>,
    level: Option<usize>,
    reverse: String,
}

thread_local! {
    static TRACE: RefCell<Option<Vec<Premise>>> = const { RefCell::new(None) };
}

pub(crate) fn capture<T>(f: impl FnOnce() -> T) -> (T, Vec<Premise>) {
    TRACE.with(|active| assert!(active.replace(Some(Vec::new())).is_none()));
    let out = f();
    let calls = TRACE.with(|active| active.take().unwrap());
    (out, calls)
}

impl Premise {
    pub(crate) fn write(self, k: &Kernel, group: &Order, out: &mut String) {
        if !group.contains_key(&self.caller) {
            return;
        }
        let from = k.spelling(self.caller).unwrap();
        let to = k.spelling(self.callee).unwrap();
        let level = self.level.expect("checked call has no strict coordinate");
        let path: String = self.reverse.chars().rev().collect();
        write!(
            out,
            "\nedge {} {from} {to} {} {} {} {level} {path}",
            self.rule, self.ordinal, self.position, self.depth
        )
        .unwrap();
        for (i, j) in self.columns {
            write!(out, " {i} {j}").unwrap();
        }
    }
}

pub(super) fn start(
    name: &str,
    caller: Id,
    callee: Id,
    ordinal: usize,
    position: usize,
    depth: usize,
) {
    TRACE.with(|active| {
        if let Some(calls) = active.borrow_mut().as_mut() {
            calls.push(Premise {
                rule: name.to_owned(),
                caller,
                callee,
                ordinal,
                position,
                depth,
                ..Premise::default()
            });
        }
    });
}

fn record(f: impl FnOnce(&mut Premise)) {
    TRACE.with(|active| {
        if let Some(calls) = active.borrow_mut().as_mut() {
            f(calls.last_mut().unwrap());
        }
    });
}

pub(super) fn column(x: usize, y: usize) {
    record(|call| call.columns.push((x, y)));
}

pub(super) fn target(level: usize) {
    record(|call| call.level = Some(level));
}

// The kernel walks arguments in order. At the chosen one, the
// left-associated binary application skips each later argument
// on the left, then turns right. Record from the leaf outwards.
pub(super) fn edge(later: usize) {
    record(|call| {
        call.reverse.push('1');
        for _ in 0..later {
            call.reverse.push('0');
        }
    });
}
