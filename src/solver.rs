#[path = "affine.rs"]
mod affine;
#[cfg(test)]
#[path = "solver/ambient.rs"]
mod ambient;
#[cfg(all(test, feature = "bench"))]
pub(crate) use ambient::validation;
mod callbacks;
mod capacity;
use callbacks::Callbacks;
mod census;
mod checked;
#[path = "checkpoint.rs"]
mod checkpoint;
mod completion;
mod coordinates;
mod cover;
#[path = "db.rs"]
mod db;
mod fair;
#[path = "integer_domain.rs"]
mod integer_domain;
mod matching;
mod natural;
mod offer;
pub(crate) use offer::{OfferRun, Offers};
mod occurrence;
mod operands;
mod progression;
mod subjects;
mod trail;
mod wake;
use trail::{Branch, History};
#[path = "residues.rs"]
mod residues;
use crate::anf::arithmetic;
use crate::decoder::Decoder;
use crate::frontend::{
    builtin, Aggregate, Argument, Clause, Dictionary, Element, FieldConstraint, HeadIndex, Id,
    ListIndex, Program, Query, Term,
};
use crate::lf::{Decision, Kernel};
use crate::lf_parse::{Attempt, QueryCheck, QueryReadError};
use crate::number::{one, zero, Pool, Word};
use crate::scalar::{Equation, Op, RankedRuns, Sort};
pub(crate) use affine::View;
#[cfg(test)]
pub(crate) use census::bounded_census;
pub(crate) use census::{census_plan, Census};
pub use checkpoint::Cache;
use checkpoint::Choice;
pub(crate) use integer_domain::Domain;
use integer_domain::Window;
use std::cell::Cell;
use std::collections::{BTreeMap, HashSet};

#[cfg(all(test, feature = "bench"))]
pub(crate) mod snapshots {
    use std::cell::Cell;

    #[derive(Default, Clone, Copy)]
    pub struct Traffic {
        pub alignment_slots: usize,
        pub saved_goals: usize,
        pub edits: usize,
        pub peak_edits: usize,
        pub resumed: usize,
    }
    thread_local! { pub static TOTAL: Cell<Traffic> = Cell::default(); }
    pub(super) fn update(record: impl FnOnce(&mut Traffic)) {
        TOTAL.with(|cell| {
            let mut traffic = cell.get();
            record(&mut traffic);
            cell.set(traffic);
        });
    }
}

const READBACK_DEPTH: usize = 128;

#[derive(Clone, Copy)]
enum Goal {
    ProofValue(Id, usize, usize),
    ProofPremise(Id, usize),
    LeaveProof(usize),
    Unresolved,
    Conflict,
    Conclusion(Id, usize, usize),
    CompareConclusion([Id; 3]),
    Operand(Id),
    FieldValue(Id, Id),
    Number(Id, Id),
    Subject(Id, usize, bool),
    Run(Id),
    Prove(Id),
    Equal(Id, Id),
    Field(FieldConstraint),
}

fn pending_bytes(pending: &Option<std::sync::Arc<[usize]>>) -> usize {
    pending
        .as_ref()
        .map_or(0, |p| (2 + p.len()) * size_of::<usize>())
}

#[derive(Clone, Default)]
struct State {
    returned: crate::frontend::Returned,
    plans: Option<std::sync::Arc<crate::frontend::Plans>>,
    // Sorted rule indices shared only while building a private proof.
    pending_proofs: Option<std::sync::Arc<[usize]>>,
    heap: Vec<Term>,
    history: History,
    // Append-only, sorted by the absolute address in this branch.
    indices: Vec<(Id, HeadIndex)>,
    goals: Vec<Goal>,
    delayed: Vec<Goal>,
    changed: bool,
    calls: Vec<(usize, Id)>,
    proofs: Vec<Instance>,
    reconstruct: bool,
}

#[derive(Clone)]
struct Instance {
    goal: Id,
    name: String,
    args: Vec<Argument>,
}

enum ProofIndex<'a> {
    Single(Option<&'a Instance>),
    Many(std::collections::HashMap<Id, &'a Instance>),
}

impl<'a> ProofIndex<'a> {
    fn get(&self, goal: Id) -> Option<&'a Instance> {
        match self {
            Self::Single(instance) => instance.filter(|i| i.goal == goal),
            Self::Many(index) => index.get(&goal).copied(),
        }
    }
}

// Checked terms and suspended equations share the caller's budget.
type Conversion<'a> = Option<(&'a Program, &'a mut usize)>;

enum ComparisonError {
    Impossible,
    Exhausted,
}

impl From<()> for ComparisonError {
    fn from(_: ()) -> Self {
        Self::Impossible
    }
}

enum Step {
    Dictionaries(Dictionary, Dictionary),
    Reduce(Id, Id),
    Choose(Choice),
    Done,
    Wait,
    Exhausted,
    Fail,
    Unprojected(Id, String),
    UndefinedRoot(String),
    Cover(Vec<(Id, usize)>, bool),
    Complete(Word, Vec<Id>),
    Enumerate(Id, Candidates, Option<(Id, Vec<Id>)>),
    Error(String),
}
enum List {
    Ready(Vec<Id>),
    Open,
    Invalid,
}

// One layer of a solved value, common to groundness and display.
enum Value<'a> {
    Number(Word),
    List(Vec<Id>, Option<Id>),
    Call(&'a str, &'a [Id]),
}

// Siblings share a visit count, but each descends from its parent's
// level. Debit a failed traversal before giving another answer a turn.
#[derive(Clone, Copy)]
struct Level<'a> {
    depth: usize,
    visits: &'a Cell<usize>,
}

impl<'a> Level<'a> {
    fn root(visits: &'a Cell<usize>) -> Self {
        Self { depth: 0, visits }
    }

    fn visit(self) -> Result<Self, usize> {
        let count = self.visits.get().saturating_add(1);
        self.visits.set(count);
        if self.depth > READBACK_DEPTH {
            Err(count)
        } else {
            Ok(Self {
                depth: self.depth + 1,
                ..self
            })
        }
    }
}

// Only a hidden computation needs its full source pattern. A
// branch-specific alignment may already have changed other fields.
#[derive(Clone, Copy)]
enum ClaimFields<'a> {
    Pattern(&'a Query),
    Names(&'a Query),
}

// An unsupported source operation cannot expose a data witness.
// Only a speculative candidate may also decline a depth cutoff.
enum ReadbackError {
    Missing,
    TooDeep(&'static str, usize),
    Invalid(&'static str),
}

impl From<ReadbackError> for String {
    fn from(error: ReadbackError) -> Self {
        match error {
            ReadbackError::Missing => "missing LF operand evidence".into(),
            ReadbackError::TooDeep(msg, _) | ReadbackError::Invalid(msg) => msg.into(),
        }
    }
}

impl From<ReadbackError> for QueryReadError {
    fn from(error: ReadbackError) -> Self {
        match error {
            ReadbackError::TooDeep(reason, cost) => Self::Rejected {
                reason: reason.into(),
                cost,
            },
            other => Self::Fatal(other.into()),
        }
    }
}

enum DisplayError {
    Open,
    TooDeep(usize),
}

// On the ordinary path rendering already visits every argument. Only
// a cutoff needs a separate check for open arguments beyond that point.
fn displayed(
    result: Result<String, DisplayError>,
    ground: impl FnOnce() -> bool,
) -> Result<Option<String>, ReadbackError> {
    match result {
        Ok(text) => Ok(Some(text)),
        Err(DisplayError::TooDeep(cost)) if ground() => {
            Err(ReadbackError::TooDeep("answer too deep", cost))
        }
        Err(_) => Ok(None),
    }
}

// A component can discharge every child except a few tied witness
// blocks. Only those children need to be scheduled on the DFS stack.
struct Tied {
    value: Word,
    rows: std::ops::Range<usize>,
}

// Both the DFS stack and the decoder select by the same ordered index.
// Don't intern a large integer for every offset when only one is visited.
enum Candidates {
    Offsets(Word, Vec<usize>),
    Roots(Vec<Word>),
    Runs(RankedRuns),
    Tied(Vec<Tied>),
}
impl Candidates {
    fn len(&self) -> usize {
        match self {
            Self::Offsets(_, xs) => xs.len(),
            Self::Roots(xs) => xs.len(),
            Self::Runs(runs) => runs.len(),
            Self::Tied(groups) => groups.len(),
        }
    }
    fn value(&self, i: usize, p: &mut Pool) -> Word {
        match self {
            Self::Offsets(base, xs) => {
                let mut n = Word::small(xs[i]);
                p.add(&mut n, *base);
                n
            }
            Self::Roots(xs) => xs[i],
            Self::Runs(runs) => runs.select(p, i),
            Self::Tied(groups) => groups[i].value,
        }
    }
}

fn scalar_op(s: &str) -> &str {
    match s {
        "lt" | "int_lt" => "<",
        "ne" | "int_ne" | builtin::NEQ => "!=",
        _ => s,
    }
}

fn compare_numbers(p: &Pool, op: &str, x: Word, y: Word) -> bool {
    match op {
        "<" => p.less(x, y),
        ">" => p.less(y, x),
        "<=" => !p.less(y, x),
        ">=" => !p.less(x, y),
        "!=" => x != y,
        _ => unreachable!(),
    }
}

impl State {
    fn push(&mut self, t: Term) -> Id {
        let i = self.heap.len();
        self.heap.push(t);
        i
    }
    fn get(&self, mut i: Id) -> Id {
        while let Term::Link(j) = self.heap[i] {
            i = j;
        }
        i
    }
    fn free(&self, i: Id) -> bool {
        matches!(self.heap[self.get(i)], Term::Free)
    }
    fn children(&self, i: Id, mut visit: impl FnMut(Id)) {
        match &self.heap[i] {
            Term::Link(j) => visit(*j),
            Term::Dictionary(Dictionary::Deferred { carrier, .. }) => visit(*carrier),
            Term::Cons(index, h, t) => {
                if let Some(ty) = index.slot() {
                    visit(ty)
                }
                visit(*h);
                visit(*t);
            }
            Term::Nil(index) => {
                if let Some(ty) = index.slot() {
                    visit(ty)
                }
            }
            Term::Call(_, args) => args.iter().copied().for_each(visit),
            Term::Apply(f, args) => {
                visit(*f);
                args.iter().copied().for_each(visit)
            }
            _ => (),
        }
    }
    fn may_occur(&self, x: Id, i: Id, mut slots: usize) -> bool {
        let mut stack = vec![i];
        while let Some(k) = stack.pop() {
            if k == x || stack.len() >= slots {
                return true;
            }
            slots -= 1;
            self.children(k, |id| stack.push(id));
        }
        false
    }
    fn head_index(&self, id: Id) -> Option<HeadIndex> {
        self.indices
            .binary_search_by_key(&id, |&(i, _)| i)
            .ok()
            .map(|j| self.indices[j].1)
    }
    fn num(&self, i: Id, p: &mut Pool) -> Option<Word> {
        let id = self.get(i);
        match &self.heap[id] {
            Term::Num(n) => Some(*n),
            Term::Call(f, args) if arithmetic(f, args.len()).is_none() => match self.head_index(id)
            {
                Some(HeadIndex::Named(n) | HeadIndex::Applied(Some(n))) => Some(n),
                _ => None,
            },
            Term::Call(f, a) if f == builtin::REIFY && a.len() == 1 => self.num(a[0], p),
            Term::Call(f, a) if a.len() == 2 => {
                if matches!(self.head_index(id), Some(HeadIndex::Neutral)) {
                    return None;
                }
                let f = arithmetic(f, a.len())?;
                let x = self.num(a[0], p);
                let y = self.num(a[1], p);
                if f == "*"
                    && ((x == Some(zero()) && self.free(a[1]))
                        || (y == Some(zero()) && self.free(a[0])))
                {
                    return Some(zero());
                }
                crate::anf::eval(p, f, x?, y?)
            }
            _ => None,
        }
    }
    fn index(&self, i: Id, p: &mut Pool) -> Option<usize> {
        self.num(i, p)?.index_value()
    }
    fn list(&self, i: Id) -> List {
        let mut v = Vec::new();
        let mut j = i;
        loop {
            match self.heap[self.get(j)] {
                Term::Free => return List::Open,
                Term::Nil(_) => return List::Ready(v),
                Term::Cons(_, h, t) => {
                    v.push(h);
                    j = t;
                }
                _ => return List::Invalid,
            }
        }
    }
    fn cons(&mut self, mut v: Vec<Id>) -> Id {
        let mut t = self.push(Term::Nil(ListIndex::Inferred));
        while let Some(h) = v.pop() {
            t = self.push(Term::Cons(ListIndex::Inferred, h, t));
        }
        t
    }
    fn assign(&mut self, id: Id, w: Word) {
        let i = self.push(Term::Num(w));
        self.goals.push(Goal::Equal(id, i));
    }
    fn assign_choice(&mut self, id: Id, value: Word, lookup: Option<&(Id, Vec<Id>)>) {
        self.assign(id, value);
        if let Some((cell, xs)) = lookup {
            // Only nth generates a lookup, with indices in 1..=xs.len().
            let index = value.index_value().unwrap();
            self.goals.push(Goal::Equal(*cell, xs[index - 1]));
        }
    }
    fn bind(&mut self, x: Id, t: Id) -> Step {
        if self.may_occur(x, t, usize::MAX) {
            return Step::Fail;
        }
        self.link(x, t)
    }
    fn link(&mut self, x: Id, t: Id) -> Step {
        self.replace(x, Term::Link(t));
        self.changed = true;
        Step::Done
    }
    // A free output keeps the original application for display and replay.
    // Only decompose rigid spines. A transparent call can discard arguments
    // even when the call on the other side has the very same name.
    fn equal(&mut self, i: Id, j: Id, p: &mut Pool, conversion: Conversion<'_>) -> Step {
        use crate::frontend::View;
        if conversion.is_none() && self.indices.is_empty() {
            return self.structural_equal(i, j, p);
        }
        let (a, b) = (self.get(i), self.get(j));
        if matches!(self.heap[a], Term::Pending) || matches!(self.heap[b], Term::Pending) {
            return Step::Wait;
        }
        if a == b {
            return Step::Done;
        }
        let free = self.free(a) || self.free(b);
        // A checked neutral is already closed. A free slot can keep its
        // LF spine, and two supplied operands need conversion.
        for (id, other) in [(a, b), (b, a)] {
            if matches!(self.heap[id], Term::Call(..))
                && matches!(self.head_index(id), Some(HeadIndex::Neutral))
            {
                return if self.free(other) {
                    self.link(other, id)
                } else {
                    Step::Reduce(id, other)
                };
            }
        }
        let Some((prog, left)) = conversion else {
            return self.structural_equal(a, b, p);
        };
        if free {
            match self.binding(a, b, p, prog, left) {
                // An apparent cycle can disappear under reduction.
                Step::Fail => (),
                step => return step,
            }
        }
        let mut arithmetic = false;
        let mut expand = None;
        let mut pending = None;
        for (id, other) in [(a, b), (b, a)] {
            let Term::Call(name, args) = &self.heap[id] else {
                continue;
            };
            let Some(view) = prog.view(name, args.len()) else {
                continue;
            };
            if matches!(self.head_index(id), Some(HeadIndex::Applied(Some(_)))) {
                continue;
            }
            if self.heap[id] == self.heap[other] {
                return Step::Done;
            }
            match view {
                // Expose wires before constructing any other term, so the
                // newly determined variable can keep its source spelling.
                View::Argument(i) => {
                    self.goals.push(Goal::Equal(args[*i], other));
                    return Step::Done;
                }
                View::Arithmetic(_) => arithmetic = true,
                View::Structure(shape) => expand = Some((shape, id, other)),
                View::Pending | View::Subject { .. } => pending = Some((id, other)),
            }
        }
        if let Some((id, other)) = pending {
            return Step::Reduce(id, other);
        }
        if let Some((shape, id, other)) = expand {
            let Some(id) = shape.instantiate(id, &mut self.heap, &mut self.indices, left) else {
                *left = 0;
                return Step::Exhausted;
            };
            self.goals.push(Goal::Equal(id, other));
            Step::Done
        } else if arithmetic {
            self.numeric_equal(a, b, prog, left)
        } else if free {
            Step::Fail
        } else {
            self.structural_equal(a, b, p)
        }
    }
    // Replace just this comparison. Its ANF definitions wake on the same
    // wires, while the original applications remain in the proof spine.
    fn numeric_equal(&mut self, a: Id, b: Id, prog: &Program, left: &mut usize) -> Step {
        let mark = (self.heap.len(), self.goals.len());
        let Some([x, y]) = self.calculations([a, b], prog, left) else {
            *left = 0;
            self.heap.truncate(mark.0);
            self.goals.truncate(mark.1);
            return Step::Exhausted;
        };
        self.goals.push(Goal::Equal(x, y));
        Step::Done
    }

    // Traverse child calls before their users. Each input edge is in
    // the template cost. Pay separately for links introduced by search.
    fn calculations(
        &mut self,
        roots: [Id; 2],
        prog: &Program,
        left: &mut usize,
    ) -> Option<[Id; 2]> {
        use crate::frontend::View;
        let mut values = std::collections::HashMap::new();
        let mut todo = vec![(roots[0], false), (roots[1], false)];
        while let Some((id, visited)) = todo.pop() {
            if values.contains_key(&id) {
                continue;
            }
            if let Term::Link(next) = self.heap[id] {
                if visited {
                    values.insert(id, values.get(&next).copied().unwrap_or(next));
                } else {
                    *left = left.checked_sub(1)?;
                    todo.push((id, true));
                    todo.push((next, false));
                }
                continue;
            }
            let Term::Call(name, args) = &self.heap[id] else {
                continue;
            };
            let Some(View::Arithmetic(calc)) = prog.view(name, args.len()) else {
                continue;
            };
            if matches!(self.head_index(id), Some(HeadIndex::Applied(Some(_)))) {
                continue;
            }
            if !visited {
                *left = left.checked_sub(calc.cost)?;
                todo.push((id, true));
                todo.extend(args.iter().map(|&i| (i, false)));
            } else {
                let args: Vec<_> = args
                    .iter()
                    .map(|slot| values.get(slot).copied().unwrap_or(*slot))
                    .collect();
                let out =
                    calc.instantiate(&args, &mut self.heap, |g| self.goals.push(Goal::Run(g)));
                values.insert(id, out);
            }
        }
        Some(roots.map(|i| values.get(&i).copied().unwrap_or(i)))
    }
    fn selected(
        &self,
        d: Dictionary,
        prog: &Program,
        k: &mut Kernel,
        left: &mut usize,
    ) -> Result<Option<Id>, String> {
        match d {
            Dictionary::Selected(id) => Ok(Some(id)),
            Dictionary::Deferred { class, mut carrier } => {
                if !self.resolve_operands(std::slice::from_mut(&mut carrier), left) {
                    return Ok(None);
                }
                match &self.heap[carrier] {
                    Term::Call(name, args) if args.is_empty() => {
                        prog.resolve_dictionary(k, class, name, left)
                    }
                    _ => Ok(None),
                }
            }
        }
    }
    fn structural_equal(&mut self, i: Id, j: Id, p: &mut Pool) -> Step {
        let a = self.get(i);
        let b = self.get(j);
        if a == b {
            return Step::Done;
        }
        match (&self.heap[a], &self.heap[b]) {
            (
                Term::Dictionary(Dictionary::Selected(x)),
                Term::Dictionary(Dictionary::Selected(y)),
            ) => {
                return if x == y { Step::Done } else { Step::Fail };
            }
            (Term::Dictionary(x), Term::Dictionary(y)) => return Step::Dictionaries(*x, *y),
            // A forced type is never a candidate for a source variable.
            (Term::Forced(_), _) if self.reconstruct && !self.free(b) => return Step::Reduce(a, b),
            (_, Term::Forced(_)) if self.reconstruct && !self.free(a) => return Step::Reduce(b, a),
            (Term::Forced(_), _) | (_, Term::Forced(_)) => return Step::Wait,
            // A dictionary cannot be an ordinary search variable's value.
            (Term::Dictionary(_), _) | (_, Term::Dictionary(_)) => return Step::Fail,
            _ => (),
        }
        let left = self.num(a, p);
        let right = self.num(b, p);
        for (id, n) in [(a, left), (b, right)] {
            if n.is_none() {
                if let Term::Call(f, args) = &self.heap[id] {
                    if (f == "/" || f == "%")
                        && args.len() == 2
                        && self.num(args[1], p).map(|v| v.same(zero())) == Some(true)
                    {
                        return Step::Fail;
                    }
                }
            }
        }
        if let (Some(x), Some(y)) = (left, right) {
            return if x.same(y) { Step::Done } else { Step::Fail };
        }
        if self.free(a) || self.free(b) {
            let (v, t, w) = if self.free(a) {
                (a, b, right)
            } else {
                (b, a, left)
            };
            if let Some(n) = w {
                // Keep a name for ordinary display. Numeric reads and LF
                // certificate reconstruction still use its checked value.
                if matches!(&self.heap[t],Term::Call(f,xs) if arithmetic(f,xs.len()).is_none()) {
                    return self.bind(v, t);
                }
                self.replace(v, Term::Num(n));
                self.changed = true;
                return Step::Done;
            }
            if let Term::Call(f, args) = &self.heap[t] {
                if arithmetic(f, args.len()).is_some() {
                    return Step::Wait;
                }
            }
            return self.bind(v, t);
        }
        // A checked numeric index may still describe a structural pattern.
        if !matches!((&self.heap[a],&self.heap[b]),(Term::Call(f,xs),Term::Call(g,ys))
             if f==g && xs.len()==ys.len() && arithmetic(f,xs.len()).is_none())
        {
            if let Some(n) = left {
                return self.invert(b, n, p);
            }
            if let Some(n) = right {
                return self.invert(a, n, p);
            }
        }
        match (&self.heap[a], &self.heap[b]) {
            (Term::Nil(l), Term::Nil(r)) => self.match_elements(*l, *r),
            (Term::Cons(l, x, xs), Term::Cons(r, y, ys)) => {
                self.goals.push(Goal::Equal(*xs, *ys));
                self.goals.push(Goal::Equal(*x, *y));
                self.match_elements(*l, *r)
            }
            (Term::Call(f, xs), Term::Call(g, ys)) => {
                if arithmetic(f, xs.len()).is_some() || arithmetic(g, ys.len()).is_some() {
                    return Step::Wait;
                }
                if f != g || xs.len() != ys.len() {
                    return Step::Fail;
                }
                for k in 0..xs.len() {
                    self.goals.push(Goal::Equal(xs[k], ys[k]));
                }
                Step::Done
            }
            _ => Step::Fail,
        }
    }
    fn match_elements(&mut self, l: ListIndex, r: ListIndex) -> Step {
        if matches!(l, ListIndex::Written { .. }) || matches!(r, ListIndex::Written { .. }) {
            match (l.slot(), r.slot()) {
                (Some(x), Some(y)) => self.goals.push(Goal::Field(FieldConstraint::Element(x, y))),
                _ => return Step::Wait,
            }
        }
        Step::Done
    }
    // Only the inserted occurrence can change presentation. In particular,
    // never redirect a source variable, a clause slot or a written index.
    fn inferred_type<'a>(
        &'a self,
        query: &Query,
        slot: Id,
        field: Id,
    ) -> Option<(&'a str, &'a str)> {
        if !self.reconstruct
            || self.indices.is_empty()
            || !matches!(self.heap[slot], Term::Link(_))
            || !query.inserted_implicit(slot)
            || field < query.nodes.len()
        {
            return None;
        }
        let bound = self.get(slot);
        let (Term::Call(name, xs), Term::Call(hidden, ys)) = (&self.heap[field], &self.heap[bound])
        else {
            return None;
        };
        (xs.is_empty()
            && ys.is_empty()
            && matches!(self.head_index(bound), Some(HeadIndex::Private))
            && query.pattern().get(field) == Some(&self.heap[field]))
        .then_some((name, hidden))
    }

    // An erased index can be determined by the checked domain of an
    // argument even when its spelling was committed by the clause head.
    // Only common free constructors admit descent. Already chosen opaque
    // terms retain their syntax until LF conversion checks the answer.
    fn index_equation(
        &mut self,
        a: Id,
        b: Id,
        prog: &Program,
        p: &mut Pool,
        conversion: Conversion<'_>,
    ) -> Step {
        let (a, b) = (self.get(a), self.get(b));
        if a == b {
            return Step::Done;
        }
        if self.free(a) || self.free(b) {
            return self.equal(a, b, p, conversion);
        }
        if let (Term::Num(x), Term::Num(y)) = (&self.heap[a], &self.heap[b]) {
            return if x.same(*y) { Step::Done } else { Step::Fail };
        }
        if let (Term::Call(f, xs), Term::Call(g, ys)) = (&self.heap[a], &self.heap[b]) {
            if let (Some(x), Some(y)) = (prog.rigid_head(f), prog.rigid_head(g)) {
                if x != y || xs.len() != ys.len() {
                    return Step::Fail;
                }
                self.goals.extend(
                    xs.iter()
                        .zip(ys)
                        .map(|(&x, &y)| Goal::Field(FieldConstraint::Index(x, y))),
                );
            }
        }
        Step::Done
    }
    // Compare a closed type name or a unary list alias by its LF
    // declaration. Never discard caller arguments to decide equality.
    fn list_type(&self, mut id: Id, prog: &Program) -> Option<(usize, Id)> {
        let mut lists = 0;
        loop {
            let Term::Call(f, args) = &self.heap[self.get(id)] else {
                return None;
            };
            match (prog.element(f, args.len()), &args[..]) {
                (Element::Atom(n, leaf), []) => return Some((lists + n, leaf)),
                (Element::Parameter(n, 0), [arg]) => {
                    lists += n;
                    id = *arg;
                }
                _ => return None,
            }
        }
    }
    fn invert(&mut self, id: Id, target: Word, p: &mut Pool) -> Step {
        let Term::Call(f, a) = &self.heap[id] else {
            return Step::Fail;
        };
        let Some(f) = arithmetic(f, a.len()) else {
            return if matches!(self.head_index(id), Some(HeadIndex::Applied(None))) {
                Step::Wait
            } else {
                Step::Fail
            };
        };
        if a.len() != 2 {
            return Step::Wait;
        }
        if self.get(a[0]) == self.get(a[1]) && self.free(a[0]) {
            let x = a[0];
            if f == "+" {
                let (q, r) = p.divide(target, Word::small(2)).unwrap();
                if !r.same(zero()) {
                    return Step::Fail;
                }
                self.assign(x, q);
                return Step::Done;
            } else if f == "-" {
                return if target.same(zero()) {
                    Step::Done
                } else {
                    Step::Fail
                };
            }
        }
        let l = self.num(a[0], p);
        let r = self.num(a[1], p);
        let (unknown, known, first) = match (l, r) {
            (None, Some(n)) => (a[0], n, true),
            (Some(n), None) => (a[1], n, false),
            (Some(_), Some(_)) => return Step::Fail,
            _ => return Step::Wait,
        };
        let mut value = target;
        match f {
            "+" => p.sub(&mut value, known),
            "-" if first => p.add(&mut value, known),
            "-" => {
                value = known;
                p.sub(&mut value, target);
            }
            "*" if known.same(zero()) => {
                return if target.same(zero()) {
                    Step::Done
                } else {
                    Step::Fail
                }
            }
            "*" => {
                let (q, m) = p.divide(value, known).unwrap();
                if !m.same(zero()) {
                    return Step::Fail;
                }
                value = q;
            }
            _ => return Step::Wait,
        }
        self.assign(unknown, value);
        Step::Done
    }
    fn shape(&mut self, dims: &[usize]) -> Id {
        if dims.is_empty() {
            return self.push(Term::Free);
        }
        let mut v = Vec::new();
        for _ in 0..dims[0] {
            v.push(self.shape(&dims[1..]));
        }
        self.cons(v)
    }
    fn transpose(&mut self, a: &[Id], block: usize) -> Step {
        let mut rows = Vec::new();
        let mut n = 0;
        let List::Ready(xs) = self.list(a[0]) else {
            return Step::Wait;
        };
        for x in xs {
            let List::Ready(row) = self.list(x) else {
                return Step::Wait;
            };
            if !rows.is_empty() && row.len() != n {
                return Step::Fail;
            }
            n = row.len();
            rows.push(row);
        }
        let mut groups = Vec::new();
        if block == 0 {
            for col in 0..n {
                let mut v = Vec::new();
                for row in &rows {
                    v.push(row[col]);
                }
                groups.push(self.cons(v));
            }
        } else {
            if block.checked_mul(block) != Some(n) || n != rows.len() {
                return Step::Fail;
            }
            for g in 0..n {
                let mut v = Vec::new();
                for k in 0..n {
                    v.push(rows[g / block * block + k / block][g % block * block + k % block]);
                }
                groups.push(self.cons(v));
            }
        }
        let out = self.cons(groups);
        self.goals.push(Goal::Equal(a[1], out));
        Step::Done
    }
    // A checked aggregate is a propagator only. Leave open spines and
    // non-scalar arguments to ordinary clauses, which may generate them.
    // On success enter the same clauses with the original caller fields:
    // the inductive evidence is still required, even for a ground row.
    fn aggregate(&mut self, args: &[Id], checked: bool, p: &mut Pool) -> Option<Step> {
        let (&xs, size) = args.split_last()?;
        let cells = match self.list(xs) {
            List::Ready(xs) => xs,
            _ if checked => return None,
            List::Invalid => return Some(Step::Fail),
            List::Open => return Some(Step::Wait),
        };
        if checked
            && size
                .iter()
                .chain(&cells)
                .any(|&x| !self.free(x) && self.num(x, p).is_none())
        {
            return None;
        }
        if let &[id] = size {
            let n = Word::small(cells.len());
            if let Some(size) = self.num(id, p) {
                if !size.same(n) {
                    return Some(Step::Fail);
                }
            } else {
                self.assign(id, n);
                return Some(Step::Wait);
            }
        }
        match self.cells(&cells, !size.is_empty(), p) {
            Step::Done if checked => None,
            step => Some(step),
        }
    }
    fn cells(&self, cells: &[Id], permutation: bool, p: &mut Pool) -> Step {
        let mut seen = Vec::new();
        let mut vars = Vec::new();
        for &x in cells {
            let id = self.get(x);
            if let Some(n) = self.num(id, p) {
                if permutation
                    && (p.negative(n) || n.same(zero()) || p.less(Word::small(cells.len()), n))
                {
                    return Step::Fail;
                }
                for &v in &seen {
                    if n.same(v) {
                        return Step::Fail;
                    }
                }
                seen.push(n);
            } else if self.free(id) {
                if vars.contains(&id) {
                    return Step::Fail;
                }
                vars.push(id);
            } else {
                return Step::Wait;
            }
        }
        if vars.is_empty() {
            Step::Done
        } else {
            Step::Wait
        }
    }

    // Read-only scalar checks also serve fully assigned replay rows.
    // During ordinary search equality still uses general unification.
    fn scalar_test(&self, f: &str, a: &[Id], p: &mut Pool) -> Option<Step> {
        let f = scalar_op(f);
        let ok = |holds: bool| if holds { Step::Done } else { Step::Fail };
        match (f, a.len()) {
            ("=", 2) => Some(ok(self.num(a[0], p)?.same(self.num(a[1], p)?))),
            (builtin::NATURAL | "$integer", 1) => Some(match self.num(a[0], p) {
                Some(x) => ok(f == "$integer" || !p.negative(x)),
                None if matches!(self.heap[self.get(a[0])], Term::Nil(_) | Term::Cons(..)) => {
                    Step::Fail
                }
                None => Step::Wait,
            }),
            (builtin::LABEL, 1) => Some(if self.num(a[0], p).is_some() {
                Step::Done
            } else {
                Step::Wait
            }),
            ("<" | "<=" | ">" | ">=" | "!=", 2) => {
                if self.get(a[0]) == self.get(a[1]) {
                    return Some(ok(f == "<=" || f == ">="));
                }
                let (Some(x), Some(y)) = (self.num(a[0], p), self.num(a[1], p)) else {
                    return Some(Step::Wait);
                };
                Some(ok(compare_numbers(p, f, x, y)))
            }
            (builtin::BETWEEN, 3) => {
                let (Some(l), Some(h), Some(x)) =
                    (self.num(a[0], p), self.num(a[1], p), self.num(a[2], p))
                else {
                    return Some(Step::Wait);
                };
                Some(ok(!p.less(x, l) && !p.less(h, x)))
            }
            _ => None,
        }
    }
    fn primitive(
        &mut self,
        id: Id,
        f: &str,
        a: &[Id],
        p: &mut Pool,
        conversion: Conversion<'_>,
    ) -> Option<Step> {
        match (f, a.len()) {
            ("=", 2) => Some(self.equal(a[0], a[1], p, conversion)),
            (builtin::MOD, 3) => {
                let (Some(x), Some(m)) = (self.num(a[0], p), self.num(a[1], p)) else {
                    return Some(Step::Wait);
                };
                if p.negative(x) || p.negative(m) || m.same(zero()) {
                    return Some(Step::Fail);
                }
                let (_, r) = p.divide(x, m).unwrap();
                self.assign(a[2], r);
                Some(Step::Done)
            }
            (builtin::ALL_DISTINCT, 1) | (builtin::PERMUTATION, 2) => self.aggregate(a, false, p),
            (builtin::COLUMN, 2) => Some(self.transpose(a, 0)),
            (builtin::BOXES, 3) => {
                let Some(b) = self.index(a[0], p) else {
                    return Some(Step::Wait);
                };
                if b == 0 {
                    return Some(Step::Fail);
                }
                Some(self.transpose(&a[1..], b))
            }
            (builtin::LENGTH, 2) => match self.list(a[0]) {
                List::Ready(xs) => {
                    self.assign(a[1], Word::small(xs.len()));
                    Some(Step::Done)
                }
                List::Invalid => Some(Step::Fail),
                List::Open => {
                    let Some(n) = self.index(a[1], p) else {
                        return Some(Step::Wait);
                    };
                    if n > 100_000 {
                        return Some(Step::Error("length limit".to_string()));
                    }
                    let xs = self.shape(&[n]);
                    Some(self.equal(a[0], xs, p, conversion))
                }
            },
            (builtin::ARRAY, 2) => {
                let List::Ready(xs) = self.list(a[0]) else {
                    return Some(Step::Wait);
                };
                let mut dims = Vec::new();
                let mut total = 1usize;
                let mut power = 1usize;
                // A declared shape can be inferred from a supplied rectangular
                // value. The generated skeleton still checks every row.
                let mut sample = Some(a[1]);
                for x in xs {
                    let mut width = None;
                    if let Some(parent) = sample {
                        match self.list(parent) {
                            List::Ready(row) => {
                                width = Some(row.len());
                                sample = row.first().copied();
                            }
                            List::Invalid => return Some(Step::Fail),
                            List::Open => sample = None,
                        }
                    }
                    let n = if let Some(word) = self.num(x, p) {
                        let Some(k) = word.index_value() else {
                            return Some(Step::Fail);
                        };
                        k
                    } else if let Some(k) = width {
                        self.assign(x, Word::small(k));
                        k
                    } else {
                        return Some(Step::Wait);
                    };
                    if dims.len() >= 64 || n > 100_000 || n > 0 && power > 100_000 / n {
                        return Some(Step::Error("array size limit".to_string()));
                    }
                    power *= n;
                    total += power;
                    if total > 100_001 {
                        return Some(Step::Error("array size limit".to_string()));
                    }
                    dims.push(n);
                }
                let start = self.heap.len();
                let value = self.shape(&dims);
                let end = self.heap.len();
                for i in start..end {
                    if self.free(i) {
                        let test = self.push(Term::Call(builtin::NATURAL.to_string(), vec![i]));
                        self.goals.push(Goal::Run(test));
                    }
                }
                self.goals.push(Goal::Equal(value, a[1]));
                Some(Step::Done)
            }
            (builtin::NTH, 3) => {
                let xs = match self.list(a[1]) {
                    List::Ready(v) => v,
                    List::Open => return Some(Step::Wait),
                    List::Invalid => return Some(Step::Fail),
                };
                if let Some(i) = self.num(a[0], p) {
                    let Some(n) = i.index_value() else {
                        return Some(Step::Fail);
                    };
                    if n == 0 || n > xs.len() {
                        return Some(Step::Fail);
                    }
                    return Some(self.equal(a[2], xs[n - 1], p, conversion));
                }
                let indices = Candidates::Offsets(zero(), (1..=xs.len()).collect());
                Some(Step::Enumerate(a[0], indices, Some((a[2], xs))))
            }
            _ => Some(self.guard_step(self.scalar_test(f, a, p)?, id, conversion)),
        }
    }
    // Re-read each arithmetic operand under the current substitution.
    // A failed numeric read suspends the whole decision, even under not.
    fn decision(&self, id: Id, p: &mut Pool) -> Step {
        let result = Decision::evaluate(id, &mut |i| {
            let Term::Call(name, args) = &self.heap[i] else {
                return Err(());
            };
            match (name.as_str(), args.as_slice()) {
                (builtin::NEGATE, [x]) => Ok(Decision::Not(*x)),
                (builtin::BOTH, [x, y]) => Ok(Decision::Both(*x, *y)),
                ("lt" | "ne" | "int_lt" | "int_ne", [x, y]) => {
                    let a = self.num(*x, p).ok_or(())?;
                    let b = self.num(*y, p).ok_or(())?;
                    Ok(Decision::compare(scalar_op(name) == "<", p, a, b))
                }
                _ => Err(()),
            }
        });
        match result {
            Ok(true) => Step::Done,
            Ok(false) => Step::Fail,
            Err(()) => Step::Wait,
        }
    }
    // A declared alias may erase an argument entirely. The reduced tuple
    // then says nothing about that input. Follow the actual heap links,
    // including fields of constructors, after each intervening binding.
    fn supplied(
        &self,
        mut work: Vec<Id>,
        forwarded: impl Iterator<Item = Id>,
        left: &mut usize,
    ) -> bool {
        let mut seen = HashSet::new();
        for mut i in forwarded {
            while seen.insert(i) {
                let Some(rest) = left.checked_sub(1) else {
                    return false;
                };
                *left = rest;
                let Term::Link(next) = self.heap[i] else {
                    break;
                };
                i = next;
            }
        }
        while let Some(i) = work.pop() {
            let Some(rest) = left.checked_sub(1) else {
                return false;
            };
            *left = rest;
            if !seen.insert(i) {
                continue;
            }
            if matches!(self.heap[i], Term::Free | Term::Pending) {
                return false;
            }
            self.children(i, |child| work.push(child));
        }
        true
    }

    // The generated root observes a completed row. It remains an
    // executable goal, including all its natural-number checks.
    fn report_root(&self, query: &Query) -> Option<Id> {
        match self.heap.get(query.root) {
            Some(Term::Call(name, _)) if name == crate::scalar::VALUES => Some(query.root),
            _ => None,
        }
    }

    fn call(
        &mut self,
        goal: Goal,
        program: &Program,
        p: &mut Pool,
        decoded: bool,
        mut payment: Option<(&mut usize, &Query)>,
    ) -> Step {
        let (Goal::Run(id) | Goal::Prove(id) | Goal::Operand(id)) = goal else {
            unreachable!()
        };
        let request = payment.as_ref().map(|(_, q)| *q);
        let conversion = payment
            .as_mut()
            .filter(|(_, query)| program.has_views(query))
            .map(|(left, _)| (program, &mut **left));
        let (name, args) = match self.heap[self.get(id)].clone() {
            Term::Pending => return Step::Wait,
            Term::Define(v, expr) => {
                let step = self.equal(v, expr, p, conversion);
                return self.guard_step(
                    step,
                    id,
                    payment.and_then(|(left, query)| {
                        program.has_views(query).then_some((program, left))
                    }),
                );
            }
            Term::Calculate(out, call) => {
                return match conversion {
                    Some((prog, left)) => {
                        self.calculate(out, call, prog, left, matches!(goal, Goal::Operand(_)))
                    }
                    None => Step::Wait,
                }
            }
            Term::Call(f, a) => (f, a),
            Term::Apply(var, suffix) => match self.heap[self.get(var)].clone() {
                Term::Call(f, mut prefix) => {
                    prefix.extend(suffix);
                    // Suspended callback constraints must be visible to propagation.
                    self.replace(id, Term::Call(f.clone(), prefix.clone()));
                    (f, prefix)
                }
                Term::Free => return Step::Wait,
                _ => return Step::Fail,
            },
            _ => return Step::Error("expected a relation or an equation".to_string()),
        };
        if let Some(view) = program.predicate(&name, args.len()) {
            let Some((left, query)) = payment else {
                return Step::Wait;
            };
            let Some(rest) = left.checked_sub(view.cost) else {
                *left = 0;
                return Step::Exhausted;
            };
            *left = rest;
            if !view.can_forward(query, |erased| {
                self.supplied(
                    erased.iter().map(|i| args[*i]).collect(),
                    view.forwarded(&args),
                    left,
                )
            }) {
                return if *left == 0 {
                    Step::Exhausted
                } else {
                    Step::Wait
                };
            }
            // Share the source wires and keep the original call for evidence.
            let args = view.apply(&args, &mut self.heap);
            // A transient tuple cannot suspend. Keep the sealed constraint's
            // failures, and enter the clauses for all remaining evidence.
            let op = program.aggregate(&view.family, args.len());
            if self.plans.is_none()
                && !(op == Some(Aggregate::Permutation) && self.free(args[0]))
                && matches!(self.global(op, &args, p, decoded), Some(Step::Fail))
            {
                return Step::Fail;
            }
            return self.clauses(id, program, view.family.clone(), args, decoded, request);
        }
        if name == builtin::NEGATE {
            return self.guard_step(self.decision(id, p), id, conversion);
        }
        if name == builtin::INPUT_DOMAIN {
            // A constructor fixes the sort of this computed argument.
            // Turn the resulting guard into an ordinary natural bound,
            // so it participates in propagation as well as checking.
            let domain = self.head_index(self.get(args[0])).or_else(|| {
                // An inferred type may include several list layers.
                match self.list_type(args[0], program)? {
                    (_, crate::lf::INT) => Some(HeadIndex::IntType),
                    (_, crate::lf::NAT) => Some(HeadIndex::NatType),
                    _ => None,
                }
            });
            match domain {
                Some(HeadIndex::IntType) => return Step::Done,
                Some(HeadIndex::NatType) if args.len() == 1 => return Step::Fail,
                Some(HeadIndex::NatType) => {
                    self.replace(id, Term::Call(builtin::NATURAL.into(), vec![args[1]]));
                    return self
                        .primitive(id, builtin::NATURAL, &args[1..], p, conversion)
                        .unwrap();
                }
                // A signed expression fixes an omitted operand's scalar
                // leaf to int, even under lists. Keep the hole for LF
                // replay, which checks the entire application. Never
                // override a selected type or infer a sort from zero.
                None if matches!(self.heap[args[0]], Term::Free)
                    && payment.is_some_and(|(_, q)| {
                        q.hidden_parameter(args[0]) && (args.len() == 1
                            || q.integer_field(args[1])
                            || matches!(self.heap[self.get(args[1])], Term::Num(n) if p.negative(n)))
                    }) => return Step::Done,
                _ => return Step::Wait,
            }
        }
        if name == crate::scalar::VALUES {
            for &v in &args {
                if let Some(n) = self.num(v, p) {
                    if p.negative(n) {
                        return Step::Fail;
                    }
                } else {
                    return Step::Wait;
                }
            }
            return Step::Done;
        }
        if program.fused(&name, args.len()) {
            return self.guard_step(self.cells(&args, true, p), id, conversion);
        }
        if self.plans.is_none() {
            if let Some(step) = self.global(program.aggregate(&name, args.len()), &args, p, decoded)
            {
                return step;
            }
        }
        if !matches!(goal, Goal::Prove(_)) || !program.shared_decision(&name) {
            if let Some(out) = self.primitive(id, &name, &args, p, conversion) {
                return out;
            }
        }
        if args.len() == 2 {
            if let Some(index) = self.index(args[0], p) {
                if let Some((v, line)) = crate::recurrence::accelerated(program, &name, index, p) {
                    self.calls.push((line, id));
                    self.assign(args[1], v);
                    return Step::Done;
                }
            }
        }
        if let Some((cost, rules)) = program.decision_rules(&name, args.len()) {
            // Literal clashes are safe before allocating any frames.
            // Resolve the caller links once, even for repeated operands.
            let Some((left, _)) = payment else {
                return Step::Wait;
            };
            let Some(rest) = left.checked_sub(cost) else {
                *left = 0;
                return Step::Exhausted;
            };
            *left = rest;
            let mut inputs = args.clone();
            if !self.resolve_operands(&mut inputs, left) {
                return Step::Exhausted;
            }
            let mut alternatives = Vec::new();
            for rule in rules {
                let clause = &program.clauses[rule];
                if let Some((a, b)) = program.operands(&name, args.len(), clause) {
                    let fits = a.fields.iter().zip(&b.fields).all(|(&x, &y)| {
                        let given = a.literal(x, |j| match self.heap[inputs[j]] {
                            Term::Num(n) => Some(n),
                            _ => None,
                        });
                        let expected = b.literal(y, |j| match clause.nodes[clause.head[j]] {
                            Term::Num(n) | Term::Integer(n) => Some(n),
                            _ => None,
                        });
                        !matches!((given,expected),(Some(g),Some(e)) if !g.same(e))
                    });
                    if !fits {
                        continue;
                    }
                }
                alternatives.push(rule);
            }
            return self.branch(program, id, args, alternatives);
        }
        self.clauses(id, program, name, args, decoded, request)
    }

    fn resolve_operands(&self, slots: &mut [Id], left: &mut usize) -> bool {
        for id in slots {
            while let Term::Link(next) = self.heap[*id] {
                if *left == 0 {
                    return false;
                }
                *left -= 1;
                *id = next;
            }
        }
        true
    }

    // Only the selected named alternative installs equations. Keep
    // every original wire available to the caller and proof spine.
    fn conclusion(
        &mut self,
        id: Id,
        rule: usize,
        off: usize,
        program: &Program,
        left: &mut usize,
    ) -> Step {
        let c = &program.clauses[rule];
        let Term::Call(name, args) = &self.heap[self.get(id)] else {
            return Step::Wait;
        };
        let Some((a, b)) = program.operands(name, args.len(), c) else {
            return Step::Wait;
        };
        let Some(rest) = left.checked_sub(a.cost + b.cost) else {
            *left = 0;
            return Step::Exhausted;
        };
        *left = rest;
        if a.fields.len() != b.fields.len() {
            return Step::Wait;
        }
        let mut range = 0..a.fields.len();
        if let Some((_, _, fields)) = c.injection() {
            let Some(&start) = fields.first() else {
                return Step::Wait;
            };
            let Some(end) = start
                .checked_add(fields.len())
                .filter(|&end| end <= range.end)
            else {
                return Step::Wait;
            };
            range = start..end;
        }
        let mut input = args.clone();
        let mut head: Vec<_> = c.head.iter().map(|i| off + i).collect();
        if !self.resolve_operands(&mut input, left) || !self.resolve_operands(&mut head, left) {
            return Step::Exhausted;
        }
        let l = a.instantiate(&input, &mut self.heap, |i| {
            self.goals.push(Goal::Operand(i))
        });
        let r = b.instantiate(&head, &mut self.heap, |i| self.goals.push(Goal::Operand(i)));
        let mut pending = false;
        for j in range.rev() {
            let (x, y) = (l + a.fields[j], r + b.fields[j]);
            if matches!(self.heap[self.get(x)], Term::Pending)
                || matches!(self.heap[self.get(y)], Term::Pending)
            {
                pending = true;
            } else {
                self.goals.push(Goal::Equal(x, y));
            }
        }
        if pending {
            self.goals.push(Goal::CompareConclusion([id, rule, off]));
        }
        Step::Done
    }
    fn global(
        &mut self,
        op: Option<Aggregate>,
        args: &[Id],
        p: &mut Pool,
        decoded: bool,
    ) -> Option<Step> {
        match op? {
            Aggregate::AtMost if !decoded => capacity::suspend(self, args, p),
            Aggregate::Permutation | Aggregate::AllDifferent => self.aggregate(args, true, p),
            _ => None,
        }
    }
    fn checked_premise(&self, id: Id, budget: &mut usize) -> bool {
        for instance in self.proofs.iter().rev() {
            *budget = budget.saturating_sub(1 + instance.args.len());
            if *budget == 0 {
                return false;
            }
            if instance
                .args
                .iter()
                .any(|a| matches!(a, Argument::Premise(i) if *i == id))
            {
                return true;
            }
        }
        false
    }

    fn clauses(
        &mut self,
        id: Id,
        program: &Program,
        name: String,
        args: Vec<Id>,
        decoded: bool,
        query: Option<&Query>,
    ) -> Step {
        let mut found = false;
        let mut alternatives = Vec::new();
        for (rule, clause) in program.clauses.iter().enumerate() {
            if args.len() != clause.head.len() || clause.name != name {
                continue;
            }
            found = true;
            // Index closed head arguments before allocating the local frame.
            let mut fits = true;
            for (j, &h) in clause.head.iter().enumerate() {
                let v = self.get(args[j]);
                match (&clause.nodes[h], &self.heap[v]) {
                    // Unequal rigid constructors cannot unify. Keep the original
                    // address space in decoder mode and wait for any per-clause
                    // realignment before inspecting the caller's constructors.
                    (Term::Call(f, _), Term::Call(g, _))
                        if !decoded
                            && self.plans.is_none()
                            && f != g
                            && matches!(
                                (program.rigid_head(f), program.rigid_head(g)),
                                (Some(x), Some(y)) if x != y
                            ) =>
                    {
                        fits = false
                    }
                    (Term::Num(x) | Term::Integer(x), Term::Num(y)) if !x.same(*y) => fits = false,
                    (Term::Cons(..), Term::Nil(_))
                    | (Term::Nil(_), Term::Cons(..))
                    | (Term::Num(_) | Term::Integer(_), Term::Nil(_) | Term::Cons(..))
                    | (Term::Nil(_) | Term::Cons(..), Term::Num(_)) => fits = false,
                    _ => (),
                }
            }
            if fits {
                alternatives.push(rule);
            }
        }
        if !found {
            // A typed LF premise can have owners but no executable
            // first-order clause. Its projection remains inconclusive.
            if program.blocked(&name) {
                return Step::Wait;
            }
            let reason = format!(
                "undefined relation {}/{}",
                builtin::spelling(&name),
                args.len()
            );
            // Dispatch has already tried primitives, aliases and
            // projected owners in the completed program. Only an
            // unchanged source head can be missing independently
            // of this path's scalar values.
            if decoded
                && crate::lf_parse::ident(&name)
                && !program.has_lf_owner(&name, args.len())
                && query.is_some_and(|q| {
                    id == q.root
                        && q.setup.is_empty()
                        && q.plans().is_none()
                        && q.family_route.is_none()
                        && matches!(&q.nodes[q.root], Term::Call(original, fields)
                            if original == &name && fields.len() == args.len())
                })
            {
                return Step::UndefinedRoot(reason);
            }
            return if decoded
                && query.is_some_and(|q| id != q.root)
                && program.has_lf_owner(&name, args.len())
            {
                Step::Unprojected(id, reason)
            } else {
                Step::Error(reason)
            };
        }
        self.branch(program, id, args, alternatives)
    }
    fn branch(
        &mut self,
        program: &Program,
        id: Id,
        args: Vec<Id>,
        alternatives: Vec<usize>,
    ) -> Step {
        if alternatives.is_empty() {
            return Step::Fail;
        }
        if alternatives.len() == 1 {
            self.enter_rule(program, alternatives[0], &args, id);
            return Step::Done;
        }
        Step::Choose(Choice::Clause {
            goal: id,
            args,
            rules: alternatives,
        })
    }
    fn enter_rule(&mut self, program: &Program, rule: usize, args: &[Id], id: Id) {
        if self
            .pending_proofs
            .as_ref()
            .is_some_and(|pending| pending.binary_search(&rule).is_ok())
        {
            self.goals.push(Goal::Unresolved);
            return;
        }
        self.enter_frame(&program.clauses[rule], args, id, Some((program, rule)));
    }
    fn enter(&mut self, c: &Clause, args: &[Id], id: Id) {
        self.enter_frame(c, args, id, None);
    }
    fn enter_frame(&mut self, c: &Clause, args: &[Id], id: Id, rule: Option<(&Program, usize)>) {
        if let Some(plans) = self.plans.take() {
            let Some(plan) = plans.select(c.identity()) else {
                self.goals.push(Goal::Conflict);
                return;
            };
            plan.apply(&mut self.heap);
            self.returned.clone_from(&plan.returned);
            self.goals
                .extend(plan.fields.iter().rev().copied().map(Goal::Field));
            // Applying a plan replaces the heap. Project the realigned
            // source slots for this arm, never reuse pre-plan offsets.
            let Term::Call(name, args) = &self.heap[id] else {
                unreachable!()
            };
            let view = rule.and_then(|(p, _)| p.predicate(name, args.len()));
            let mut args = args.clone();
            if let Some(view) = view.filter(|_| c.name != *name) {
                args = view.apply(&args, &mut self.heap);
            }
            self.enter_frame(c, &args, id, rule);
            self.goals
                .extend(plan.setup.iter().copied().rev().map(Goal::Run));
            return;
        }
        let off = self.heap.len();
        self.calls.push((c.line, id));
        if self.reconstruct {
            if let Some(name) = &c.constructor {
                self.proofs.push(Instance {
                    goal: id,
                    name: name.clone(),
                    args: c.spine.iter().map(|arg| arg.map(|x| x + off)).collect(),
                });
            }
        }
        for t in &c.nodes {
            if let (History::Templates(templates), Some((_, rule))) = (&mut self.history, rule) {
                checkpoint::Template::record(templates, t, self.heap.len(), off, rule);
            }
            self.heap.push(t.shift(off));
        }
        self.returned
            .extend(c.returned.iter().map(|&(slot, i)| (off + slot, i)));
        self.indices
            .extend(c.indices.iter().map(|&(i, n)| (off + i, n)));
        // The continuation below a private premise owns its depth.
        // Returning from it restores the parent's context for siblings.
        let parent = match self.goals.last() {
            Some(Goal::ProofValue(_, _, depth)) => Some(*depth),
            Some(Goal::LeaveProof(depth)) => Some(*depth),
            _ => None,
        };
        for &g in c.body.iter().rev() {
            if let Some(parent) = parent {
                self.goals.push(Goal::ProofPremise(g + off, parent + 1));
                continue;
            }
            self.goals
                .push(if rule.is_some_and(|(p, r)| p.positive_premise(r, g)) {
                    Goal::Prove(g + off)
                } else if rule.is_some_and(|(p, r)| p.head_equation(r, g)) {
                    Goal::Operand(g + off)
                } else {
                    Goal::Run(g + off)
                });
        }
        if let Some((prog, rule)) = rule {
            if let Term::Call(name, actual) = &self.heap[self.get(id)] {
                if prog.operands(name, actual.len(), c).is_some() {
                    self.goals.push(Goal::Conclusion(id, rule, off));
                    return;
                }
            }
        }
        for j in (0..args.len()).rev() {
            let head = c.head[j] + off;
            self.goals
                .push(if matches!(self.heap[head], Term::Pending) {
                    Goal::Run(head)
                } else {
                    Goal::Equal(head, args[j])
                });
        }
    }

    // Follow the type argument selected at this occurrence, including
    // when it is itself a list type. Numeric heap slots can be shared
    // by a natural list and an integer list in the very same judgment.
    fn integer_list(
        &self,
        prog: &Program,
        name: &str,
        i: usize,
        id: Id,
        argument: impl FnOnce(usize) -> Option<Id>,
    ) -> bool {
        if !self.reconstruct || !matches!(self.heap[self.get(id)], Term::Cons(..)) {
            return false;
        }
        let mut next = match prog.domain(name, i) {
            Element::Other => return false,
            Element::Atom(_, a) => return a == crate::lf::INT,
            Element::Parameter(_, j) => argument(j),
        };
        while let Some(id) = next {
            let Term::Call(name, args) = &self.heap[self.get(id)] else {
                return false;
            };
            next = match prog.element(name, args.len()) {
                Element::Other => return false,
                Element::Atom(_, a) => return a == crate::lf::INT,
                Element::Parameter(_, j) => args.get(j).copied(),
            };
        }
        false
    }

    fn implicit(&self, id: Id, head: &str, i: usize, prog: &Program) -> bool {
        self.reconstruct
            && (prog.implicit(head, i) || self.returned.binary_search(&(id, i)).is_ok())
    }

    // Evidence never consumes a brace. An omitted private type still
    // requires inference of the rest of that implicit run.
    fn hidden_argument(&self, arg: Id, implicit: bool, gap: &mut bool) -> bool {
        let term = &self.heap[self.get(arg)];
        if matches!(term, Term::Dictionary(_)) {
            return true;
        }
        *gap = implicit && (*gap || matches!(term, Term::Forced(_)));
        *gap
    }

    fn presentation(&self, id: Id) -> Id {
        let id = self.get(id);
        match self.heap[id] {
            Term::Cons(ListIndex::Written { call, .. }, ..)
            | Term::Nil(ListIndex::Written { call, .. }) => call,
            _ => id,
        }
    }
    // Flatten only the bracket prefix. An explicit tail has a caller
    // type argument which ordinary bracket inference could change.
    fn brackets(&self, mut id: Id) -> Option<(Vec<Id>, Option<Id>)> {
        let mut items = Vec::new();
        loop {
            let cell = self.get(id);
            if self.presentation(cell) != cell {
                return Some((items, Some(cell)));
            }
            match self.heap[cell] {
                Term::Nil(_) => return Some((items, None)),
                Term::Cons(_, h, t) => {
                    items.push(h);
                    id = t;
                }
                _ => return None,
            }
        }
    }
    fn numeral(p: &Pool, n: Word, integer: bool) -> String {
        let text = p.show(n);
        if integer && !p.negative(n) {
            format!("(of_nat {text})")
        } else {
            text
        }
    }

    // Only identifier-headed applications and numeric literals cross
    // this boundary. A solution can never supply an LF declaration.
    fn lf_term(
        &self,
        id: Id,
        p: &mut Pool,
        depth: Level<'_>,
        prog: &Program,
    ) -> Result<String, ReadbackError> {
        self.lf_value(id, p, depth, prog, false, None)
    }

    fn lf_value(
        &self,
        id: Id,
        p: &mut Pool,
        depth: Level<'_>,
        prog: &Program,
        integer: bool,
        fields: Option<ClaimFields<'_>>,
    ) -> Result<String, ReadbackError> {
        // Read only original application slots from the source. Once a
        // variable is reached its value belongs to this search branch.
        let source = match fields {
            Some(ClaimFields::Pattern(q)) => Some(q),
            _ => None,
        };
        let expressed = source.and_then(|q| q.exhibited_operand(id));
        if matches!(expressed,Some(Term::Call(f,_)) if !matches!(f.as_str(), "+" | "*" | "int_add" | "int_mul" | "sub"))
        {
            return Err(ReadbackError::Missing);
        }
        let slot = id;
        let original = expressed.or_else(|| match fields? {
            ClaimFields::Pattern(q) => q.pattern().get(slot),
            ClaimFields::Names(q) => q.folded_operand(slot),
        });
        let fields = fields.filter(|f| {
            let term = match f {
                ClaimFields::Pattern(_) => original,
                ClaimFields::Names(q) => q.pattern().get(slot),
            };
            !matches!(term, Some(Term::Free))
        });
        let source = source.filter(|_| fields.is_some());
        let id = self.presentation(id);
        let child = depth
            .visit()
            .map_err(|cost| ReadbackError::TooDeep("certificate too deep", cost))?;
        // A closed application's numeric index is for comparison. Keep
        // its LF spine and charge every level of certificate readback.
        let shown = match original {
            Some(Term::Call(f, xs)) => Some((f, xs)),
            _ => None,
        };
        if shown.is_none()
            && !matches!(&self.heap[id], Term::Call(f, xs) if !xs.is_empty() && arithmetic(f, xs.len()).is_none())
        {
            if let Some(n) = self.num(id, p) {
                return Ok(Self::numeral(p, n, integer));
            }
        }
        if self.reconstruct && matches!(self.heap[self.get(id)], Term::Nil(_) | Term::Cons(..)) {
            let Some((items, tail)) = self.brackets(id) else {
                return Err(ReadbackError::Invalid("certificate expects a closed list"));
            };
            let mut parts = Vec::new();
            for item in items {
                parts.push(self.lf_value(item, p, child, prog, integer, fields)?);
            }
            let mut text = parts.join(", ");
            if let Some(t) = tail {
                text.push_str(" | ");
                text.push_str(&self.lf_value(t, p, child, prog, false, fields)?);
            }
            return Ok(format!("[{text}]"));
        }
        let (f, args) = match (shown, &self.heap[id]) {
            (Some((f, args)), _) | (None, Term::Call(f, args)) => (f.as_str(), args),
            _ => {
                return Err(ReadbackError::Invalid(
                    "certificate expects a ground LF application",
                ))
            }
        };
        if matches!(self.head_index(self.get(id)), Some(HeadIndex::Private)) {
            return Err(ReadbackError::Invalid(
                "opaque index outside the source scope",
            ));
        }
        if prog.projection(f).is_some() {
            return Self::named_evidence(prog, f, args.len(), |i, s| {
                let term = self.lf_term(args[i], p, child, prog)?;
                if prog.implicit(f, i) {
                    s.push('{');
                    s.push_str(&term);
                    s.push('}');
                } else {
                    s.push_str(&term);
                }
                Ok(())
            });
        }
        if integer && prog.returns_nat(f, args.len()) {
            let item = self.lf_value(slot, p, child, prog, false, fields)?;
            return Ok(format!("(of_nat {item})"));
        }
        let name = match f {
            "+" if shown.is_some() => "add",
            "*" if shown.is_some() => "mul",
            _ => builtin::spelling(f),
        };
        if !name.split("::").all(|x| {
            !x.is_empty()
                && x.bytes()
                    .all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == 39)
        }) {
            return Err(ReadbackError::Invalid("invalid LF constructor"));
        }
        if args.is_empty() {
            return Ok(name.to_owned());
        }
        if f == builtin::OFFER && args.len() == 2 {
            let left = self.lf_value(args[0], p, child, prog, false, fields)?;
            let right = self.lf_value(args[1], p, child, prog, false, fields)?;
            return Ok(format!("<{}, {}>", left, right));
        }
        let mut out = format!("({}", name);
        let mut omitted = false;
        let mut gap = false;
        for (i, &arg) in args.iter().enumerate() {
            let implicit = self.implicit(if shown.is_some() { slot } else { id }, f, i, prog);
            if self.hidden_argument(arg, implicit, &mut gap) {
                continue;
            }
            // Preserve any actual assignment. Leave an inserted open
            // parameter to the same LF inference as the source.
            if implicit && source.is_some_and(|q| q.inserted_implicit(arg)) && self.free(arg) {
                omitted = true;
                continue;
            }
            if implicit && omitted {
                // Braces select the next implicit parameter. A later
                // assignment cannot move across the omitted one.
                return Err(ReadbackError::Missing);
            }
            omitted = false;
            out.push(' ');
            let signed = self.integer_list(prog, f, i, arg, |j| args.get(j).copied())
                || expressed.is_some() && source.is_some_and(|q| q.integer_field(arg));
            let term = self.lf_value(arg, p, child, prog, signed, fields)?;
            if implicit {
                out.push('{');
                out.push_str(&term);
                out.push('}');
            } else {
                out.push_str(&term);
            }
        }
        out.push(')');
        Ok(out)
    }

    // A private pair can contain a later injection. Only a selected
    // introduction may release its unused fields. An unselected child
    // or a named proof keeps the entire corresponding judgment.
    fn skipped_fields(&self, root: Id, width: usize, left: &mut usize) -> Option<Vec<bool>> {
        // Indexing visits each proof once and stores at most one
        // reference per proof. Released field ranges are disjoint.
        *left = left.checked_sub(width.checked_add(self.proofs.len())?)?;
        let index = self.proof_index();
        let mut skipped = vec![false; width];
        let mut todo = vec![(root, 0, width)];
        while let Some((id, start, end)) = todo.pop() {
            *left = left.checked_sub(1)?;
            let Some(instance) = index.get(id) else {
                continue;
            };
            let [Argument::Premise(first), ..] = instance.args[..] else {
                continue;
            };
            let Some(Term::Call(_, fields)) = self.heap.get(first) else {
                continue;
            };
            // A genuine child is a strict, nonempty subrange. Thus
            // both start + len and end - len are within start..end.
            // Any unrecognized frame keeps all its obligations.
            if fields.is_empty() || fields.len() >= end - start {
                continue;
            }
            match (instance.name.as_str(), instance.args.as_slice()) {
                ("$pair", [_, Argument::Premise(second)]) => {
                    let mid = start + fields.len();
                    if matches!(self.heap.get(*second), Some(Term::Call(_, rest)) if rest.len()==end-mid)
                    {
                        todo.extend([(first, start, mid), (*second, mid, end)]);
                    }
                }
                ("$inl", [_]) => {
                    let mid = start + fields.len();
                    skipped[mid..end].fill(true);
                    todo.push((first, start, mid));
                }
                ("$inr", [_]) => {
                    let mid = end - fields.len();
                    skipped[start..mid].fill(true);
                    todo.push((first, mid, end));
                }
                _ => (),
            }
        }
        Some(skipped)
    }

    // Delayed goals can run in a different order from their proof
    // positions. Preserve the first recorded constructor for each goal,
    // just as a forward scan does.
    fn proof_index(&self) -> ProofIndex<'_> {
        if self.proofs.len() <= 1 {
            return ProofIndex::Single(self.proofs.first());
        }
        let mut index = std::collections::HashMap::with_capacity(self.proofs.len());
        for instance in &self.proofs {
            index.entry(instance.goal).or_insert(instance);
        }
        ProofIndex::Many(index)
    }

    // Fused predicates and primitive comparisons with no named
    // alternatives can succeed without entering a proof frame.
    fn implicit_decision(&self, id: Id, prog: &Program) -> bool {
        matches!(&self.heap[id], Term::Call(name,args) if prog.fused(name,args.len())
            || matches!(name.as_str(),"lt"|"ne"|"int_lt"|"int_ne"))
    }

    fn evidence(
        &self,
        index: &ProofIndex<'_>,
        id: Id,
        p: &mut Pool,
        depth: Level<'_>,
        prog: &Program,
        callbacks: Option<&Callbacks>,
    ) -> Result<String, ReadbackError> {
        let child = depth
            .visit()
            .map_err(|cost| ReadbackError::TooDeep("derivation too deep", cost))?;
        let Some(instance) = index.get(id) else {
            return self
                .implicit_decision(id, prog)
                .then(|| "decide".to_owned())
                .ok_or(ReadbackError::Invalid(
                    "proof requires a typed LF constructor for every premise",
                ));
        };
        if matches!(instance.name.as_str(), "$inl" | "$inr") {
            let [Argument::Premise(premise)] = instance.args[..] else {
                return Err(ReadbackError::Invalid("incomplete injection proof"));
            };
            let term = self.evidence(index, premise, p, child, prog, callbacks)?;
            return Ok(format!("({} {term})", &instance.name[1..]));
        }
        if instance.name == "$pair" {
            let [Argument::Premise(l), Argument::Premise(r)] = instance.args[..] else {
                return Err(ReadbackError::Invalid("incomplete pair proof"));
            };
            let l = self.evidence(index, l, p, child, prog, callbacks)?;
            let r = self.evidence(index, r, p, child, prog, callbacks)?;
            return Ok(format!("<{l}, {r}>"));
        }
        Self::named_evidence(prog, &instance.name, instance.args.len(), |i, s| {
            let arg = instance.args[i];
            match arg {
                Argument::Explicit(x) | Argument::Implicit(x) => {
                    let term = match callbacks.and_then(|fields| fields.get(&x)) {
                        Some(text) => text.clone(),
                        None => self.proof_field(instance, i, x, p, child, prog)?,
                    };
                    if matches!(arg, Argument::Implicit(_)) {
                        s.push('{');
                        s.push_str(&term);
                        s.push('}');
                    } else {
                        s.push_str(&term);
                    }
                }
                Argument::Premise(x) => {
                    if let Some(text) = callbacks.and_then(|fields| fields.get(&x)) {
                        s.push_str(text)
                    } else {
                        s.push_str(&self.evidence(index, x, p, child, prog, callbacks)?)
                    }
                }
                Argument::Decide => s.push_str("decide"),
            }
            Ok(())
        })
    }
    fn proof_field(
        &self,
        instance: &Instance,
        i: usize,
        x: Id,
        p: &mut Pool,
        child: Level<'_>,
        prog: &Program,
    ) -> Result<String, ReadbackError> {
        let signed = self.integer_list(prog, &instance.name, i, x, |j| {
            match instance.args.get(j)? {
                Argument::Explicit(y) | Argument::Implicit(y) => Some(*y),
                _ => None,
            }
        });
        self.lf_value(x, p, child, prog, signed, None)
    }
    // A projection can appear directly in the proof or as the value
    // of an erased argument. In both cases selectors interleave with
    // applications at the positions declared by the source.
    fn named_evidence(
        prog: &Program,
        name: &str,
        arity: usize,
        mut field: impl FnMut(usize, &mut String) -> Result<(), ReadbackError>,
    ) -> Result<String, ReadbackError> {
        let projection = prog.projection(name);
        let mut s = projection.map_or(name, |p| p.source.as_str()).to_owned();
        let mut steps = projection.into_iter().flat_map(|p| &p.steps).peekable();
        let mut applied = false;
        for i in 0..=arity {
            while let Some(&(_, first)) = steps.next_if(|(at, _)| *at == i) {
                if applied {
                    s = format!("({s})");
                }
                applied = false;
                let select = if first { "fst" } else { "snd" };
                s = format!("({select} {s})");
            }
            if i == arity {
                break;
            }
            if prog.dictionary(name, i) {
                continue;
            }
            s.push(' ');
            field(i, &mut s)?;
            applied = true;
        }
        if applied {
            s = format!("({s})");
        }
        Ok(s)
    }
    // Both ranked and searched witnesses must spell every original
    // input in source order, even when several share a representative.
    fn claim(
        &self,
        index: &ProofIndex<'_>,
        query: &Query,
        p: &mut Pool,
        prog: &Program,
        speculative: bool,
    ) -> Result<Option<String>, ReadbackError> {
        self.claim_with(index, query, p, prog, speculative, None)
    }
    fn claim_with(
        &self,
        index: &ProofIndex<'_>,
        query: &Query,
        p: &mut Pool,
        prog: &Program,
        speculative: bool,
        callbacks: Option<&Callbacks>,
    ) -> Result<Option<String>, ReadbackError> {
        let visits = Cell::new(0);
        let root = Level::root(&visits);
        let mut render = || -> Result<String, ReadbackError> {
            let proof = self.evidence(index, query.root, p, root, prog, callbacks)?;
            let fields = if self.hidden_values(query).next().is_some() {
                ClaimFields::Pattern(query)
            } else {
                ClaimFields::Names(query)
            };
            let goal = self.lf_value(query.root, p, root, prog, false, Some(fields))?;
            Ok(format!("%check {proof} : {goal}\n"))
        };
        let mut cert = match render() {
            Err(ReadbackError::Missing) => return Ok(None),
            Err(ReadbackError::TooDeep(..)) if speculative => return Ok(None),
            result => result?,
        };
        if !query.inputs().is_empty() {
            cert.push_str("%inputs");
            for &id in query.inputs() {
                let Some(value) = self.num(id, p) else {
                    return Ok(None);
                };
                cert.push(' ');
                cert.push_str(&p.show(value));
            }
            cert.push('\n');
        }
        Ok(Some(cert))
    }

    fn certificate(
        &self,
        root: Id,
        p: &mut Pool,
        prog: &Program,
        check: &mut Option<&mut Certifier<'_>>,
    ) -> Result<String, QueryReadError> {
        let Term::Call(_, args) = &self.heap[self.get(root)] else {
            return Err(QueryReadError::Fatal(
                "certificate requires a query call".to_string(),
            ));
        };
        let [.., goal, proof] = args.as_slice() else {
            return Err(QueryReadError::Fatal(
                "expected final goal and evidence arguments".to_string(),
            ));
        };
        // The query fixes the slots. Only the selected branch determines
        // whether their contents can be printed and independently checked.
        let visits = Cell::new(0);
        let root = Level::root(&visits);
        let mut render = || -> Result<String, ReadbackError> {
            let goal = self.lf_term(*goal, p, root, prog)?;
            let proof = self.lf_term(*proof, p, root, prog)?;
            Ok(format!("%check {proof} : {goal}\n"))
        };
        let rejected = |reason| QueryReadError::Rejected {
            reason,
            cost: visits.get(),
        };
        let text = render().map_err(|error| rejected(error.into()))?;
        // The enclosing decoder checks the entire sequence together.
        let Some(accept) = check else { return Ok(text) };
        match accept(text).map_err(QueryReadError::Fatal)? {
            Attempt::Accepted(checked) => Ok(checked),
            Attempt::Rejected(reason) => Err(rejected(reason)),
            Attempt::Malformed(reason) => Err(QueryReadError::Fatal(reason)),
        }
    }
    fn value(&self, id: Id, p: &mut Pool) -> Option<Value<'_>> {
        let id = self.presentation(id);
        match &self.heap[id] {
            Term::Nil(_) | Term::Cons(..) => {
                let (xs, t) = self.brackets(id)?;
                Some(Value::List(xs, t))
            }
            Term::Call(f, args)
                if arithmetic(f, args.len()).is_none()
                    || matches!(self.head_index(id), Some(HeadIndex::Neutral)) =>
            {
                if matches!(self.head_index(self.get(id)), Some(HeadIndex::Private)) {
                    None
                } else {
                    Some(Value::Call(f, args))
                }
            }
            _ => self.num(id, p).map(Value::Number),
        }
    }

    // A still-open inserted type parameter can be inferred when the
    // claim is checked. Keep every actual assignment, explicit source
    // slot and data family that can still require a paid choice.
    fn hidden_values<'a>(&'a self, q: &'a Query) -> impl Iterator<Item = Id> + 'a {
        q.hidden_operands().filter_map(|(slot, family)| {
            (family.is_some() || !q.inserted_implicit(slot) || !self.free(slot)).then_some(slot)
        })
    }

    // Check the whole answer, including arguments outside an LF claim.
    // Sharing and display depth have no bearing on whether a value is closed.
    fn ground(&self, query: &Query, p: &mut Pool) -> bool {
        self.answer_ground(query, p, &mut Vec::new())
    }
    fn answer_ground(&self, query: &Query, p: &mut Pool, deferred: &mut Vec<Dictionary>) -> bool {
        self.ready(query, p, deferred, None)
    }
    fn ready(
        &self,
        query: &Query,
        p: &mut Pool,
        deferred: &mut Vec<Dictionary>,
        callbacks: Option<&Callbacks>,
    ) -> bool {
        let Term::Call(op, args) = &self.heap[self.get(query.root)] else {
            return false;
        };
        let mut work = args.clone();
        if op == "=" && args.len() == 2 {
            work.extend(query.bindings.iter().map(|&(_, i)| i));
        }
        work.extend(self.hidden_values(query));
        // A ground public tuple can still depend on an open parameter
        // of a constructor. Every argument needed by evidence must close.
        for instance in &self.proofs {
            for arg in &instance.args {
                let x = match *arg {
                    Argument::Explicit(x) | Argument::Implicit(x) => x,
                    Argument::Premise(x) if matches!(self.heap[x], Term::Pending) => x,
                    _ => continue,
                };
                if !callbacks.is_some_and(|fields| fields.contains_key(&x)) {
                    work.push(x);
                }
            }
        }
        self.ground_terms(work, p, deferred)
    }
    fn ground_terms(
        &self,
        mut work: Vec<Id>,
        p: &mut Pool,
        deferred: &mut Vec<Dictionary>,
    ) -> bool {
        let mut seen = HashSet::new();
        while let Some(i) = work.pop() {
            let id = self.get(i);
            if matches!(self.heap[id], Term::Num(_) | Term::Forced(_)) || !seen.insert(id) {
                continue;
            }
            if let Term::Dictionary(dict) = self.heap[id] {
                if let Dictionary::Deferred { carrier, .. } = dict {
                    work.push(carrier);
                    deferred.push(dict);
                }
                continue;
            }
            match self.value(id, p) {
                Some(Value::Number(_)) => (),
                Some(Value::Call(_, args)) => work.extend(args),
                Some(Value::List(xs, t)) => {
                    work.extend(xs);
                    work.extend(t);
                }
                None => return false,
            }
        }
        true
    }

    // Keep the answer and every requested witness line local until the
    // entire candidate fits. An open witness field can still be omitted.
    fn report(
        &self,
        query: &Query,
        p: &mut Pool,
        prog: &Program,
        witness: bool,
    ) -> Result<Option<String>, QueryReadError> {
        let visits = Cell::new(0);
        let root = Level::root(&visits);
        let Some(mut answer) =
            displayed(self.answer(query, p, prog, root), || self.ground(query, p))?
        else {
            return Ok(None);
        };
        answer.push('\n');
        if witness {
            for &(line, id) in &self.calls {
                if line == 0 {
                    continue;
                }
                if let Some(fact) = displayed(self.render(id, p, root, prog), || {
                    self.ground_terms(vec![id], p, &mut Vec::new())
                })? {
                    answer.push_str(&format!("  line {}  {}\n", line, fact));
                }
            }
        }
        Ok(Some(answer))
    }

    fn answer(
        &self,
        query: &Query,
        p: &mut Pool,
        prog: &Program,
        root: Level<'_>,
    ) -> Result<String, DisplayError> {
        // Nested equality reifies to the squared difference. At the
        // query root it is a constraint, so report the solution.
        if let Term::Call(op, args) = &query.nodes[query.root] {
            if op == "=" && args.len() == 2 {
                let left = self.render(args[0], p, root, prog)?;
                let right = self.render(args[1], p, root, prog)?;
                if query.bindings.is_empty() {
                    return Ok(format!("{} = {}", left, right));
                }
                let mut parts = Vec::new();
                for (name, id) in &query.bindings {
                    parts.push(format!("{} = {}", name, self.render(*id, p, root, prog)?));
                }
                return Ok(parts.join(", "));
            }
        }
        self.render(query.root, p, root, prog)
    }
    fn render(
        &self,
        id: Id,
        p: &mut Pool,
        depth: Level<'_>,
        prog: &Program,
    ) -> Result<String, DisplayError> {
        self.render_value(id, p, depth, prog, false)
    }
    fn render_value(
        &self,
        id: Id,
        p: &mut Pool,
        depth: Level<'_>,
        prog: &Program,
        integer: bool,
    ) -> Result<String, DisplayError> {
        let child = depth.visit().map_err(DisplayError::TooDeep)?;
        match self.value(id, p).ok_or(DisplayError::Open)? {
            Value::Number(w) => Ok(Self::numeral(p, w, integer)),
            Value::List(xs, tail) => {
                let mut out = String::from("[");
                for (i, v) in xs.into_iter().enumerate() {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&self.render_value(v, p, child, prog, integer)?);
                }
                if let Some(t) = tail {
                    out.push_str(" | ");
                    out.push_str(&self.render(t, p, child, prog)?);
                }
                out.push(']');
                Ok(out)
            }
            Value::Call(f, args) => {
                if prog.projection(f).is_some() {
                    return self.lf_term(id, p, depth, prog).map_err(|e| match e {
                        ReadbackError::TooDeep(_, cost) => DisplayError::TooDeep(cost),
                        _ => DisplayError::Open,
                    });
                }
                if integer && prog.returns_nat(f, args.len()) {
                    let item = self.render(id, p, child, prog)?;
                    return Ok(if args.is_empty() {
                        format!("(of_nat {item})")
                    } else {
                        format!("(of_nat ({item}))")
                    });
                }
                let slot = self.presentation(id);
                let mut s = builtin::spelling(f).to_owned();
                let mut gap = false;
                for (i, &j) in args.iter().enumerate() {
                    let implicit = self.implicit(slot, f, i, prog);
                    if self.hidden_argument(j, implicit, &mut gap) {
                        continue;
                    }
                    let signed = self.integer_list(prog, f, i, j, |k| args.get(k).copied());
                    let a = self.render_value(j, p, child, prog, signed)?;
                    s.push(' ');
                    if implicit {
                        s.push('{');
                        s.push_str(&a);
                        s.push('}');
                    } else if matches!(&self.heap[self.presentation(j)],Term::Call(name,xs) if !xs.is_empty() && prog.projection(name).is_none())
                        || a.starts_with('-')
                    {
                        s.push('(');
                        s.push_str(&a);
                        s.push(')');
                    } else {
                        s.push_str(&a);
                    }
                }
                Ok(s)
            }
        }
    }
}

// Collect all information for a choice at one fixed point. Domains are
// sparse but visited in heap order, preserving the tie break for decoding.
type Domains = BTreeMap<Id, Domain>;

enum Collection {
    Dfs,
    Direct,
    Cached,
}

struct Exclusions {
    free: Vec<Id>,
    used: Vec<Word>,
}

impl Exclusions {
    // The same occupied list excludes values on every free wire. Copy
    // it intact for any wire without explicit bounds inside 1..=64.
    // Then filter once for all remaining wires, before expanding it.
    fn apply(mut self, bounds: &mut Domains) {
        self.free.retain(|id| {
            let d = bounds.get_mut(id).unwrap();
            if let Some((lo, hi)) = d.endpoints() {
                if lo.index_value().is_some_and(|x| x >= 1)
                    && hi.index_value().is_some_and(|x| x <= 64)
                {
                    return true;
                }
            }
            d.exclude(&self.used);
            false
        });
        if !self.free.is_empty() {
            self.used
                .retain(|v| v.index_value().is_some_and(|x| (1..=64).contains(&x)));
            for id in self.free {
                bounds.get_mut(&id).unwrap().exclude(&self.used);
            }
        }
    }
}

enum Cells<'a> {
    Permutation(Id),
    Distinct,
    NaturalDistinct,
    Deferred(&'a mut Vec<Exclusions>),
}

struct Permutation {
    goal: Id,
    free: Vec<Id>,
    used: Vec<usize>,
    size: usize,
}

// Preserve original equation ports even when several readers listen
// on the same affine root.
struct Incidence<'a, E> {
    rules: &'a [E],
    todo: Vec<usize>,
    pending: Vec<bool>,
    readers: std::collections::HashMap<Id, Vec<usize>>,
}

impl<'a, E> Incidence<'a, E> {
    fn new<I: IntoIterator<Item = Id>>(
        rules: &'a [E],
        ports: impl Fn(&'a E) -> I,
        slot: impl FnMut(Id) -> Id,
    ) -> Self {
        Self {
            rules,
            readers: Self::index(rules, ports, slot),
            todo: (0..rules.len()).collect(),
            pending: vec![true; rules.len()],
        }
    }

    fn index<I: IntoIterator<Item = Id>>(
        rules: &'a [E],
        ports: impl Fn(&'a E) -> I,
        mut slot: impl FnMut(Id) -> Id,
    ) -> std::collections::HashMap<Id, Vec<usize>> {
        let mut readers = std::collections::HashMap::<Id, Vec<usize>>::new();
        for (i, e) in rules.iter().enumerate() {
            for id in ports(e) {
                let ids = readers.entry(slot(id)).or_default();
                if ids.last() != Some(&i) {
                    ids.push(i);
                }
            }
        }
        readers
    }

    fn pop(&mut self) -> Option<&'a E> {
        let i = self.todo.pop()?;
        self.pending[i] = false;
        Some(&self.rules[i])
    }

    fn shared(&self, id: Id) -> bool {
        self.readers[&id].len() > 1
    }

    // Several ports can tighten together. Keep a single pending visit
    // per rule, always reading its latest domains when popped.
    fn wake(&mut self, id: Id) {
        // A terminal producer or an independently bound public
        // coordinate may have no readers in this queue.
        let Some(readers) = self.readers.get(&id) else {
            return;
        };
        for &i in readers {
            if !self.pending[i] {
                self.todo.push(i);
                self.pending[i] = true;
            }
        }
    }
}

#[derive(Default)]
struct Constraints {
    bounds: Domains,
    groups: Vec<Permutation>,
    natural_guards: usize,
    injections: Vec<Vec<Id>>,
    capacities: Vec<capacity::Group>,
    // Canonical operand and value, plus the original ANF expression site.
    square: Option<(Id, Word, Id)>,
    equations: Vec<Equation>,
    // A repeated writer or a fixed output may join two producers.
    may_join: bool,
    products: Option<residues::Shape>,
    // Suffix containing the free/free tests. Resolved wires remain
    // local to this collection and never enter a suspended state.
    first_comparison: Option<usize>,
    // Only used at this fixed point. A decoder must refuse an open
    // preimage, but only after all other goals have had a chance to bind.
    erased: Option<(usize, Id)>,
}

impl Constraints {
    fn definition(&mut self, s: &State, p: &mut Pool, output: Id, rhs: Id) {
        let Term::Call(f, args) = &s.heap[rhs] else {
            return;
        };
        let output = s.get(output);
        if s.free(output) {
            let entry = self.bounds.entry(output);
            // An earlier guard can also occupy this entry. This is
            // only a scheduling hint, never evidence for rejection.
            self.may_join |= matches!(entry, std::collections::btree_map::Entry::Occupied(_));
            entry.or_default().computed();
        } else {
            self.may_join = true;
        }
        let [x, y] = args[..] else {
            return;
        };
        let square = if let Some(mut equation) = Equation::from_anf(&s.heap, output, rhs) {
            equation.ports = equation.ports.map(|i| s.get(i));
            if equation.sort == Sort::Int {
                for id in equation.ports {
                    if s.free(id) {
                        self.bounds.entry(id).or_default().signed();
                    }
                }
            }
            if let (Op::Mul, Some(shape)) = (equation.op, self.products.as_mut()) {
                shape.note(s, equation.ports);
            }
            self.equations.push(equation);
            equation.op == Op::Mul && equation.ports[0] == equation.ports[1]
        } else {
            f == "**" && s.index(y, p) == Some(2)
        };
        if s.free(x) && square {
            if let Some(target) = s.num(output, p) {
                self.square = Some((s.get(x), target, rhs));
                self.bounds.entry(s.get(x)).or_default();
            }
        }
    }

    fn cells(&mut self, s: &State, p: &mut Pool, xs: &[Id], kind: Cells<'_>) {
        let mut free = Vec::new();
        let mut used = Vec::new();
        for &id in xs {
            if s.free(id) {
                free.push(s.get(id));
            } else if let Some(v) = s.num(id, p) {
                used.push(v);
            }
        }
        for &id in &free {
            // Register each wire in order, including for the writer check
            // in definition. Only copying the excluded values can wait.
            let d = self.bounds.entry(id).or_default();
            match kind {
                Cells::Permutation(_) => {
                    d.lower(p, one());
                    d.upper(p, Word::small(xs.len()));
                    d.exclude(&used);
                }
                Cells::NaturalDistinct => {
                    d.lower(p, zero());
                    d.exclude(&used);
                }
                Cells::Distinct => d.exclude(&used),
                Cells::Deferred(_) => (),
            }
        }
        match kind {
            Cells::Permutation(goal) if used.len() + free.len() == xs.len() => {
                // State::cells checked every occupied value against 1..=size.
                self.groups.push(Permutation {
                    goal,
                    free,
                    used: used.into_iter().map(|v| v.index_value().unwrap()).collect(),
                    size: xs.len(),
                });
            }
            Cells::NaturalDistinct if free.len() > 1 => self.injections.push(free),
            Cells::Deferred(batches) if !free.is_empty() && !used.is_empty() => {
                batches.push(Exclusions { free, used })
            }
            _ => (),
        }
    }

    fn collect(s: &State, p: &mut Pool, prog: &Program) -> Self {
        Self::collect_for(s, p, prog, Collection::Direct)
    }

    fn collect_for(s: &State, p: &mut Pool, prog: &Program, mode: Collection) -> Self {
        let mut constraints = Self {
            products: matches!(mode, Collection::Dfs).then(residues::Shape::default),
            ..Self::default()
        };
        let mut distinct = Vec::new();
        for (at, &job) in s.delayed.iter().enumerate() {
            let (Goal::Run(i) | Goal::Operand(i)) = job else {
                continue;
            };
            let (name, a) = match &s.heap[s.get(i)] {
                Term::Define(v, rhs) => {
                    constraints.definition(s, p, *v, *rhs);
                    continue;
                }
                Term::Call(name, a) => (name, a),
                _ => continue,
            };
            if matches!(name.as_str(), "$integer" | "int_lt" | "int_ne") {
                for &id in a {
                    if s.free(id) {
                        constraints.bounds.entry(s.get(id)).or_default().signed();
                    }
                }
            }
            let op = if prog.fused(name, a.len()) {
                "$cells"
            } else {
                scalar_op(name)
            };
            match (op, &a[..]) {
                (builtin::NATURAL, &[v]) if s.free(v) => {
                    constraints.natural_guards += 1;
                    constraints
                        .bounds
                        .entry(s.get(v))
                        .or_default()
                        .lower(p, zero());
                }
                (builtin::BETWEEN, &[l, h, v]) if s.free(v) => {
                    let domain = constraints.bounds.entry(s.get(v)).or_default();
                    if let Some(n) = s.num(l, p) {
                        domain.lower(p, n);
                    }
                    if let Some(n) = s.num(h, p) {
                        domain.upper(p, n);
                    }
                }
                ("<" | ">" | "<=" | ">=" | "!=", &[x, y]) => {
                    let (v, n, rev) = if s.free(x) {
                        (x, y, false)
                    } else {
                        (y, x, true)
                    };
                    if s.free(v) {
                        if let Some(n) = s.num(n, p) {
                            constraints
                                .bounds
                                .entry(s.get(v))
                                .or_default()
                                .compare(p, op, rev, n);
                        } else if constraints.first_comparison.is_none() && s.free(n) {
                            constraints.first_comparison = Some(at);
                        }
                    }
                }
                ("$cells", xs) => constraints.cells(s, p, xs, Cells::Permutation(i)),
                _ => {
                    let kind = match (op, a.len()) {
                        (builtin::PERMUTATION, 2) => Cells::Permutation(i),
                        (builtin::ALL_DISTINCT, 1) if matches!(mode, Collection::Cached) => {
                            Cells::Deferred(&mut distinct)
                        }
                        (builtin::ALL_DISTINCT, 1) => Cells::Distinct,
                        _ => match prog.aggregate(name, a.len()) {
                            Some(Aggregate::Permutation) => Cells::Permutation(i),
                            Some(Aggregate::AllDifferent) => Cells::NaturalDistinct,
                            Some(Aggregate::AtMost) => {
                                constraints.capacity(s, a, p);
                                continue;
                            }
                            None => {
                                if constraints.erased.is_none()
                                    && prog.predicate(name, a.len()).is_some_and(|v| {
                                        v.fallback(!matches!(mode, Collection::Dfs))
                                    })
                                {
                                    constraints.erased = Some((at, i));
                                }
                                continue;
                            }
                        },
                    };
                    if let List::Ready(cells) = s.list(*a.last().unwrap()) {
                        constraints.cells(s, p, &cells, kind);
                    }
                }
            }
        }
        // An all_distinct may precede the permutation that bounds its cells.
        // An explicit window in 1..=64 guarantees a finite decoder choice
        // (or failure) before reaching the paid arithmetic fallback.
        for batch in distinct {
            batch.apply(&mut constraints.bounds);
        }
        constraints
    }

    // Permutation supports, in the same order for cached and direct walks.
    fn support(&self, p: &Pool, mut db: Option<&mut db::Db>) -> db::Support {
        use db::Support;
        if let Some(db) = db.as_deref_mut() {
            db.advance();
        }
        for Permutation {
            goal,
            free,
            used,
            size,
        } in &self.groups
        {
            if let Some(db) = db.as_deref_mut().filter(|_| (1..=64).contains(size)) {
                match db.support(*goal, free, used, *size, &self.bounds, p) {
                    Support::Stable => continue,
                    result => return result,
                }
            }
            for v in 1..=*size {
                if !used.contains(&v) {
                    let mut support = free
                        .iter()
                        .filter(|&&i| self.bounds[&i].allows(p, Word::small(v)));
                    let Some(&id) = support.next() else {
                        return Support::Missing;
                    };
                    if support.next().is_none() {
                        return Support::Forced(id, v);
                    }
                }
            }
        }
        Support::Stable
    }
}

impl State {
    // A discarded numeric result (for instance 0 * (u + 1)) must not
    // turn a closed answer into "unresolved". A list of total definitions
    // can always be satisfied if each output is fresh even after aliasing.
    // Display and proof output both require the query itself to be ground.
    fn only_unused_definitions(&self) -> bool {
        let mut seen = vec![false; self.heap.len()];
        for job in &self.delayed {
            let Goal::Run(i) = *job else {
                return false;
            };
            let Term::Define(output, rhs) = self.heap[i] else {
                return false;
            };
            let Term::Call(op, args) = &self.heap[rhs] else {
                return false;
            };
            if args.len() != 2 || !matches!(arithmetic(op, args.len()), Some("+" | "-" | "*" | "="))
            {
                return false;
            }
            for &a in args {
                let id = self.get(a);
                if !matches!(self.heap[id], Term::Free | Term::Num(_)) {
                    return false;
                }
                seen[id] = true;
            }
            let id = self.get(output);
            if !self.free(id) || seen[id] {
                return false;
            }
            seen[id] = true;
        }
        true
    }

    fn choose(
        &mut self,
        mut c: Constraints,
        p: &mut Pool,
        (prog, query, report): (&Program, &Query, Option<Id>),
        (try_cover, complete, first): (bool, bool, bool),
        cache: Option<&mut Cache>,
        left: &mut usize,
    ) -> Step {
        let decoded = cache.is_some();
        let db = cache.and_then(|c| c.db.as_mut());
        if c.bounds.values().any(|d| d.empty(p)) {
            return Step::Fail;
        }
        // A single injection with only unary bounds needs no extra
        // pass. Other groups or residuals may use its exclusions.
        // Preserve every decoder edge, including on cold walks.
        let filter = !decoded
            && (c.first_comparison.is_some()
                || !c.equations.is_empty()
                || !c.groups.is_empty()
                || c.injections.len() + c.capacities.len() > 1);
        for group in &c.capacities {
            if group.restrict(p, &mut c.bounds, filter).is_err() {
                return Step::Fail;
            }
        }
        let mut projection = if !c.equations.is_empty() {
            let result = affine::Projection::collect(self, p, &c.bounds, &c.equations);
            if let Ok(joined) = &result {
                joined.recover_lower_bounds(p, &mut c.bounds);
            }
            result
        } else {
            Ok(affine::Projection::default())
        };
        if let Some((id, target, _)) = c.square {
            let d = &c.bounds[&id];
            if d.signed_roots(p) {
                let Some(root) = p.square_root(target) else {
                    return Step::Fail;
                };
                let mut negative = zero();
                p.sub(&mut negative, root);
                let mut roots = Vec::new();
                if negative != root && d.allows(p, negative) {
                    roots.push(negative);
                }
                if d.allows(p, root) {
                    roots.push(root);
                }
                return Step::Enumerate(id, Candidates::Roots(roots), None);
            }
        }
        let mut support = c.support(p, db);
        if matches!(support, db::Support::Stable) {
            for free in &c.injections {
                if let Some(result) =
                    matching::injection(&mut c.bounds, free, (!decoded).then_some(&mut *p), filter)
                {
                    support = result;
                    break;
                }
            }
        }
        if matches!(support, db::Support::Missing) {
            return Step::Fail;
        }
        if try_cover {
            if let Some(step) = cover::first(self, &c, complete.then_some((prog, query)), left) {
                return step;
            }
        }
        if let db::Support::Forced(id, v) = support {
            self.assign(id, Word::small(v));
            return Step::Done;
        }

        // No cheap support move or exact cover proposal. Check each
        // remaining permutation as an injection without changing any
        // decoder edges or the support cache's dependency prefixes.
        if !decoded
            && c.groups.iter().any(|g| {
                matching::injection(&mut c.bounds, &g.free, None, false)
                    == Some(db::Support::Missing)
            })
        {
            return Step::Fail;
        }

        let mut best: Option<(Id, Window)> = None;
        let mut masks = residues::Support::default();
        for (&id, d) in &c.bounds {
            let Some(w) = d.window(p) else { continue };
            if w.len() == 0 {
                return Step::Fail;
            }
            if w.len() == 1 {
                let mut v = Word::small(w.offsets()[0]);
                p.add(&mut v, w.base);
                self.assign(id, v);
                return Step::Done;
            }
            // Even a dead subtree has a decoder address. Only plain DFS
            // may reject it. An assumed lower bound is never a residue fact.
            if !decoded && !c.equations.is_empty() && d.bounded_below() && w.high < residues::PERIOD
            {
                masks.seed(id, p.residue64(w.base), w.high, &w.excluded);
            }
            if best.as_ref().is_none_or(|(_, old)| w.len() < old.len()) {
                best = Some((id, w));
            }
        }
        // Prefer finite inputs over inverting a square of a computed
        // intermediate. The principal root of (x-5)^2=9 loses x=2.
        if let Some((id, target, rhs)) = c.square {
            let d = &c.bounds[&id];
            if best.is_none() || !d.defer_square() {
                let Some(root) = p.square_root(target) else {
                    return Step::Fail;
                };
                // Only typed queries register computed inputs. Their ANF
                // expressions retain the source prefix even if alignment
                // adds slots or a caller aliases an operand to a clause.
                // An overloaded operator can read a negative operand,
                // including an intermediate such as X-5 for natural X.
                if rhs < query.nodes.len()
                    && !query.inputs().is_empty()
                    && !d.bounded_below()
                    && root != zero()
                {
                    let negative = affine::negate(p, root);
                    // An explicit cast or natural demand can also bound
                    // an alias. Preserve the old path if this sign is ruled out.
                    if d.allows(p, negative)
                        && projection.as_ref().is_ok_and(|views| {
                            let (_, f, domain) = views.coordinate(p, id);
                            domain.is_none_or(|d| {
                                let x = f.inverse(p).eval(p, negative);
                                d.allows(p, x)
                            })
                        })
                    {
                        let mut roots = vec![negative];
                        if d.allows(p, root) {
                            roots.push(root);
                        }
                        return Step::Enumerate(id, Candidates::Roots(roots), None);
                    }
                }
                self.assign(id, root);
                return Step::Done;
            }
        }
        // Intersect any selected window in place. Hold a newly
        // discovered one behind every existing suspension rule.
        let mut alternate = None;
        // Keep every existing decoder edge, even a dead one. When there is
        // no individual finite choice, a whole component may still be finite.
        if !c.equations.is_empty() && (!decoded || best.is_none()) {
            let Ok(joined) = &mut projection else {
                return Step::Fail;
            };
            if !decoded {
                // Exactly one pass owns the temporary root masks.
                // With no seed the product pass supplies its own images.
                let mut products = c
                    .may_join
                    .then(|| residues::Products::start(c.products.as_ref()));
                if !masks.is_empty()
                    && self
                        .residue_support(p, masks, &c.equations, joined, products.take())
                        .is_err()
                {
                    return Step::Fail;
                }
                match joined.forced_product(self, p, &c.bounds, &c.equations, products) {
                    Err(()) => return Step::Fail,
                    Ok(Some((id, value))) => {
                        self.assign(id, value);
                        return Step::Done;
                    }
                    Ok(None) => (),
                }
            }
            let Ok(choice) = joined.refine(p, best) else {
                return Step::Fail;
            };
            best = choice;
        }
        // Keep all decoder edges and any opaque structural goals.
        // Without a signed link every original slot is its own root.
        if !decoded && c.groups.is_empty() {
            if let (Some(start), Ok(joined)) = (c.first_comparison, &mut projection) {
                let target = if best.is_some() {
                    &mut best
                } else {
                    &mut alternate
                };
                if let Err(error) =
                    joined.check_comparisons(self, p, (start, report), &c.bounds, target, left)
                {
                    return match error {
                        ComparisonError::Impossible => Step::Fail,
                        ComparisonError::Exhausted => {
                            *left = 0;
                            Step::Exhausted
                        }
                    };
                }
            }
        }
        if let Some((id, mut w)) = best {
            if first
                && !decoded
                && !c.equations.is_empty()
                && (c.may_join || c.first_comparison.is_some())
            {
                if let Ok(views) = projection {
                    let mark = p.mark();
                    let result = views.narrow(self, p, c, id, &mut w, left);
                    // Only the chosen wire survives, possibly rebased.
                    p.rewind_keep(mark, &mut w.base);
                    match result {
                        Err(ComparisonError::Exhausted) => {
                            *left = 0;
                            return Step::Exhausted;
                        }
                        Err(ComparisonError::Impossible) => return Step::Fail,
                        Ok(()) => {}
                    }
                }
            }
            Step::Enumerate(id, Candidates::Offsets(w.base, w.offsets()), None)
        } else if self.only_unused_definitions() {
            self.delayed.clear();
            Step::Done
        } else {
            // Try joint propagation only if the direct and affine
            // choices above left the branch without a finite window.
            let step = match projection
                .and_then(|views| views.arithmetic_choice(self, p, c.bounds, &c.equations))
            {
                Err(()) => Step::Fail,
                Ok(affine::Arithmetic::Choice(id, values)) => Step::Enumerate(id, values, None),
                Ok(affine::Arithmetic::Suspended(views, limit)) => {
                    if c.equations.is_empty() || !self.scalar_frontier() {
                        Step::Wait
                    } else {
                        census::suspended(self, prog, p, &views, &c.equations, limit, left)
                    }
                }
            };
            match (step, alternate) {
                (Step::Wait, Some((id, w))) => {
                    Step::Enumerate(id, Candidates::Offsets(w.base, w.offsets()), None)
                }
                // No finite choice. Unfold a checked constraint so a
                // suspended aggregate cannot hide scalar consequences.
                // Recursive premises then see a strictly shorter spine.
                (Step::Wait, None) if !prog.aggregates.is_empty() => {
                    for (pos, &job) in self.delayed.iter().enumerate() {
                        let Goal::Run(i) = job else { continue };
                        let Term::Call(name, args) = &self.heap[self.get(i)] else {
                            continue;
                        };
                        if let Some(group) = prog.aggregate(name, args.len()) {
                            if complete
                                && matches!(group, Aggregate::AllDifferent | Aggregate::AtMost)
                            {
                                if let Some(step) = completion::propose(self, prog, query, p, left)
                                {
                                    return step;
                                }
                                if *left == 0 {
                                    return Step::Exhausted;
                                }
                            }
                            self.delayed.remove(pos);
                            return self.clauses(
                                i,
                                prog,
                                name.clone(),
                                args.clone(),
                                decoded,
                                Some(query),
                            );
                        }
                    }
                    Step::Wait
                }
                (step, _) => step,
            }
        }
    }
}

// A branching assignment in the ordinary traversal. Each
// candidate owns one contiguous block of the resulting stream.
pub(crate) struct Split<'a> {
    pub wire: Id,
    candidates: &'a Candidates,
    pub rows: Option<std::ops::Range<usize>>,
    suspended: usize,
    tied: &'a mut Vec<Tied>,
}

impl Split<'_> {
    pub(crate) fn follow(&mut self, p: &mut Pool, rank: usize, rows: std::ops::Range<usize>) {
        let value = self.candidates.value(rank, p);
        // A common case is a single unresolved child. Avoid reserving
        // space for a batch of large pooled words for that one step.
        if self.tied.is_empty() {
            self.tied.reserve_exact(1);
        }
        self.tied.push(Tied { value, rows });
    }

    pub(crate) fn scratch(&self) -> usize {
        self.suspended + self.tied.capacity() * size_of::<Tied>()
    }

    // Offset windows and ranked runs are ascending. Roots keep their
    // explicit enumeration order. Words here all belong to p.
    pub(crate) fn rank(&self, p: &mut Pool, mut v: Word) -> Option<usize> {
        match self.candidates {
            Candidates::Offsets(base, xs) => {
                p.sub(&mut v, *base);
                xs.binary_search(&v.index_value()?).ok()
            }
            Candidates::Runs(runs) => runs.rank(p, v),
            Candidates::Roots(xs) => xs.iter().position(|&n| n == v),
            Candidates::Tied(groups) => groups.iter().position(|g| g.value == v),
        }
    }
}

#[test]
fn split_rank_matches_enumeration() {
    let mut p = Pool::new();
    for base in ["-3".to_string(), "0".to_string(), "9".repeat(90)] {
        let mut at = p.integer(&base);
        let mut points = Vec::new();
        for _ in 0..10 {
            points.push(at);
            p.add(&mut at, one());
        }
        let mut d = Domain::default();
        d.lower(&p, points[1]);
        d.upper(&p, points[8]);
        d.exclude(&[points[2], points[4], points[5]]);
        let w = d.window(&mut p).unwrap();
        for candidates in [
            Candidates::Offsets(w.base, w.offsets()),
            Candidates::Runs(d.ranked_window(&mut p).unwrap()),
            Candidates::Roots(vec![points[8], points[1]]),
        ] {
            let split = Split {
                wire: 0,
                candidates: &candidates,
                rows: None,
                suspended: 0,
                tied: &mut vec![],
            };
            let values: Vec<_> = (0..candidates.len())
                .map(|i| candidates.value(i, &mut p))
                .collect();
            for (i, &v) in values.iter().enumerate() {
                assert_eq!(split.rank(&mut p, v), Some(i));
            }
            for &v in &points {
                assert_eq!(split.rank(&mut p, v), values.iter().position(|&x| x == v));
            }
        }
    }
}

pub(crate) enum Assignment<'a> {
    Split(Split<'a>),
    Row(&'a [(Id, Word)]),
}

type Visit<'a> = dyn FnMut(&mut Pool, Assignment<'_>, &mut usize) -> Result<std::ops::ControlFlow<()>, String>
    + 'a;

// Continuing to the end certifies traversal only when every branch is
// resolved. Stopping at a witness needs no claim about the other branches.
pub fn assignments(
    query: &Query,
    p: &mut Pool,
    budget: &mut usize,
    mut visit: impl FnMut(
        &mut Pool,
        &[(Id, Word)],
        &mut usize,
    ) -> Result<std::ops::ControlFlow<()>, String>,
) -> Result<(), String> {
    inspect_assignments(query, p, budget, |p, event, left| match event {
        Assignment::Row(values) => visit(p, values, left),
        Assignment::Split(_) => Ok(std::ops::ControlFlow::Continue(())),
    })
}

// The AIR witness writer can accept one reconstructed record. Ordered
// visitors and separator counts retain the original traversal.
pub(crate) fn first_assignment(
    query: &Query,
    p: &mut Pool,
    budget: &mut usize,
    mut accept: impl FnMut(&mut Pool, &[(Id, Word)]) -> bool,
) -> Result<(), String> {
    let mut visit = |pool: &mut Pool, event: Assignment<'_>, _: &mut usize| {
        Ok(match event {
            Assignment::Row(row) if accept(pool, row) => std::ops::ControlFlow::Break(()),
            _ => std::ops::ControlFlow::Continue(()),
        })
    };
    solve(
        &Program::default(),
        query,
        p,
        false,
        Output::Assignment(AssignmentSearch {
            visit: &mut visit,
            first: true,
        }),
        budget,
    )?;
    Ok(())
}

// A split probe can discharge this subtree or follow only the
// children whose complete witness rows still need ordering. With no
// such request, continuing resumes this same unmodified traversal.
pub(crate) fn inspect_assignments(
    query: &Query,
    p: &mut Pool,
    budget: &mut usize,
    mut visit: impl FnMut(
        &mut Pool,
        Assignment<'_>,
        &mut usize,
    ) -> Result<std::ops::ControlFlow<()>, String>,
) -> Result<(), String> {
    solve(
        &Program::default(),
        query,
        p,
        false,
        Output::Assignment(AssignmentSearch {
            visit: &mut visit,
            first: false,
        }),
        budget,
    )?;
    Ok(())
}

pub struct AssignmentSearch<'a> {
    visit: &'a mut Visit<'a>,
    first: bool,
}

type Certifier<'a> = dyn FnMut(String) -> Result<Attempt, String> + 'a;

pub enum Output<'a> {
    Census(
        &'a mut Kernel,
        &'a mut dyn FnMut(&mut Kernel, &str) -> Result<(), String>,
    ),
    Assignment(AssignmentSearch<'a>),
    Search(&'a mut Kernel),
    Checked(&'a mut Kernel),
    Graph(
        &'a mut Kernel,
        &'a mut crate::lf_parse::QueryGraph,
        Option<String>,
    ),
    Proof(&'a mut Kernel),
    // A checked LF arm also owns this query. The projection's proof
    // must be available for the same graph replay as a direct proof.
    Projected(&'a mut Kernel, &'a [Id]),
    Certify(&'a mut Kernel, Option<&'a mut Certifier<'a>>),
}

impl Output<'_> {
    fn kernel(&mut self) -> &mut Kernel {
        match self {
            Self::Census(k, _)
            | Self::Graph(k, ..)
            | Self::Search(k)
            | Self::Checked(k)
            | Self::Proof(k)
            | Self::Projected(k, _)
            | Self::Certify(k, _) => k,
            Self::Assignment(_) => unreachable!("scalar assignment has no LF definitions"),
        }
    }
}

pub fn solve(
    prog: &Program,
    query: &Query,
    p: &mut Pool,
    witness: bool,
    output: Output<'_>,
    budget: &mut usize,
) -> Result<String, String> {
    Run {
        witness,
        incomplete: false,
    }
    .solve(prog, query, p, output, budget)
}

/// A checked first-order witness remains valid after an incomplete
/// higher-order search. A failed projection cannot close that branch.
#[derive(Default)]
pub struct Run {
    pub witness: bool,
    pub incomplete: bool,
}

pub(crate) enum PathError {
    UndefinedRoot(String),
    Other(String),
}
impl From<String> for PathError {
    fn from(s: String) -> Self {
        Self::Other(s)
    }
}
impl From<&str> for PathError {
    fn from(s: &str) -> Self {
        Self::Other(s.into())
    }
}
impl From<PathError> for String {
    fn from(e: PathError) -> Self {
        match e {
            PathError::UndefinedRoot(s) | PathError::Other(s) => s,
        }
    }
}

impl Run {
    pub fn solve(
        self,
        prog: &Program,
        query: &Query,
        p: &mut Pool,
        output: Output<'_>,
        budget: &mut usize,
    ) -> Result<String, String> {
        drive(prog, query, p, self, output, None, budget).map_err(String::from)
    }

    // The enclosing draw owns its LF signature. Even identical query
    // text may refer to different declarations on a sibling path.
    pub(crate) fn path(
        self,
        prog: &Program,
        query: &Query,
        p: &mut Pool,
        d: &mut Decoder,
        output: Output<'_>,
        budget: &mut usize,
    ) -> Result<String, PathError> {
        drive(
            prog,
            query,
            p,
            self,
            output,
            Some((d, &mut Cache::new(false))),
            budget,
        )
    }
}

pub fn probe(
    prog: &Program,
    query: &Query,
    p: &mut Pool,
    d: &mut Decoder,
    cache: &mut Cache,
    budget: &mut usize,
    output: Output<'_>,
) -> Result<String, String> {
    drive(
        prog,
        query,
        p,
        Run::default(),
        output,
        Some((d, cache)),
        budget,
    )
    .map_err(String::from)
}
fn within_limits(heap: usize, suspended: usize) -> bool {
    heap <= 2_000_000 && suspended <= 10_000
}

// A pure permutation proposal yields to any further choice. Both
// resource covers and completions can encounter branching atMost
// constructors, so keep their alternatives inside the trial.
struct Trial {
    depth: Option<usize>,
    branch: Branch,
    readers: wake::Watch,
    unresolved: bool,
    mark: usize,
}

impl Trial {
    fn save(
        s: &mut State,
        mark: usize,
        readers: &wake::Watch,
        unresolved: bool,
        depth: Option<usize>,
    ) -> Self {
        Self {
            depth,
            branch: Branch::save(s),
            readers: readers.clone(),
            unresolved,
            mark,
        }
    }
}

// Search state, readers and nested choices are local to drive. Only the
// borrowed pool outlives an early return (including budget and LF errors).
// Text and graph exports already own their literals.
struct Replay<'a> {
    pool: &'a mut Pool,
    trial: Option<Trial>,
}

impl Drop for Replay<'_> {
    fn drop(&mut self) {
        if let Some(saved) = &self.trial {
            self.pool.rewind(saved.mark);
        }
    }
}

fn drive(
    prog: &Program,
    query: &Query,
    p: &mut Pool,
    run: Run,
    mut output: Output<'_>,
    mut decoder: Option<(&mut Decoder, &mut Cache)>,
    budget: &mut usize,
) -> Result<String, PathError> {
    let certify = matches!(
        output,
        Output::Certify(..) | Output::Proof(_) | Output::Projected(..)
    );
    let mut rejected = match &mut output {
        Output::Graph(_, _, prior) => prior.take(),
        _ => None,
    };
    // Offer only the first split of the root or of a requested block.
    let mut probe = matches!(output, Output::Assignment(_));
    let mut rows = None;
    let mut retained = 0;
    let reconstruct = matches!(
        output,
        Output::Checked(_)
            | Output::Graph(..)
            | Output::Proof(_)
            | Output::Projected(..)
            | Output::Census(..)
    );
    let resume = if let Some((d, cache)) = &mut decoder {
        let start = cache.start(prog, p, d, budget);
        if d.pending != 0 {
            return Ok(String::new());
        }
        start
    } else {
        None
    };
    let mut initial = resume.unwrap_or_else(|| {
        let root = if prog.primitive_proofs(query).is_some() {
            Goal::Prove(query.root)
        } else {
            Goal::Run(query.root)
        };
        if let Some(plans) = query.plans() {
            return State {
                plans: Some(plans),
                heap: query.instantiate().0,
                indices: query.application_indices().to_vec(),
                goals: vec![root],
                reconstruct,
                ..State::default()
            };
        }
        let (heap, setup) = query.instantiate();
        // Let the selected clause fix its own indices before comparing
        // them by conversion with a caller's erased arguments.
        let mut goals: Vec<_> = query
            .inferred_fields()
            .iter()
            .rev()
            .copied()
            .map(Goal::Field)
            .collect();
        goals.push(root);
        goals.extend(setup.into_iter().rev().map(Goal::Run));
        State {
            heap,
            returned: query.returned.clone(),
            indices: query.application_indices().to_vec(),
            goals,
            reconstruct,
            ..State::default()
        }
    });
    if let Some((_, cache)) = &decoder {
        cache.track(&mut initial);
    }
    let ordered =
        decoder.is_none() && !matches!(output, Output::Assignment(_) | Output::Census(..));
    let mut queue = fair::Queue::new(*budget);
    let mut s = initial;
    let mut stack = Vec::<(Branch, Choice, usize, wake::Watch)>::new();
    // Each live DFS save retains at most one fixed-size reader table.
    // The existing 10,000-suspension limit bounds these snapshots too.
    let mut watched = wake::Watch::default();
    let early = decoder.is_none()
        && matches!(
            output,
            Output::Checked(_)
                | Output::Proof(_)
                | Output::Projected(..)
                | Output::Graph(..)
                | Output::Search(_)
        );
    let mut suspended = 0usize;
    let mut out = String::new();
    let convert = prog.has_views(query);
    let mut unresolved = run.incomplete;
    let check_coverage = prog.has_blocked_predicates();
    // Offer one complete assignment at the first fixed point. Keep every
    // original choice in paid walks, enumerations and ordered callbacks.
    let mut try_cover = !query.all
        && decoder.is_none()
        && !matches!(
            output,
            Output::Census(..) | Output::Assignment(_) | Output::Certify(..)
        );
    let complete = try_cover && reconstruct && !run.incomplete;
    let first_row = matches!(
        output,
        Output::Assignment(AssignmentSearch { first: true, .. })
    );
    let natural = complete || first_row;
    let report = if first_row {
        s.report_root(query)
    } else {
        None
    };
    let mut retry = false;
    let mut replay = Replay {
        pool: p,
        trial: None,
    };
    let p = &mut *replay.pool;
    let trial = &mut replay.trial;
    let mut next = None;
    loop {
        let mut expired;
        let choice = 'search: loop {
            // Reading a proof into a value needs one heap node per
            // selected instance. Check the whole allocation up front.
            let heap = match s.goals.last() {
                Some(Goal::ProofValue(_, start, _)) => s.heap.len() + (s.proofs.len() - *start),
                _ => s.heap.len(),
            };
            // A trial owns a pool rewind. Switch tasks only between
            // complete proposals so sibling allocations cannot be lost.
            expired = *budget <= queue.stop
                && trial.is_none()
                && (!stack.is_empty() || queue.pending > 0);
            if *budget == 0
                || !within_limits(heap + queue.heap, suspended + queue.pending)
                || expired && !queue.charge(&s, &stack, suspended, budget)
            {
                if matches!(output, Output::Census(..)) {
                    return Err(if *budget == 0 {
                        "budget_exhausted"
                    } else {
                        "resource_limit"
                    }
                    .into());
                }
                if matches!(output, Output::Assignment(_)) {
                    return Err("assignment budget exhausted".into());
                }
                if certify && decoder.is_none() {
                    return Err("certificate search budget exhausted".into());
                }
                if let Some((d, _)) = &mut decoder {
                    if d.combined {
                        d.unresolved();
                        return Ok(String::new());
                    }
                }
                out.push_str("budget_exhausted\n");
                return Ok(out);
            }
            if next.is_some() || expired {
                break None;
            }
            *budget -= 1;
            // A domain check is the final query obligation. Ordinary
            // propagation runs first. A still-open domain can acquire
            // more information from the next erased proof assignment.
            let mut job = s.goals.pop();
            if let Some(saved @ Goal::Field(FieldConstraint::Domain(check))) = job {
                if s.delayed.is_empty() {
                    match prog.selected_domain(
                        output.kernel(),
                        p,
                        &s.heap,
                        &s.indices,
                        (query, check),
                        budget,
                    ) {
                        Ok(Some(true)) => continue,
                        Ok(Some(false)) => break None,
                        Ok(None) if (reconstruct || certify) && !s.ground(query, p) => (),
                        Ok(None) => {
                            unresolved = true;
                            break None;
                        }
                        Err(_) if *budget == 0 => continue,
                        Err(e) => return Err(e.into()),
                    }
                }
                s.goals.push(saved);
                job = None;
            }
            if let Some(Goal::Field(FieldConstraint::Element(a, b))) = job {
                if let Some((name, hidden)) = s.inferred_type(query, a, b) {
                    let same = prog.represents_type(output.kernel(), name, hidden, budget);
                    if *budget == 0 {
                        continue;
                    }
                    if same? {
                        s.link(a, b);
                        continue;
                    }
                }
            }

            let mut erased = None;
            let mut propose = false;
            let mut deferred = Vec::new();
            let mut callbacks = Callbacks::new();
            let mut split = None;
            if job.is_none()
                && s.delayed.is_empty()
                && (reconstruct || certify)
                && !s.answer_ground(query, p, &mut deferred)
            {
                if trial.is_some() {
                    break None;
                }
                let projected = matches!(output, Output::Projected(..));
                let Some(step) = s.split_evidence(
                    output.kernel(),
                    prog,
                    query,
                    budget,
                    projected.then_some(&mut callbacks),
                ) else {
                    *budget = 0;
                    continue;
                };
                deferred.clear();
                if !matches!(step, Step::Wait)
                    || callbacks.is_empty()
                    || !s.ready(query, p, &mut deferred, Some(&callbacks))
                {
                    split = Some(step);
                }
            }
            let conversion = convert.then_some((prog, &mut *budget));
            let step = match job {
                Some(Goal::Conflict) => Step::Fail,
                Some(Goal::Unresolved) => {
                    unresolved = true;
                    break None;
                }
                Some(Goal::LeaveProof(..)) => Step::Done,
                Some(Goal::ProofPremise(id, depth)) => {
                    if depth > READBACK_DEPTH {
                        unresolved = true;
                        break None;
                    }
                    s.goals.push(Goal::LeaveProof(depth));
                    s.goals.push(Goal::Run(id));
                    Step::Done
                }
                Some(Goal::ProofValue(wire, start, _)) => {
                    match s.build_witness(wire, start, budget) {
                        Some(step) => step,
                        None => {
                            *budget = 0;
                            continue;
                        }
                    }
                }
                Some(Goal::Conclusion(id, rule, off)) => s.conclusion(id, rule, off, prog, budget),
                Some(Goal::Subject(wire, rule, refine)) => {
                    use crate::frontend::SubjectIndices;
                    let mark = p.mark();
                    match prog.subject_indices(
                        output.kernel(),
                        p,
                        &s.heap,
                        &s.indices,
                        (wire, rule, refine),
                        budget,
                    ) {
                        Ok(SubjectIndices::Checked(true)) => Step::Done,
                        Ok(SubjectIndices::Checked(false)) => Step::Fail,
                        Ok(SubjectIndices::Pending) => {
                            p.rewind(mark);
                            Step::Wait
                        }
                        Ok(SubjectIndices::Bind(rows)) => {
                            // Only the first visit can emit equations. Recheck
                            // conversion on the resulting grounded domains.
                            s.goals.push(Goal::Subject(wire, rule, false));
                            for (slot, shape, sort) in rows {
                                let Some(value) =
                                    shape.instantiate(wire, &mut s.heap, &mut s.indices, budget)
                                else {
                                    *budget = 0;
                                    break;
                                };
                                if let Some(sort) = sort {
                                    s.indices.push((value, sort));
                                }
                                s.goals.push(Goal::Equal(slot, value));
                            }
                            Step::Done
                        }
                        Err(error) => {
                            p.rewind(mark);
                            if *budget == 0 {
                                Step::Exhausted
                            } else {
                                return Err(error.into());
                            }
                        }
                    }
                }
                Some(Goal::Number(out, call) | Goal::FieldValue(out, call)) => {
                    if matches!(output, Output::Assignment(_)) {
                        Step::Wait
                    } else {
                        match prog.read_scalar(
                            output.kernel(),
                            p,
                            &s.heap,
                            &s.indices,
                            call,
                            budget,
                        ) {
                            Ok(Some(Term::Link(_))) if matches!(job, Some(Goal::Number(..))) => {
                                Step::Wait
                            }
                            Ok(Some(value)) => {
                                s.replace(out, value);
                                s.changed = true;
                                Step::Done
                            }
                            Ok(None) => Step::Reduce(call, out),
                            Err(_) if *budget == 0 => Step::Exhausted,
                            Err(e) => return Err(e.into()),
                        }
                    }
                }
                Some(Goal::CompareConclusion(key)) => {
                    if matches!(output, Output::Assignment(_)) {
                        Step::Wait
                    } else {
                        let c = &prog.clauses[key[1]];
                        let skipped = if matches!(
                            c.constructor.as_deref(),
                            Some("$pair" | "$inl" | "$inr")
                        ) {
                            let Some(slots) = s.skipped_fields(key[0], c.head.len(), budget) else {
                                *budget = 0;
                                continue;
                            };
                            slots
                        } else {
                            Vec::new()
                        };
                        match prog.compare_conclusion(
                            output.kernel(),
                            p,
                            &s.heap,
                            &s.indices,
                            (key, &skipped),
                            budget,
                        ) {
                            Ok(Some(true)) => Step::Done,
                            Ok(Some(false)) => Step::Fail,
                            Ok(None) => Step::Wait,
                            Err(_) if *budget == 0 => Step::Exhausted,
                            Err(e) => return Err(e.into()),
                        }
                    }
                }
                Some(call @ (Goal::Run(id) | Goal::Prove(id) | Goal::Operand(id))) => {
                    if matches!(call, Goal::Operand(_)) && !matches!(output, Output::Assignment(_))
                    {
                        match s.match_operand(id, prog, output.kernel(), p, budget) {
                            Ok(Some(true)) => continue,
                            Ok(Some(false)) => {
                                s.delayed.push(call);
                                continue;
                            }
                            Ok(None) => (),
                            Err(_) if *budget == 0 => continue,
                            Err(e) => return Err(e.into()),
                        }
                    }
                    // A callback only acquires its family when call resolves
                    // the prefix. The static premise graph cannot see it.
                    let step = s.call(
                        call,
                        prog,
                        p,
                        decoder.is_some(),
                        Some((&mut *budget, query)),
                    );
                    if check_coverage
                        && matches!(s.heap.get(id), Some(Term::Call(name,_)) if prog.blocked(name))
                    {
                        if decoder.as_ref().is_some_and(|(d, _)| !d.combined) {
                            return Err("unresolved premise in decoded search".into());
                        }
                        unresolved = true;
                    }
                    step
                }
                Some(Goal::Equal(a, b)) => s.equal(a, b, p, conversion),
                Some(Goal::Field(FieldConstraint::Index(a, b))) => {
                    s.index_equation(a, b, prog, p, conversion)
                }
                Some(Goal::Field(FieldConstraint::Domain(_))) => unreachable!(),
                Some(Goal::Field(FieldConstraint::Element(a, b))) => {
                    match (s.list_type(a, prog), s.list_type(b, prog)) {
                        (Some(x), Some(y)) if x == y => Step::Done,
                        _ => s.equal(a, b, p, conversion),
                    }
                }
                None if !s.delayed.is_empty() => {
                    watched = wake::Watch::default();
                    if s.changed {
                        s.changed = false;
                        while let Some(g) = s.delayed.pop() {
                            s.goals.push(g);
                        }
                        continue;
                    }
                    if trial.is_some() {
                        break None;
                    }
                    let mode = match &decoder {
                        None => Collection::Dfs,
                        Some((_, cache)) if cache.db.is_some() => Collection::Cached,
                        _ => Collection::Direct,
                    };
                    let constraints = Constraints::collect_for(&s, p, prog, mode);
                    erased = constraints.erased;
                    let fresh = !std::mem::take(&mut retry);
                    propose = fresh && natural;
                    s.choose(
                        constraints,
                        p,
                        (prog, query, report),
                        (std::mem::take(&mut try_cover), complete && fresh, propose),
                        decoder.as_mut().map(|(_, cache)| &mut **cache),
                        budget,
                    )
                }
                None if split.is_some() => split.unwrap(),
                None => {
                    // Evidence carried by a proof may not have participated
                    // in any comparison. Require a visible instance for it too.
                    for d in deferred {
                        let selected = s.selected(d, prog, output.kernel(), budget);
                        if *budget == 0 {
                            continue 'search;
                        }
                        if selected?.is_none() {
                            break 'search None;
                        }
                    }
                    if !callbacks.is_empty() {
                        let (Output::Projected(k, objects), Some((d, _))) =
                            (&mut output, &mut decoder)
                        else {
                            unreachable!()
                        };
                        if !s.fill_callbacks(
                            (k, objects),
                            (prog, query),
                            d,
                            p,
                            budget,
                            &mut callbacks,
                        )? {
                            if *budget == 0 {
                                continue 'search;
                            }
                            break None;
                        }
                    }
                    if let Output::Assignment(AssignmentSearch { visit: accept, .. }) = &mut output
                    {
                        let Term::Call(_, ids) = &query.nodes[query.root] else {
                            return Err("expected scalar choices".into());
                        };
                        *budget = budget
                            .checked_sub(ids.len())
                            .ok_or("assignment budget exhausted")?;
                        let mut choices = Vec::with_capacity(ids.len());
                        for &id in ids {
                            let n = s.num(id, p).ok_or("unresolved scalar choice")?;
                            choices.push((id, n));
                        }
                        if accept(p, Assignment::Row(&choices), budget)?.is_break() {
                            return Ok(String::new());
                        }
                        break None;
                    }
                    let check = match &mut output {
                        Output::Graph(k, g, _) => Some((k, Some(&mut **g))),
                        Output::Checked(k) => Some((k, None)),
                        _ => None,
                    };
                    let candidate = if let Some((k, graph)) = check {
                        let recording = graph.is_some();
                        match s.check_answer(k, query, prog, p, graph, trial.is_some())? {
                            QueryCheck::Accepted if recording => return Ok(String::new()),
                            QueryCheck::Accepted => s.report(query, p, prog, run.witness),
                            QueryCheck::Missing => Ok(None),
                            QueryCheck::Rejected { reason, cost } => {
                                Err(QueryReadError::Rejected { reason, cost })
                            }
                        }
                    } else if reconstruct {
                        s.claim_with(
                            &s.proof_index(),
                            query,
                            p,
                            prog,
                            trial.is_some(),
                            (!callbacks.is_empty()).then_some(&callbacks),
                        )
                        .map_err(QueryReadError::from)
                    } else if let Output::Certify(_, check) = &mut output {
                        s.certificate(query.root, p, prog, check).map(Some)
                    } else {
                        s.report(query, p, prog, run.witness)
                    };
                    let text = match candidate {
                        Ok(Some(text)) => text,
                        Ok(None) => {
                            unresolved = true;
                            break None;
                        }
                        Err(QueryReadError::Fatal(reason)) => return Err(reason.into()),
                        Err(QueryReadError::Rejected { reason, cost }) => {
                            if let Some((d, _)) = &mut decoder {
                                if d.combined {
                                    // The outer walk owns the reserve. This
                                    // solver sees only the spendable slice.
                                    *budget = budget.saturating_sub(cost);
                                    d.rejected = Some(reason);
                                } else {
                                    d.reject(reason, budget, cost);
                                }
                                return Ok(String::new());
                            }
                            if query.all || matches!(output, Output::Census(..)) {
                                return Err(reason.into());
                            }
                            *budget = budget.saturating_sub(cost);
                            if *budget == 0 {
                                continue 'search;
                            }
                            rejected.get_or_insert(reason);
                            break None;
                        }
                    };
                    if let Output::Census(k, visit) = &mut output {
                        visit(k, &text)?;
                        break None;
                    }
                    if let Some((d, _)) = &mut decoder {
                        // A combined walk commits only after the entire source.
                        if !d.combined {
                            d.answered = true;
                        }
                        if unresolved {
                            d.unresolved();
                        }
                    }
                    if !query.all {
                        return Ok(text);
                    }
                    out.push_str(&text);
                    break None;
                }
            };
            let step =
                if convert && prog.has_subjects() && job.is_none() && matches!(step, Step::Wait) {
                    match s.split_subject(output.kernel(), p, prog, query, budget) {
                        Some(step) => step,
                        None => {
                            *budget = 0;
                            continue;
                        }
                    }
                } else {
                    step
                };
            // No pin, subject split or arithmetic choice can determine
            // the erased field. Only same-spelling clauses can supply it.
            let step = match (step, erased) {
                (Step::Wait, Some((pos, id))) => {
                    if decoder.as_ref().is_some_and(|(d, _)| !d.combined) {
                        return Err("unresolved predicate preimage in decoded search".into());
                    }
                    let Term::Call(name, args) = &s.heap[s.get(id)] else {
                        unreachable!()
                    };
                    unresolved = true;
                    s.delayed.remove(pos);
                    s.clauses(
                        id,
                        prog,
                        name.clone(),
                        args.clone(),
                        decoder.is_some(),
                        Some(query),
                    )
                }
                (step, _) => step,
            };
            if early
                && trial.is_none()
                && s.changed
                && !s.delayed.is_empty()
                && (matches!(step, Step::Choose(_))
                    || matches!(&step, Step::Enumerate(_, values, Some(_)) if values.len() > 1))
                && watched.conflict(&s, prog, budget)
            {
                break None;
            }
            match step {
                Step::Choose(choice) => {
                    let Some((d, cache)) = decoder.as_mut() else {
                        probe = false;
                        break Some(choice);
                    };
                    if !cache.choose(prog, p, d, &mut s, choice, budget) {
                        return Ok(String::new());
                    }
                }
                Step::Reduce(id, other) => {
                    use crate::frontend::Reduction;
                    let mark = p.mark();
                    let mut target = other;
                    // Number and FieldValue own a fresh output placeholder.
                    // Only equality has an opposing LF term to reduce.
                    let number = matches!(job, Some(Goal::Number(..) | Goal::FieldValue(..)));
                    let mut result = prog.expose_at(
                        output.kernel(),
                        p,
                        &s.heap,
                        &s.indices,
                        (id, (!number).then_some(other)),
                        budget,
                    );
                    // A neutral on one side does not prevent reduction
                    // on the other side of the equation.
                    if !number
                        && matches!(result, Ok(Reduction::Pending))
                        && prog.deferred(&s.heap[other])
                    {
                        target = id;
                        result = prog.expose(
                            output.kernel(),
                            p,
                            &s.heap,
                            &s.indices,
                            [other, id],
                            budget,
                        );
                    }
                    match result {
                        Ok(Reduction::Arithmetic(calc, wires)) => {
                            let Some(left) = budget.checked_sub(calc.cost) else {
                                p.rewind(mark);
                                *budget = 0;
                                continue;
                            };
                            *budget = left;
                            let value = calc
                                .instantiate(&wires, &mut s.heap, |g| s.goals.push(Goal::Run(g)));
                            if number {
                                s.link(target, value);
                            } else {
                                s.goals.push(Goal::Equal(value, target));
                            }
                        }
                        Ok(Reduction::Compared(true)) => (),
                        Ok(Reduction::Compared(false)) => break None,
                        Ok(Reduction::Argument(arg)) => s.goals.push(Goal::Equal(arg, target)),
                        Ok(Reduction::Structure(shape)) => {
                            if let Some(value) =
                                shape.instantiate_at(None, &mut s.heap, &mut s.indices, budget)
                            {
                                s.goals.push(Goal::Equal(value, target));
                            } else {
                                p.rewind(mark);
                                *budget = 0;
                            }
                        }
                        Ok(Reduction::Pending) => s
                            .delayed
                            .push(job.expect("a blocked comparison has a goal")),
                        Err(error) => {
                            p.rewind(mark);
                            if *budget == 0 {
                                continue;
                            }
                            return Err(error.into());
                        }
                    }
                }
                Step::Dictionaries(a, b) => {
                    if matches!(output, Output::Assignment(_)) {
                        unresolved = true;
                        break None;
                    }
                    let k = output.kernel();
                    let x = s.selected(a, prog, k, budget);
                    let y = s.selected(b, prog, k, budget);
                    if *budget == 0 {
                        continue;
                    }
                    match (x?, y?) {
                        (Some(x), Some(y)) if x == y => (),
                        (Some(_), Some(_)) => break None,
                        _ => s.delayed.push(job.expect("blocked dictionary equality")),
                    }
                }
                Step::Done => (),
                Step::Exhausted => continue, // Return via the shared budget boundary.
                Step::Fail => break None,
                Step::UndefinedRoot(reason) => return Err(PathError::UndefinedRoot(reason)),
                Step::Error(msg) => return Err(msg.into()),
                Step::Wait | Step::Unprojected(..) => {
                    if let Step::Unprojected(id, reason) = step {
                        // A missing rule is inconclusive only for a real
                        // premise of a typed caller on a shared LF walk.
                        if !matches!(output, Output::Projected(..))
                            || !s.checked_premise(id, budget)
                        {
                            if *budget == 0 {
                                continue;
                            }
                            return Err(reason.into());
                        }
                    }
                    if let (Some(Goal::Run(id)), Output::Projected(k, _)) = (job, &mut output) {
                        if matches!(s.heap[id], Term::Pending)
                            && s.pending_callback(id, k, query, budget)?
                        {
                            continue;
                        }
                    }
                    if let Some(g) = job {
                        // A named operand keeps its role on retry: a
                        // later pin can expose a neutral scalar. Once a
                        // callback selects a family without extra
                        // proofs it suspends as an ordinary guard. Bounds
                        // and global propagation inspect those jobs.
                        s.delayed.push(match g {
                            Goal::Prove(i) => match &s.heap[i] {
                                Term::Call(f, _) if !prog.shared_decision(f) => Goal::Run(i),
                                _ => g,
                            },
                            _ => g,
                        });
                    } else {
                        // All ordinary alternatives have stalled. Enter a single
                        // speculative row and rerun every delayed obligation.
                        if propose {
                            let mark = p.mark();
                            if let Some(row) = natural::propose(&s, query, p, budget) {
                                *trial = Some(Trial::save(
                                    &mut s,
                                    mark,
                                    &watched,
                                    unresolved,
                                    Some(stack.len()),
                                ));
                                for (wire, value) in row {
                                    s.assign(wire, value);
                                }
                                continue;
                            }
                            p.rewind(mark);
                        }
                        unresolved = true;
                        break None;
                    }
                }
                Step::Complete(mut high, roots) => {
                    *trial = Some(Trial::save(
                        &mut s,
                        p.mark(),
                        &watched,
                        unresolved,
                        Some(stack.len()),
                    ));
                    for wire in roots {
                        p.add(&mut high, one());
                        s.assign(wire, high);
                    }
                }
                Step::Cover(row, nested) => {
                    *trial = Some(Trial::save(
                        &mut s,
                        p.mark(),
                        &watched,
                        unresolved,
                        nested.then_some(stack.len()),
                    ));
                    for (wire, value) in row {
                        s.assign(wire, Word::small(value));
                    }
                }
                Step::Enumerate(id, mut values, lookup) => {
                    #[cfg(all(test, feature = "bench"))]
                    affine::note_choice(p, id, &values, &lookup);
                    if values.len() == 0 {
                        break None;
                    }
                    if probe && values.len() > 1 {
                        probe = false;
                        if let Output::Assignment(AssignmentSearch { visit: accept, .. }) =
                            &mut output
                        {
                            if lookup.is_none() {
                                let mut tied = Vec::new();
                                let split = Split {
                                    wire: id,
                                    candidates: &values,
                                    rows: rows.take(),
                                    suspended: retained,
                                    tied: &mut tied,
                                };
                                if accept(p, Assignment::Split(split), budget)?.is_break() {
                                    break None;
                                }
                                if !tied.is_empty() {
                                    retained += tied.capacity() * size_of::<Tied>();
                                    values = Candidates::Tied(tied);
                                }
                            }
                        }
                    }
                    if let Some((d, cache)) = &mut decoder {
                        if values.len() == 1 {
                            s.assign_choice(id, values.value(0, p), lookup.as_ref());
                        } else if !cache.choose(
                            prog,
                            p,
                            d,
                            &mut s,
                            Choice::Value {
                                wire: id,
                                values,
                                lookup,
                            },
                            budget,
                        ) {
                            return Ok(String::new());
                        }
                        continue;
                    }
                    break Some(Choice::Value {
                        wire: id,
                        values,
                        lookup,
                    });
                }
            }
        };
        // Only a completed, checked answer commits the trial. Exhaust its
        // nested alternatives before restoring the stalled branch. Skip
        // just this proposal on retry, never a later ordinary sibling.
        if trial
            .as_ref()
            .is_some_and(|t| t.depth.is_none_or(|d| choice.is_none() && stack.len() == d))
        {
            let saved = trial.take().unwrap();
            retry = saved.depth.is_some();
            saved.branch.restore(&mut s);
            watched = saved.readers;
            unresolved = saved.unresolved;
            p.rewind(saved.mark);
            continue;
        }
        if expired || choice.is_none() && next.is_none() && stack.is_empty() && queue.pending > 0 {
            if expired {
                queue.park(fair::Work {
                    state: s,
                    stack,
                    watched,
                    suspended,
                    retry,
                    next: None,
                });
            }
            let job = queue.next(*budget).unwrap();
            s = job.state;
            stack = job.stack;
            watched = job.watched;
            suspended = job.suspended;
            retry = job.retry;
            next = job.next;
            continue;
        }
        let (choice, i) = if let Some(resume) = next.take() {
            resume
        } else if let Some(choice) = choice {
            (choice, 0)
        } else if let Some((saved, choice, next, index)) = stack.pop() {
            saved.restore(&mut s);
            watched = index;
            (choice, next)
        } else {
            break;
        };
        // Preserve the logical stack charge: each untried clause counts
        // separately, while an entire suspended scalar domain counts once.
        if i != 0 {
            suspended -= 1;
        }
        let more = match &choice {
            Choice::Constructor { rules, .. } => {
                let more = i + 1 < rules.len();
                suspended += usize::from(more);
                more
            }
            Choice::Clause { rules, .. } | Choice::Evidence { rules, .. } => {
                if i == 0 {
                    suspended += rules.len() - 1;
                }
                i + 1 < rules.len()
            }
            Choice::Value { values, .. } => {
                let more = i + 1 < values.len();
                suspended += usize::from(more);
                if let Candidates::Tied(groups) = values {
                    probe = true;
                    rows = Some(groups[i].rows.clone());
                    if !more {
                        retained -= groups.capacity() * size_of::<Tied>();
                    }
                }
                more
            }
        };
        if ordered && more && trial.is_none() {
            queue.split(*budget);
        }
        let saved = more.then(|| Branch::save(&mut s));
        choice.resume(prog, p, &mut s, i);
        if let Some(saved) = saved {
            stack.push((saved, choice, i + 1, watched.clone()));
        }
    }
    if matches!(output, Output::Census(..)) {
        return if unresolved {
            Err("unresolved branch in answer enumeration".into())
        } else {
            Ok(String::new())
        };
    }
    if matches!(output, Output::Assignment(_)) {
        return if unresolved {
            Err("unresolved scalar assignment".into())
        } else {
            Ok(String::new())
        };
    }
    if let Some(reason) = rejected {
        return Err(reason.into());
    }
    if certify && decoder.is_none() {
        return Err("no ground certificate found".into());
    }
    // An enclosing derivation consumes just the answer text. A
    // nullary proposition can itself be named no_answer or unresolved.
    if let Some((d, _)) = decoder {
        if unresolved {
            d.unresolved();
        }
        if d.combined || d.answered {
            return Ok(out);
        }
    }
    if unresolved {
        out.push_str("unresolved\n");
    } else if out.is_empty() {
        out.push_str("no_answer\n");
    }
    Ok(out)
}

#[test]
fn selected_proofs_keep_the_first_constructor_for_each_goal() {
    let mut state = State::default();
    for (goal, name) in [(7, "first"), (3, "delayed"), (7, "later")] {
        state.proofs.push(Instance {
            goal,
            name: name.into(),
            args: vec![],
        });
        let index = state.proof_index();
        assert_eq!(index.get(7).unwrap().name, "first");
        assert!(index.get(9).is_none());
    }
    assert_eq!(state.proof_index().get(3).unwrap().name, "delayed");
}

#[test]
fn pending_view_resumes_below_the_already_expanded_head() -> Result<(), String> {
    let mut k = crate::lf::Kernel::new(100_000);
    let mut parser = crate::discovery::parser(
        "tm : type\n\
        lam : (tm -> tm) -> tm\n\
        f : tm -> tm = x => x\n\
        id : tm = lam (x => x)\n\
        p : tm -> type\n\
        fact : p (lam f)\n\
        %query p id",
    )?;
    parser.run(&mut k, false)?;
    let prog = &parser.program;
    let q = &prog.queries[0];
    let mut s = State {
        heap: q.instantiate().0,
        reconstruct: true,
        ..State::default()
    };
    let Term::Call(_, args) = &s.heap[q.root] else {
        unreachable!()
    };
    let query = args[0];
    let c = prog.clauses.iter().find(|c| c.label == "fact").unwrap();
    let fact = s.heap.len() + c.head[0];
    s.enter(c, &[query], q.root);
    s.goals.clear();
    let mut p = k.pool().clone();
    let mut short = 0;
    let size = s.heap.len();
    assert!(matches!(
        s.equal(fact, query, &mut p, Some((prog, &mut short))),
        Step::Exhausted
    ));
    assert_eq!(s.heap.len(), size);
    let mut left = 100;
    for _ in 0..2 {
        let mark = Branch::save(&mut s);
        let mut pair = (fact, query);
        loop {
            match s.equal(pair.0, pair.1, &mut p, Some((prog, &mut left))) {
                Step::Done => {
                    let Some(Goal::Equal(a, b)) = s.goals.pop() else {
                        panic!("missing child")
                    };
                    pair = (a, b);
                }
                Step::Wait => break,
                _ => panic!("expected a delayed comparison"),
            }
        }
        let retained = (s.heap.len(), s.indices.len(), left);
        assert!(retained.0 > size);
        for (a, b) in [pair, (pair.1, pair.0)] {
            assert!(matches!(
                s.equal(a, b, &mut p, Some((prog, &mut left))),
                Step::Wait
            ));
            assert_eq!((s.heap.len(), s.indices.len(), left), retained);
        }
        mark.restore(&mut s);
        assert_eq!(s.heap.len(), size);
    }
    Ok(())
}

#[test]
fn predicate_forwarding_charges_fields_before_allocation() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let mut parser = crate::discovery::parser(
        "empty : nat -> nat -> type\n\
        blocked : nat -> type = empty 1\n\
        p : nat -> nat -> nat -> type\n\
        dup : nat -> type = x => p x 1 x\n\
        ok : p 2 1 2\n\
        %query blocked _\n\
        %query dup _",
    )?;
    parser.run(&mut k, false)?;
    let program = &parser.program;
    let mut pool = k.pool().clone();
    for (index, q) in program.queries.iter().enumerate() {
        let mut s = State {
            heap: q.instantiate().0,
            ..State::default()
        };
        let mut left = 3; // Two wires, one fixed field and its new slot need four.
        let mark = s.heap.len();
        for _ in 0..2 {
            let step = s.call(
                Goal::Run(q.root),
                program,
                &mut pool,
                false,
                Some((&mut left, q)),
            );
            assert!(matches!(
                (index, step),
                (0, Step::Wait) | (1, Step::Exhausted)
            ));
            assert_eq!(s.heap.len(), mark);
        }
    }
    Ok(())
}

#[test]
fn source_typing_selects_conversion_even_without_reconstruction() -> Result<(), String> {
    let mut k = Kernel::new(100_000);
    let mut parser = crate::discovery::parser(
        "color : type\n\
        red : color\n\
        alias : color = red\n\
        gate : color -> type\n\
        yes : gate alias\n\
        %rule raw : plain alias\n\
        %query gate red\n\
        %query plain red",
    )?;
    parser.run(&mut k, false)?;
    let prog = &parser.program;
    let mut pool = k.pool().clone();
    for (q, result) in prog.queries.iter().zip(["gate red\n", "no_answer\n"]) {
        assert_eq!(
            solve(
                prog,
                q,
                &mut pool,
                false,
                Output::Search(&mut k),
                &mut 1_000
            )?,
            result
        );
        if q.typed(&k) {
            assert_eq!(
                solve(
                    prog,
                    q,
                    &mut pool,
                    false,
                    Output::Checked(&mut k),
                    &mut 1_000
                )?,
                result
            );
        }
    }
    // A fixed nth selection must compare the same way as a deferred
    // Goal::Equal. Test the primitive directly, independent of syntax.
    let mut s = State::default();
    let a = s.push(Term::Call("alias".into(), vec![]));
    let r = s.push(Term::Call("red".into(), vec![]));
    let xs = s.cons(vec![a]);
    let n = s.push(Term::Num(one()));
    let mut fuel = 100;
    for node in [
        Term::Call("=".into(), vec![a, r]),
        Term::Call(builtin::NTH.into(), vec![n, xs, r]),
    ] {
        let id = s.push(node);
        assert!(matches!(
            s.call(
                Goal::Run(id),
                prog,
                &mut pool,
                false,
                Some((&mut fuel, &prog.queries[0]))
            ),
            Step::Done
        ));
        while let Some(Goal::Equal(x, y)) = s.goals.pop() {
            assert!(matches!(
                s.equal(x, y, &mut pool, Some((prog, &mut fuel))),
                Step::Done
            ));
        }
    }
    Ok(())
}

#[test]
fn numeric_projection_exhaustion_restores_both_sides() -> Result<(), String> {
    let mut k = crate::lf::Kernel::new(100_000);
    let mut parser =
        crate::discovery::parser("f = mul 2\np : nat -> nat -> type\n%query p (f X) (f Y)")?;
    parser.run(&mut k, false)?;
    let prog = &parser.program;
    let q = &prog.queries[0];
    let mut s = State {
        heap: q.instantiate().0,
        indices: q.application_indices().to_vec(),
        ..State::default()
    };
    let Term::Call(_, args) = &s.heap[q.root] else {
        unreachable!()
    };
    let (a, b) = (args[0], args[1]);
    let mut pool = k.pool().clone();
    let original = s.heap.clone();
    let mark = Branch::save(&mut s);
    let mut full = 10_000;
    assert!(matches!(
        s.equal(a, b, &mut pool, Some((prog, &mut full))),
        Step::Done
    ));
    assert!(s.heap.len() > original.len() && !s.goals.is_empty());
    mark.restore(&mut s);
    let mut short = 10_000 - full - 1;
    assert!(matches!(
        s.equal(a, b, &mut pool, Some((prog, &mut short))),
        Step::Exhausted
    ));
    assert!(s.heap == original && s.goals.is_empty());
    assert_eq!(short, 0);
    Ok(())
}
