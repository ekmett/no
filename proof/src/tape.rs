//! Affine regions of a bounded record. First-use definitions commute
//! with wire renaming. A full assignment is accepted iff it matches the
//! replay of its boundary and satisfies the remaining constraints.
//! The affine tape takes the supplied words and any reconstructed products
//! of two private operands as inputs. Pulling row weights back to these
//! inputs and the public literals preserves all five openings.
use crate::{
    field::{Element, Field, Table, ZERO},
    plan::{Gate, Layout, Plan, Row},
    record::{self, RADIX},
};

// Plan::parse bounds both address spaces. Keep the three indices per
// wire together, with no per-wire heap allocation or list of residuals.
const NONE: u16 = u16::MAX;

#[derive(Clone, Copy)]
struct Wire {
    // Private tape inputs start with the transmitted words and end with
    // reconstructed nonlinear cuts. NONE is an affine field definition.
    // Public literals use a separate buffer.
    input: u16,
    first: u16,
    slot: u16,
}

impl Wire {
    // A repeated operand in the same row opens just one live interval.
    fn starts(&self, i: usize, ids: &[usize], pos: usize) -> bool {
        usize::from(self.first) == i && !ids[..pos].contains(&ids[pos])
    }
}

pub struct Tape<'a> {
    pub(crate) graph: &'a Plan,
    wires: Vec<Wire>,
    literals: Vec<u64>,
    supplied: usize,
    slots: usize,
    peak: usize,
}

// Addresses and live intervals are always in the original program.
// Only steps with a row consume a position in the committed domain.
struct Step<'a> {
    index: usize,
    gate: &'a Gate,
    affine: bool,
    row: Option<Row>,
}

#[cfg(test)]
#[derive(Default)]
pub(crate) struct Reads {
    pub supplied: usize,
    pub peak: usize,
    pub slots: Vec<usize>,
    pub hashed: Vec<usize>,
    pub hash_bytes: u64,
    pub loads: Vec<usize>,
    pub projections: Vec<usize>,
    cursor: Option<Vec<slot_tests::Access>>,
}

mod boundary;
mod disclosure;
pub use disclosure::{Disclosure, GateDisclosure, PublicEvaluation};
mod magnitude;
pub use magnitude::{Magnitude, MagnitudeSource, RangeLimit};
#[cfg(test)]
pub(crate) mod pressure;
pub(crate) use boundary::{Boundary, Pending};
mod retained;
pub use retained::{Retained, RetainedOpening, RetainedWidths};
mod revisions;
pub use revisions::RevisionProver;
mod changes;
pub(crate) use changes::Changes;

// One proof consumes either its own packed input or an immutable
// proposal. Only the two-record producer carries a change tape.
pub(crate) enum TapeInputs<'a> {
    Packed(Vec<u64>, Option<Changes>),
    Revision(revisions::Checked<'a>),
}

impl TapeInputs<'_> {
    pub fn table(
        &mut self,
        tape: &Tape,
        layout: Layout,
        f: &Field,
    ) -> Result<(Table, usize), String> {
        match self {
            Self::Packed(compact, Some(change)) => {
                f.trace_table(change.rows(tape, layout, f, compact)?, 0)
            }
            Self::Packed(compact, None) => f.trace_table(tape.rows(layout, f, compact)?, 0),
            Self::Revision(checked) => {
                f.trace_table(tape.sweep(layout, f, |id| checked.word(id), |_, _| {}), 0)
            }
        }
    }

    pub fn open(
        self,
        tape: &Tape,
        layout: Layout,
        f: &Field,
        weights: impl Iterator<Item = Element>,
    ) -> Result<([Element; 5], usize), String> {
        match self {
            Self::Packed(compact, Some(change)) => change.open(tape, layout, f, &compact, weights),
            Self::Packed(compact, None) => tape.open(layout, f, &compact, weights),
            Self::Revision(checked) => {
                tape.reverse_with(layout, f, |id| checked.word(id), weights, &[])
            }
        }
    }

    pub fn storage(&self) -> (usize, Option<&Changes>) {
        match self {
            Self::Packed(words, changes) => (words.capacity() * size_of::<u64>(), changes.as_ref()),
            Self::Revision(_) => (0, None),
        }
    }
}

/// A first-use definition can be followed backwards on two checked
/// assignments even when a witness product must stay in the proof.
#[derive(Clone, Copy)]
pub(crate) struct Definition {
    pub inputs: [usize; 2],
    pub output: usize,
    pub product: bool,
}

impl Definition {
    fn product_cut(self, graph: &Plan) -> bool {
        self.product && self.inputs.iter().all(|&id| graph.wires[id].is_none())
    }
}

impl Plan {
    // All gate reads count, including early comparisons. Never treat
    // a constraint on a preexisting output as a fresh assignment.
    fn instructions(&self) -> impl Iterator<Item = (&Gate, Option<Definition>)> {
        let mut seen = vec![false; self.wires.len()];
        self.gates.iter().map(move |gate| {
            let definition = match *gate {
                Gate::Add([x, y, z]) | Gate::Mul([x, y, z])
                    if self.wires[z].is_none() && !seen[z] && z != x && z != y =>
                {
                    Some(Definition {
                        inputs: [x, y],
                        output: z,
                        product: matches!(gate, Gate::Mul(_)),
                    })
                }
                _ => None,
            };
            for &id in gate.reads() {
                seen[id] = true;
            }
            (gate, definition)
        })
    }

    pub(crate) fn definitions(&self) -> impl Iterator<Item = Definition> + '_ {
        self.instructions().filter_map(|(_, def)| def)
    }
}

pub(crate) fn boundary_fields(text: &str) -> Result<std::str::Split<'_, char>, String> {
    let mut fields = text.strip_suffix('\n').unwrap_or(text).split(' ');
    if fields.next() != Some("$boundary") {
        return Err("expected $boundary".into());
    }
    Ok(fields)
}

impl<'a> Tape<'a> {
    pub fn compile(graph: &'a Plan) -> Result<Self, String> {
        Self::compile_with(graph, |_, _| {})
    }

    fn compile_with(graph: &'a Plan, mut retire: impl FnMut(usize, usize)) -> Result<Self, String> {
        // CUT is temporary until we assign indices to private inputs.
        const CUT: u16 = NONE - 1;
        if graph.wires.len() > usize::from(CUT) || graph.gates.len() > usize::from(NONE) {
            return Err("tape index out of range".into());
        }
        let mut wires = vec![
            Wire {
                input: 0,
                first: NONE,
                slot: NONE
            };
            graph.wires.len()
        ];
        let mut last = vec![NONE; wires.len()];
        for (i, (e, definition)) in graph.instructions().enumerate() {
            if let Some(d) = definition {
                wires[d.output].input = if d.product_cut(graph) { CUT } else { NONE };
            }
            if e.row().is_some() {
                for &id in e.reads() {
                    wires[id].first = wires[id].first.min(i as u16);
                    last[id] = i as u16;
                }
            }
        }
        let n = graph.bits / 16;
        let mut literals = Vec::with_capacity(n * graph.wires.iter().flatten().count());
        let mut slots = 0;
        for (w, value) in wires.iter_mut().zip(&graph.wires) {
            if let Some(s) = value {
                w.input = (literals.len() / n) as u16;
                literals.extend(record::digits(s, n)?);
            } else if w.input != NONE && w.input != CUT {
                w.input = slots as u16;
                slots += 1;
            }
        }
        let supplied = slots;
        for w in &mut wires {
            if w.input == CUT {
                w.input = slots as u16;
                slots += 1;
            }
        }

        // Color closed intervals of active row uses. Release only after
        // assigning every operand, once even for repeated reads. The same
        // disjoint intervals allow the reverse sweep to reuse the slots.
        let mut peak = 0;
        let mut free = Vec::new();
        for (i, e) in graph.gates.iter().enumerate() {
            for (j, &id) in e.reads().iter().enumerate() {
                if wires[id].starts(i, e.reads(), j) {
                    wires[id].slot = free.pop().unwrap_or_else(|| {
                        peak += 1;
                        peak - 1
                    });
                }
            }
            for &id in e.reads() {
                if usize::from(last[id]) == i {
                    free.push(wires[id].slot);
                    retire(id, i);
                    last[id] = NONE;
                }
            }
        }
        Ok(Self {
            graph,
            wires,
            peak: usize::from(peak),
            supplied,
            slots,
            literals,
        })
    }

    /// Heap capacity of the compiled recipe, excluding compact values.
    pub fn bytes(&self) -> usize {
        self.wires.capacity() * size_of::<Wire>() + self.literals.capacity() * size_of::<u64>()
    }

    /// Number of private inputs transmitted by a compact opening.
    pub fn supplied(&self) -> usize {
        self.supplied
    }

    /// Number of private values retained across the field sweeps.
    pub fn slots(&self) -> usize {
        self.slots
    }

    pub fn live_slots(&self) -> usize {
        self.peak
    }

    pub fn gates(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.graph.gates.len()).filter(|&i| !self.affine(i))
    }

    fn generated(&self, id: usize) -> bool {
        self.graph.wires[id].is_none() && usize::from(self.wires[id].input) >= self.supplied
    }

    // A product may be reconstructed as an exact integer, while still
    // contributing its row and cutting the affine reverse pass.
    fn definition(&self, i: usize) -> bool {
        matches!(self.graph.gates[i], Gate::Add([_,_,z]) | Gate::Mul([_,_,z])
            if usize::from(self.wires[z].first) == i && self.generated(z))
    }

    fn affine(&self, i: usize) -> bool {
        matches!(self.graph.gates[i], Gate::Add([_,_,z]) | Gate::Mul([_,_,z])
            if usize::from(self.wires[z].first) == i && self.wires[z].input == NONE)
    }

    fn step(&self, layout: Layout, index: usize) -> Step<'a> {
        let gate = &self.graph.gates[index];
        let affine = self.affine(index);
        let row = match layout {
            Layout::Residual if affine => None,
            _ => gate.row(),
        };
        Step {
            index,
            gate,
            affine,
            row,
        }
    }

    /// Every occurrence absent from the table is an exact integer obligation.
    pub fn requires_exact(&self, layout: Layout, index: usize) -> bool {
        self.step(layout, index).row.is_none()
    }

    fn steps(&self, layout: Layout) -> impl DoubleEndedIterator<Item = Step<'a>> + '_ {
        // Filter before applying the layout. An affine definition still
        // needs a step even when its original ring row will be omitted.
        (0..self.graph.gates.len())
            .filter(|&i| self.graph.gates[i].row().is_some())
            .map(move |i| self.step(layout, i))
    }

    /// Select the same rows from the expanded record for direct checking.
    /// Repeated gates remain distinct occurrences, even if the first one
    /// defined an intermediate. A plan of solely affine definitions yields no rows.
    pub fn committed(&self, layout: Layout) -> impl DoubleEndedIterator<Item = Row> + '_ {
        self.steps(layout).filter_map(|step| step.row)
    }

    fn retained(&self, id: usize) -> bool {
        self.wires[id].input != NONE && self.graph.wires[id].is_none()
    }

    #[cfg(test)]
    pub(crate) fn private_inputs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        (0..self.wires.len())
            .filter(|&i| self.retained(i))
            .map(|i| (i, self.limbs(i).start))
    }

    // Private inputs and reconstructed product cuts with a ring use.
    // Reverse requests address these words by original declaration ID.
    #[cfg(test)]
    pub(crate) fn requested(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.wires.len()).filter(|&id| self.retained(id) && self.wires[id].first != NONE)
    }

    fn transmitted(&self, id: usize) -> bool {
        self.graph.wires[id].is_none() && !self.generated(id)
    }

    fn limbs(&self, id: usize) -> std::ops::Range<usize> {
        let n = self.graph.bits / 16;
        let start = usize::from(self.wires[id].input) * n;
        start..start + n
    }

    // Only a missing first-use destination can be written. Return its
    // bounded value to the caller, which owns the storage and lifetime.
    fn compact_step<'w, W: Into<record::Digits<'w>>>(
        &self,
        index: usize,
        at: impl Fn(usize) -> W,
    ) -> Result<Option<(usize, [u64; 32])>, String> {
        let gate = &self.graph.gates[index];
        if !self.definition(index) {
            record::check_gate(gate, at)?;
            return Ok(None);
        }
        let ids = gate.reads();
        let out = at(ids[0])
            .into()
            .arithmetic(matches!(gate, Gate::Mul(_)), at(ids[1]).into())
            .ok_or("overflow reconstructing wire")?;
        Ok(Some((ids[2], out)))
    }

    /// Every supplied word, including a value we could recompute, must
    /// pass exact checking before it can be elided.
    pub fn compact(&self, words: Vec<Vec<u64>>) -> Result<Vec<u64>, String> {
        if words.len() != self.wires.len()
            || words
                .iter()
                .any(|w| w.len() != self.graph.bits / 16 || w.iter().any(|&d| d >= RADIX))
        {
            return Err("invalid tape word count or width".into());
        }
        for (i, k) in self.graph.wires.iter().enumerate() {
            if k.is_some() && self.literals[self.limbs(i)] != words[i] {
                return Err(format!("wrong tape constant at wire {i}"));
            }
        }
        self.graph.check_words(&words, |_| true)?;
        let mut compact = vec![0; self.slots * (self.graph.bits / 16)];
        for (id, word) in words.into_iter().enumerate() {
            if self.retained(id) {
                compact[self.limbs(id)].copy_from_slice(&word);
            }
        }
        Ok(compact)
    }

    /// Preserve the retained decimal tokens from the original record, in
    /// declaration order. Full records permit redundant leading zeroes.
    pub fn encode_boundary(&self, line: &str) -> Result<String, String> {
        let mut text = String::from("$boundary");
        let mut id = 0;
        let words = self.graph.cells(line, |token, word| {
            if self.transmitted(id) {
                let digits = token.trim_start_matches('0');
                text.push(' ');
                text.push_str(if digits.is_empty() { "0" } else { digits });
            }
            id += 1;
            word
        })?;
        self.graph.check_words(&words, |_| true)?;
        Ok(text)
    }

    /// The plan supplies both the positions and the widths. Never trust a
    /// producer-supplied mask, address or length to choose what is checked.
    pub fn pending(self, text: &str) -> Result<Pending<'a>, String> {
        self.pending_fields(boundary_fields(text)?)
    }

    #[cfg(test)]
    pub fn decode_boundary(self, text: &str) -> Result<Boundary<'a>, String> {
        self.pending(text)?.validate(None)
    }

    /// Emit the expanded declaration order during validation. Discard
    /// the entire observation if a subsequent check fails.
    #[cfg(test)]
    pub fn decode_and_visit(
        self,
        text: &str,
        mut emit: impl FnMut(usize, &[u64]),
    ) -> Result<Self, String> {
        self.pending(text)?
            .validate(Some(&mut emit))
            .map(Boundary::into_recipe)
    }

    // Every parsed plan has a variable. Validate its first word before
    // reserving the full buffer. Reuse all literals from the tape.
    pub(crate) fn read_full(graph: &'a Plan, line: &str) -> Result<(Self, Vec<u64>), String> {
        let n = graph.bits / 16;
        let mut fields = record::value_fields(line)?.peekable();
        let mut word = [0; 32];
        record::parse_digits(fields.peek().ok_or("short record")?, &mut word[..n])?;
        let mut first = Some(&word[..n]);
        let tape = Self::compile(graph)?;
        let mut full = vec![0; graph.wires.len() * n];
        graph.visit_values(fields, |i, token| {
            let dst = &mut full[i * n..(i + 1) * n];
            if graph.wires[i].is_some() {
                dst.copy_from_slice(&tape.literals[tape.limbs(i)]);
            } else if let Some(word) = first.take() {
                dst.copy_from_slice(word);
            } else {
                record::parse_digits(token, dst)?;
            }
            Ok(())
        })?;
        Ok((tape, full))
    }

    pub(crate) fn pending_fields(
        self,
        fields: std::str::Split<'_, char>,
    ) -> Result<Pending<'a>, String> {
        let n = self.graph.bits / 16;
        let mut compact = Vec::new();
        self.visit_boundary(fields, |_, token| {
            let word = record::digits(token, n)?;
            if compact.is_empty() {
                compact.reserve_exact(self.supplied * n);
            }
            compact.extend(word);
            Ok(())
        })?;
        Pending::new(self, compact)
    }

    fn boundary_tokens<'input>(
        &self,
        text: &'input str,
        visit: impl FnMut(usize, &'input str) -> Result<(), String>,
    ) -> Result<(), String> {
        self.visit_boundary(boundary_fields(text)?, visit)
    }

    fn visit_boundary<'input>(
        &self,
        mut fields: std::str::Split<'input, char>,
        mut visit: impl FnMut(usize, &'input str) -> Result<(), String>,
    ) -> Result<(), String> {
        for id in (0..self.wires.len()).filter(|&i| self.transmitted(i)) {
            let token = fields.next().ok_or("short boundary")?;
            if token.len() > 1 && token.starts_with('0') {
                return Err("noncanonical boundary value".into());
            }
            visit(id, token)?;
        }
        if fields.next().is_some() {
            return Err("extra boundary values".into());
        }
        Ok(())
    }

    fn input<'b>(&'b self, id: usize, compact: &'b [u64]) -> &'b [u64] {
        let values = if self.graph.wires[id].is_some() {
            &self.literals
        } else {
            compact
        };
        &values[self.limbs(id)]
    }

    /// Project each boundary word at its first ring use. At the start of
    /// a replayed wire's interval it must be the destination, so both
    /// operands are already live, including ones loaded in the same row.
    /// This evaluates the checked computation only on the trace domain.
    pub fn rows<'b>(
        &'b self,
        layout: Layout,
        f: &'b Field,
        compact: &'b [u64],
    ) -> Result<impl Iterator<Item = [Element; 5]> + 'b, String> {
        self.forward(layout, f, compact, |_, _| {})
    }

    fn forward<'b>(
        &'b self,
        layout: Layout,
        f: &'b Field,
        compact: &'b [u64],
        observe: impl FnMut(&Step<'_>, &[Element]) + 'b,
    ) -> Result<impl Iterator<Item = [Element; 5]> + 'b, String> {
        if compact.len() != self.slots * (self.graph.bits / 16) {
            return Err("wrong tape input count".into());
        }
        Ok(self.sweep(layout, f, move |id| self.input(id, compact), observe))
    }

    // Both input representations are checked before this sweep. A
    // session reads its validated limbs at the original wire address.
    fn sweep<'b, 'w, W: Into<record::Digits<'w>>>(
        &'b self,
        layout: Layout,
        f: &'b Field,
        at: impl Fn(usize) -> W + 'b,
        mut observe: impl FnMut(&Step<'_>, &[Element]) + 'b,
    ) -> impl Iterator<Item = [Element; 5]> + 'b {
        let mut live = vec![ZERO; self.live_slots()];
        #[cfg(test)]
        let lifetime = pressure::hold(&live);
        let slot = |id: usize| usize::from(self.wires[id].slot);
        self.steps(layout).filter_map(move |step| {
            #[cfg(test)]
            let _ = &lifetime;
            let e = step.gate;
            for (j, &id) in e.reads().iter().enumerate() {
                let wire = self.wires[id];
                if !wire.starts(step.index, e.reads(), j) {
                    continue;
                }
                live[slot(id)] = if wire.input != NONE {
                    at(id).into().project(f)
                } else {
                    debug_assert!(step.affine);
                    let x = live[slot(e.reads()[0])];
                    let y = live[slot(e.reads()[1])];
                    if matches!(e, Gate::Mul(_)) {
                        f.mul(x, y)
                    } else {
                        f.add(x, y)
                    }
                };
            }
            observe(&step, &live);
            Some(f.gather(step.row?, |id| live[slot(id)]))
        })
    }

    /// Reverse active rows with their corresponding weights. First seed
    /// the three data columns, then transpose any affine definition here.
    /// At the first use in forward order no earlier row can contribute.
    /// Pair each remaining coefficient with its input and recycle the slot.
    pub fn open(
        &self,
        layout: Layout,
        f: &Field,
        compact: &[u64],
        weights: impl Iterator<Item = Element>,
    ) -> Result<([Element; 5], usize), String> {
        self.reverse(layout, f, compact, weights, &[])
    }

    fn reverse(
        &self,
        layout: Layout,
        f: &Field,
        compact: &[u64],
        weights: impl Iterator<Item = Element>,
        products: &[changes::Product],
    ) -> Result<([Element; 5], usize), String> {
        if compact.len() != self.slots * (self.graph.bits / 16) {
            return Err("wrong tape input count".into());
        }
        self.reverse_with(layout, f, |id| self.input(id, compact), weights, products)
    }

    fn reverse_with<'w, W: Into<record::Digits<'w>>>(
        &self,
        layout: Layout,
        f: &Field,
        at: impl Fn(usize) -> W,
        weights: impl Iterator<Item = Element>,
        products: &[changes::Product],
    ) -> Result<([Element; 5], usize), String> {
        self.pullback(layout, f, weights, products, |id, seed| {
            (seed != [ZERO; 3]).then(|| at(id).into().project(f))
        })
    }

    /// Retire each live private input exactly once at its first ring
    /// occurrence, even if several columns read it or its weight is zero.
    /// A returned value contracts its coefficient into the opening. With
    /// no values or product corrections, only the public offsets remain.
    fn pullback(
        &self,
        layout: Layout,
        f: &Field,
        weights: impl Iterator<Item = Element>,
        products: &[changes::Product],
        private: impl FnMut(usize, [Element; 3]) -> Option<Element>,
    ) -> Result<([Element; 5], usize), String> {
        self.pullback_with(layout, f, |_| true, weights, products, private)
    }

    fn pullback_with(
        &self,
        layout: Layout,
        f: &Field,
        eliminate: impl Fn(usize) -> bool,
        mut weights: impl Iterator<Item = Element>,
        mut products: &[changes::Product],
        mut private: impl FnMut(usize, [Element; 3]) -> Option<Element>,
    ) -> Result<([Element; 5], usize), String> {
        // Only product cuts can introduce private slopes into a seed.
        // Use the public tape shape, even if this trial has no corrections.
        let public_seeds = self.slots == self.supplied;
        let accumulate = |target: &mut [Element], seed: [Element; 3], scale| {
            if scale != ZERO {
                for (a, w) in target.iter_mut().zip(seed) {
                    if !public_seeds || w != ZERO {
                        *a = f.add(*a, f.mul(w, scale));
                    }
                }
            }
        };
        let mut adj = vec![[ZERO; 3]; self.peak];
        #[cfg(test)]
        let _lifetime = pressure::hold(&adj);
        let slot = |id: usize| usize::from(self.wires[id].slot);
        let mut out = [ZERO; 5];
        for mut step in self.steps(layout).rev() {
            let e = step.gate;
            // A declined affine candidate becomes an ordinary input and
            // consumes its own row at the original gate occurrence.
            if step.affine && !eliminate(e.reads()[2]) {
                step.affine = false;
                step.row = e.row();
            }
            if let Some(row) = step.row {
                let weight = weights.next().ok_or("missing tape row weight")?;
                out[3 + row.selector] = f.add(out[3 + row.selector], weight);
                for (j, wire) in row.data.into_iter().enumerate() {
                    if let Some(id) = wire {
                        let a = &mut adj[slot(id)][j];
                        *a = f.add(*a, weight);
                    }
                }
            }
            // A removed row still pulls back the weights of all its users.
            if step.affine {
                let (x, y, z) = (e.reads()[0], e.reads()[1], e.reads()[2]);
                let seed = std::mem::replace(&mut adj[slot(z)], [ZERO; 3]);
                if matches!(e, Gate::Mul(_)) {
                    let (x, k) = if self.graph.wires[y].is_some() {
                        (x, y)
                    } else {
                        (y, x)
                    };
                    let scale = f.project(&self.literals[self.limbs(k)]);
                    accumulate(&mut adj[slot(x)], seed, scale);
                } else {
                    for id in [x, y] {
                        for (a, w) in adj[slot(id)].iter_mut().zip(seed) {
                            *a = f.add(*a, w);
                        }
                    }
                }
            } else if let Some((p, rest)) =
                products.split_last().filter(|(p, _)| p.index == step.index)
            {
                products = rest;
                let Gate::Mul([x, y, z]) = *e else {
                    return Err("wrong product schedule".into());
                };
                let seed = std::mem::replace(&mut adj[slot(z)], [ZERO; 3]);
                accumulate(&mut out[..3], seed, p.offset);
                for (id, scale) in [x, y].into_iter().zip(p.scales) {
                    accumulate(&mut adj[slot(id)], seed, scale);
                }
            }
            for (j, &id) in e.reads().iter().enumerate() {
                let wire = self.wires[id];
                // Transposition has already consumed this destination.
                if !wire.starts(step.index, e.reads(), j) || (step.affine && id == e.reads()[2]) {
                    continue;
                }
                let seed = std::mem::replace(&mut adj[slot(id)], [ZERO; 3]);
                let value = if self.graph.wires[id].is_some() {
                    (seed != [ZERO; 3]).then(|| f.project(&self.literals[self.limbs(id)]))
                } else {
                    private(id, seed)
                };
                if let Some(x) = value {
                    accumulate(&mut out[..3], seed, x);
                }
            }
        }
        if weights.next().is_some() {
            return Err("unexpected extra tape row weight".into());
        }
        if !products.is_empty() {
            return Err("unused product endpoints".into());
        }
        Ok((out, adj.capacity() * 3))
    }

    // No assignment or two-endpoint corrections enter a public request.
    // Emissions are provisional until the weight count has been checked.
    #[cfg(test)]
    pub(crate) fn coefficients(
        &self,
        layout: Layout,
        f: &Field,
        weights: impl Iterator<Item = Element>,
        mut emit: impl FnMut(usize, [Element; 3]),
    ) -> Result<([Element; 5], usize), String> {
        self.pullback(layout, f, weights, &[], |i, seed| {
            emit(i, seed);
            None
        })
    }

    #[cfg(test)]
    pub(crate) fn colors(&self) -> impl Iterator<Item = u16> + '_ {
        self.wires.iter().map(|w| w.slot)
    }

    #[cfg(test)]
    fn expand(&self, compact: &[u64]) -> Result<Vec<Vec<u64>>, String> {
        Pending::new(Self::compile(self.graph)?, compact.to_vec())?
            .validate(None)
            .map(|b| b.materialize())
    }
}

#[cfg(all(test, feature = "bench"))]
#[path = "../bench/transport.rs"]
mod transport;

#[cfg(test)]
mod slot_tests;

#[cfg(test)]
mod tests {
    use super::*;

    fn check_laws(f: &Field, graph: &Plan, words: Vec<Vec<u64>>) {
        let tape = Tape::compile(graph).unwrap();
        let compact = tape.compact(words.clone()).unwrap();
        let sent = tape.supplied() * (graph.bits / 16);
        assert_eq!(tape.expand(&compact[..sent]).unwrap(), words);
        // For every bounded candidate, exact acceptance is equivalent
        // to matching all definitions and satisfying the residuals.
        for i in 0..=words.len() {
            let mut candidate = words.clone();
            if i < words.len() {
                if graph.wires[i].is_some() {
                    continue;
                }
                candidate[i][0] ^= 1;
            }
            let ok = |e| record::exact(e, &candidate);
            let direct = graph.gates.iter().all(ok);
            let replay = tape.compact(candidate).is_ok();
            assert_eq!(direct, replay);
        }

        // Pulling weights back to the boundary preserves all five linear
        // forms even when wire numbering, aliases or product cuts change.
        for layout in [Layout::Expanded, Layout::Residual] {
            let exact = graph
                .gates
                .iter()
                .enumerate()
                .filter(|(i, _)| tape.requires_exact(layout, *i))
                .count();
            assert_eq!(exact + tape.committed(layout).count(), graph.gates.len());
            let direct = tape
                .committed(layout)
                .map(|row| f.gather(row, |i| f.project(&words[i])));
            let rows: Vec<_> = direct.collect();
            assert!(tape
                .rows(layout, f, &compact)
                .unwrap()
                .eq(rows.iter().copied()));
            // Include zero weights. Omissions must not consume a weight,
            // even for selectors or shared wires with several users.
            for sparse in [true, false] {
                let seeds = (0..rows.len()).map(|i| {
                    if sparse && i % 2 == 1 {
                        ZERO
                    } else {
                        f.project(&[(i * i + 2) as u64])
                    }
                });
                let mut expected = [ZERO; 5];
                for (row, w) in rows.iter().zip(seeds.clone()) {
                    for (v, &x) in expected.iter_mut().zip(row) {
                        *v = f.add(*v, f.mul(w, x));
                    }
                }
                assert_eq!(
                    tape.open(layout, f, &compact, seeds.rev()).unwrap().0,
                    expected
                );
            }
        }
    }

    #[test]
    fn forward_replay_preserves_first_use_across_comparisons() {
        // No ring row reads wire 3. The earlier comparison on 4 makes
        // its later addition a constraint rather than a definition.
        let graph = Plan::parse(
            "NO-NAT-1 16\nv\nk 4\nv\nv\nv\nv\nv\n\
             lt 3 4\nadd 0 0 2\nmul 2 1 5\nle 2 5\nadd 5 1 4\nadd 4 4 6\neq 6 6\n",
        )
        .unwrap();
        let words = graph.words("$values 3 6 2 28 24 56").unwrap();
        let f = Field::select(&[0x4c; 32]).unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert!(tape.live_slots() <= 3);
        assert!(tape.rows(Layout::Residual, &f, &[]).is_err());
        let compact = tape.compact(words.clone()).unwrap();
        // Only the non-fresh addition and final equality constrain this
        // record after replay. Both rows depend on omitted definitions.
        let expected = [graph.gates[4], graph.gates[6]]
            .into_iter()
            .map(|g| f.trace_row(g, |i| f.project(&words[i])).unwrap());
        assert!(tape
            .rows(Layout::Residual, &f, &compact)
            .unwrap()
            .eq(expected));
        // A zero seed still retires every live private input exactly
        // once. Only 0 and the supplied destination 4 qualify here.
        for layout in [Layout::Expanded, Layout::Residual] {
            let weights = std::iter::repeat_n(ZERO, tape.committed(layout).count());
            let mut retired = Vec::new();
            let (bias, _) = tape
                .coefficients(layout, &f, weights, |id, seed| {
                    assert_eq!(seed, [ZERO; 3]);
                    retired.push(id);
                })
                .unwrap();
            assert_eq!(bias, [ZERO; 5]);
            retired.sort_unstable();
            assert_eq!(retired, [0, 4]);
        }
        check_laws(&f, &graph, words);
    }

    #[test]
    fn a_definition_removes_only_its_own_occurrence() {
        let graph = Plan::parse(
            "NO-NAT-1 16\nv\nk 4\nv\nv\nadd 0 1 2\nmul 2 1 3\nadd 0 1 2\nmul 2 1 3\neq 2 2\n",
        )
        .unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert!(tape
            .committed(Layout::Residual)
            .eq(graph.gates[2..].iter().filter_map(|g| g.row())));
        let f = Field::select(&[0x52; 32]).unwrap();
        let words = graph.words("$values 3 7 28").unwrap();
        let compact = tape.compact(words.clone()).unwrap();
        for n in [2, 4] {
            assert!(tape
                .open(Layout::Residual, &f, &compact, std::iter::repeat_n(ZERO, n))
                .is_err());
        }
        check_laws(&f, &graph, words);
    }

    #[test]
    fn a_chain_needs_only_adjacent_adjoint_slots() {
        let depth = 256;
        let mut source = "NO-NAT-1 16\nv\nk 1\nv\nadd 0 1 2\n".to_string();
        for i in 2..=depth {
            source.push_str(&format!("v\nadd {i} 1 {}\n", i + 1));
        }
        let graph = Plan::parse(&source).unwrap();
        let tape = Tape::compile(&graph).unwrap();
        let words = tape.expand(&[1]).unwrap();
        let full = words
            .iter()
            .map(|w| w.len() * size_of::<u64>())
            .sum::<usize>();
        let compact = tape.compact(words).unwrap();
        let f = Field::select(&[0x12; 32]).unwrap();
        let (out, cells) = tape
            .open(
                Layout::Expanded,
                &f,
                &compact,
                std::iter::repeat_n(f.project(&[1]), depth),
            )
            .unwrap();
        assert_eq!(out[2], f.project(&[(2..=depth as u64 + 1).sum()]));
        assert!(cells <= 3 * 3, "allocated {cells} adjoint elements");
        assert_eq!(
            tape.rows(Layout::Residual, &f, &compact).unwrap().count(),
            0
        );
        let (empty, _) = tape
            .open(Layout::Residual, &f, &compact, std::iter::empty())
            .unwrap();
        assert_eq!(empty, [ZERO; 5]);
        // Both openings use the same prefix products. The compact boundary
        // and its recipe must actually save space on a long, narrow chain.
        let retained =
            tape.bytes() + cells * size_of::<Element>() + compact.capacity() * size_of::<u64>();
        assert!(retained < full, "{retained} retained, {full} before replay");
    }

    #[test]
    fn boundary_commutes_with_wire_renaming() {
        // x, k, p=x+x, q=k*p, r=p*q, s=r+k, t=s+p.
        let f = Field::select(&[0x12; 32]).unwrap();
        for stride in 1..7 {
            for shift in 0..7 {
                let [x, k, p, q, r, s, t] = std::array::from_fn(|i| (i * stride + shift) % 7);
                let wires: String = (0..7)
                    .map(|i| if i == k { "k 5\n" } else { "v\n" })
                    .collect();
                let graph = Plan::parse(&format!(
                "NO-NAT-1 16\n{wires}le {x} {k}\nadd {x} {x} {p}\nmul {k} {p} {q}\nmul {p} {q} {r}\n\
                    add {r} {k} {s}\nadd {s} {p} {t}\nle {s} {t}\n"
                ))
                .unwrap();
                let tape = Tape::compile(&graph).unwrap();
                let mut expected = [x, r];
                expected.sort();
                assert!(
                    (0..7).filter(|&i| tape.retained(i)).eq(expected),
                    "stride {stride} shift {shift}"
                );
                assert!(tape.gates().eq([0, 3, 6]));
                let mut words = vec![vec![0]; 7];
                for (id, value) in [
                    (x, 3),
                    (k, 5),
                    (p, 6),
                    (q, 30),
                    (r, 180),
                    (s, 185),
                    (t, 191),
                ] {
                    words[id][0] = value;
                }
                let full = (0..7)
                    .filter(|&i| i != k)
                    .map(|i| words[i][0].to_string())
                    .collect::<Vec<_>>()
                    .join(" ");
                let text = tape.encode_boundary(&format!("$values {full}")).unwrap();
                assert_eq!(text, "$boundary 3");
                let decoded = Tape::compile(&graph)
                    .unwrap()
                    .decode_boundary(&text)
                    .unwrap();
                assert_eq!(decoded.materialize(), words);
                assert_eq!(
                    decoded.into_tape(None).1,
                    tape.compact(words.clone()).unwrap()
                );
                check_laws(&f, &graph, words);
            }
        }
    }

    #[test]
    fn only_retained_words_have_a_canonical_spelling() {
        let graph = Plan::parse("NO-NAT-1 16\nk 1\nv\nv\nadd 1 0 2\n").unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert_eq!(
            tape.encode_boundary("$values 000 1").unwrap(),
            "$boundary 0"
        );
        assert!(tape.encode_boundary("$values 0 2").is_err());
        assert_eq!(
            Tape::compile(&graph)
                .unwrap()
                .decode_boundary("$boundary 0\n")
                .unwrap()
                .materialize(),
            graph.words("$values 0 1").unwrap()
        );
        for bad in [
            "$values 0",
            "$boundary",
            "$boundary  0",
            "$boundary 00",
            "$boundary 0 1",
            "$boundary +1",
            "$boundary 0\r\n",
            "$boundary 0\n\n",
            "$boundary 65536",
            "$boundary 65535",
        ] {
            assert!(
                Tape::compile(&graph).unwrap().decode_boundary(bad).is_err(),
                "{bad:?}"
            );
        }
        // The public plan alone determines this record.
        let graph = Plan::parse("NO-NAT-1 16\nk 1\nv\nadd 0 0 1\n").unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert_eq!(tape.encode_boundary("$values 2").unwrap(), "$boundary");
        assert_eq!(
            tape.decode_boundary("$boundary").unwrap().materialize(),
            graph.words("$values 2").unwrap()
        );
    }

    #[test]
    fn shared_subexpressions_repeated_operands_and_public_bias() {
        // p = x+x, q = 5p, r = p*5, s = q+r, t = s+5.
        let graph = Plan::parse(
            "NO-NAT-1 16\nk 5\nv\nv\nv\nv\nv\nv\nadd 1 1 2\nmul 0 2 3\nmul 2 0 4\nadd 3 4 5\nadd 5 0 6\n",
        )
        .unwrap();
        let tape = Tape::compile(&graph).unwrap();
        let mut words = graph.words("$values 3 6 30 30 60 65").unwrap();
        let compact = tape.compact(words.clone()).unwrap();
        assert_eq!(compact, [3]);
        assert_eq!(tape.expand(&compact).unwrap(), words);

        let f = Field::select(&[0x12; 32]).unwrap();
        check_laws(&f, &graph, words.clone());
        words[0][0] += 1;
        assert!(tape.compact(words).is_err());
    }

    #[test]
    fn preserve_inputs_products_and_second_definitions() {
        let graph = Plan::parse(
            "NO-NAT-1 16\nv\nv\nv\nk 5\nv\nv\nv\nv\nv\n\
             add 1 2 0\neq 4 4\nadd 1 2 4\nadd 1 2 3\nadd 1 1 5\n\
             add 2 2 5\nmul 1 2 6\nadd 7 1 7\nadd 1 6 8\n",
        )
        .unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert!((0..graph.wires.len())
            .filter(|&i| tape.retained(i))
            .eq([1, 2, 4, 6, 7]));
        assert!(tape.gates().eq([1, 2, 3, 5, 6, 7]));
        let words = graph.words("$values 5 2 3 5 4 6 0 8").unwrap();
        assert!(!record::exact(&graph.gates[5], &words));
        assert!(tape.compact(words).is_err());
        assert!(tape.expand(&[2, 3, 5, 0]).is_err());
    }

    #[test]
    fn retained_and_replayed_words_must_fit_the_original_width() {
        let f = Field::select(&[0x12; 32]).unwrap();
        for n in 1..=32 {
            let graph = Plan::parse(&format!(
                "NO-NAT-1 {}\nv\nk 1\nv\nk 2\nv\nadd 0 1 2\nmul 2 3 4\n",
                n * 16
            ))
            .unwrap();
            let tape = Tape::compile(&graph).unwrap();
            let mut input = vec![RADIX - 1; n];
            assert!(tape.expand(&input).is_err()); // adding one overflows
            input[n - 1] >>= 1;
            assert!(tape.expand(&input).is_err()); // scaling overflows
            input[0] -= 1;
            let words = tape.expand(&input).unwrap();
            assert!(graph.gates.iter().all(|e| record::exact(e, &words)));
            check_laws(&f, &graph, words);
            input[0] = RADIX;
            assert!(tape.expand(&input).is_err());
            assert!(tape.expand(&[]).is_err());
        }
    }
}
