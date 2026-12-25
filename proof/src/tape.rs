//! Affine regions of a bounded record. First-use definitions commute
//! with wire renaming. A full assignment is accepted iff it matches the
//! replay of its boundary and satisfies the remaining constraints.
//! Pulling row weights back to that boundary preserves all five openings.
use crate::record::{
    self,
    variable::{Element, Field, ZERO},
    Graph, RADIX,
};

// Graph::parse bounds both address spaces. Keep the three indices per
// wire together, with no per-wire heap allocation or list of residuals.
const NONE: u16 = u16::MAX;

#[derive(Clone, Copy)]
struct Wire {
    // Index in the corresponding literal or variable buffer. NONE means
    // this value is replayed from its definition.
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
    graph: &'a Graph,
    wires: Vec<Wire>,
    literals: Vec<u64>,
    slots: usize,
    peak: usize,
}

/// The integer commitment reads the expanded record. The forward and
/// reverse sweeps can consume the same checked inputs without repacking it.
pub struct Boundary {
    pub words: Vec<Vec<u64>>,
    pub compact: Vec<u64>,
}

impl<'a> Tape<'a> {
    pub fn compile(graph: &'a Graph) -> Result<Self, String> {
        // Reserve NONE as a sentinel. Both checks follow from Graph::parse,
        // but keep the conversions safe if the plan limits change.
        if graph.wires.len() > usize::from(NONE) || graph.events.len() > usize::from(NONE) {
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
        let mut seen = vec![false; wires.len()];
        for (i, e) in graph.events.iter().enumerate() {
            let ring = matches!(e.op.as_str(), "add" | "mul" | "eq");
            // A slack plus a constant can determine a query input. Only
            // dependencies matter, including reads by earlier comparisons.
            match (e.op.as_str(), e.ids.as_slice()) {
                (op @ ("add" | "mul"), &[x, y, z])
                    if graph.wires[z].is_none()
                        && !seen[z]
                        && z != x
                        && z != y
                        && (op == "add"
                            || graph.wires[x].is_some()
                            || graph.wires[y].is_some()) =>
                {
                    wires[z].input = NONE
                }
                _ => (),
            }
            for &id in &e.ids {
                seen[id] = true;
                if ring {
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
            } else if w.input != NONE {
                w.input = slots as u16;
                slots += 1;
            }
        }

        // Color closed intervals of active row uses. Release only after
        // assigning every operand, once even for repeated reads. The same
        // disjoint intervals allow the reverse sweep to reuse the slots.
        let mut peak = 0;
        let mut free = Vec::new();
        for (i, e) in graph.events.iter().enumerate() {
            for (j, &id) in e.ids.iter().enumerate() {
                if wires[id].starts(i, &e.ids, j) {
                    wires[id].slot = free.pop().unwrap_or_else(|| {
                        peak += 1;
                        peak - 1
                    });
                }
            }
            for &id in &e.ids {
                if usize::from(last[id]) == i {
                    free.push(wires[id].slot);
                    last[id] = NONE;
                }
            }
        }
        Ok(Self {
            graph,
            wires,
            peak: usize::from(peak),
            slots,
            literals,
        })
    }

    /// Heap capacity of the compiled recipe, excluding compact values.
    pub fn bytes(&self) -> usize {
        self.wires.capacity() * size_of::<Wire>() + self.literals.capacity() * size_of::<u64>()
    }

    pub fn slots(&self) -> usize {
        self.slots
    }

    pub fn live_slots(&self) -> usize {
        self.peak
    }

    pub fn gates(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.graph.events.len()).filter(|&i| !self.definition(i))
    }

    fn definition(&self, i: usize) -> bool {
        matches!(self.graph.events[i].ids.as_slice(), &[_, _, z]
            if usize::from(self.wires[z].first) == i && self.wires[z].input == NONE)
    }

    fn retained(&self, id: usize) -> bool {
        self.wires[id].input != NONE && self.graph.wires[id].is_none()
    }

    fn limbs(&self, id: usize) -> std::ops::Range<usize> {
        let n = self.graph.bits / 16;
        let start = usize::from(self.wires[id].input) * n;
        start..start + n
    }

    /// Check supplied destinations in place. Only expansion creates empty
    /// slots, and only for definitions whose inputs are already available.
    fn check_or_fill(&self, words: &mut [Vec<u64>]) -> Result<(), String> {
        for (i, e) in self.graph.events.iter().enumerate() {
            if self.definition(i) && words[e.ids[2]].is_empty() {
                let out = record::arithmetic(e.op == "mul", &words[e.ids[0]], &words[e.ids[1]])
                    .ok_or("overflow reconstructing wire")?;
                words[e.ids[2]] = out[..self.graph.bits / 16].to_vec();
            } else if !record::exact(e, words) {
                return Err(format!("incorrect {} at {:?}", e.op, e.ids));
            }
        }
        Ok(())
    }

    /// Every supplied word, including a value we could recompute, must
    /// pass exact checking before it can be elided.
    pub fn compact(&self, mut words: Vec<Vec<u64>>) -> Result<Vec<u64>, String> {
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
        self.check_or_fill(&mut words)?;
        let mut compact = Vec::with_capacity(self.slots * (self.graph.bits / 16));
        for (id, word) in words.into_iter().enumerate() {
            if self.retained(id) {
                compact.extend(word);
            }
        }
        Ok(compact)
    }

    /// Preserve the retained decimal tokens from the original record, in
    /// declaration order. Full records permit redundant leading zeroes.
    pub fn encode_boundary(&self, line: &str) -> Result<String, String> {
        let mut text = String::from("$boundary");
        let mut id = 0;
        let mut words = self.graph.cells(line, |token, word| {
            if self.retained(id) {
                let digits = token.trim_start_matches('0');
                text.push(' ');
                text.push_str(if digits.is_empty() { "0" } else { digits });
            }
            id += 1;
            word
        })?;
        self.check_or_fill(&mut words)?;
        Ok(text)
    }

    /// The plan supplies both the positions and the widths. Never trust a
    /// producer-supplied mask, address or length to choose what is checked.
    pub fn decode_boundary(&self, text: &str) -> Result<Boundary, String> {
        let mut fields = text.strip_suffix('\n').unwrap_or(text).split(' ');
        if fields.next() != Some("$boundary") {
            return Err("expected $boundary".into());
        }
        let n = self.graph.bits / 16;
        let mut compact = Vec::with_capacity(self.slots * n);
        for _ in 0..self.slots {
            let token = fields.next().ok_or("short boundary")?;
            if token.len() > 1 && token.starts_with('0') {
                return Err("noncanonical boundary value".into());
            }
            compact.extend(record::digits(token, n)?);
        }
        if fields.next().is_some() {
            return Err("extra boundary values".into());
        }
        Ok(Boundary {
            words: self.expand(&compact)?,
            compact,
        })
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
        f: &'b Field,
        compact: &'b [u64],
    ) -> Result<impl Iterator<Item = [Element; 5]> + 'b, String> {
        if compact.len() != self.slots * (self.graph.bits / 16) {
            return Err("wrong tape input count".into());
        }
        let mut live = vec![ZERO; self.live_slots()];
        let slot = |id: usize| usize::from(self.wires[id].slot);
        Ok(self
            .graph
            .events
            .iter()
            .enumerate()
            .filter_map(move |(i, e)| {
                for (j, &id) in e.ids.iter().enumerate() {
                    let wire = self.wires[id];
                    if !wire.starts(i, &e.ids, j) {
                        continue;
                    }
                    live[slot(id)] = if wire.input != NONE {
                        f.project(self.input(id, compact))
                    } else {
                        debug_assert!(self.definition(i));
                        let x = live[slot(e.ids[0])];
                        let y = live[slot(e.ids[1])];
                        if e.op == "mul" {
                            f.mul(x, y)
                        } else {
                            f.add(x, y)
                        }
                    };
                }
                f.trace_row(&e.op, &e.ids, |id| live[slot(id)])
            }))
    }

    /// Reverse active rows with their corresponding weights. First seed
    /// the three data columns, then transpose any affine definition here.
    /// At the first use in forward order no earlier row can contribute.
    /// Pair each remaining coefficient with its input and recycle the slot.
    pub fn open(
        &self,
        f: &Field,
        compact: &[u64],
        mut weights: impl Iterator<Item = Element>,
    ) -> Result<([Element; 5], usize), String> {
        if compact.len() != self.slots * (self.graph.bits / 16) {
            return Err("wrong tape input count".into());
        }
        let mut adj = vec![[ZERO; 3]; self.peak];
        let slot = |id: usize| usize::from(self.wires[id].slot);
        let mut out = [ZERO; 5];
        for (i, e) in self.graph.events.iter().enumerate().rev() {
            let (row, selector) = match (e.op.as_str(), e.ids.as_slice()) {
                ("add", &[x, y, z]) => ([Some(x), Some(y), Some(z)], 3),
                ("mul", &[x, y, z]) => ([Some(x), Some(y), Some(z)], 4),
                ("eq", &[x, y]) => ([Some(x), None, Some(y)], 3),
                ("lt" | "le" | "ne", _) => continue,
                _ => return Err("invalid tape row".into()),
            };
            let weight = weights.next().ok_or("missing tape row weight")?;
            out[selector] = f.add(out[selector], weight);
            for (j, wire) in row.into_iter().enumerate() {
                if let Some(id) = wire {
                    let a = &mut adj[slot(id)][j];
                    *a = f.add(*a, weight);
                }
            }
            if self.definition(i) {
                let (x, y, z) = (e.ids[0], e.ids[1], e.ids[2]);
                let seed = std::mem::replace(&mut adj[slot(z)], [ZERO; 3]);
                if e.op == "mul" {
                    let (x, k) = if self.graph.wires[y].is_some() {
                        (x, y)
                    } else {
                        (y, x)
                    };
                    let scale = f.project(&self.literals[self.limbs(k)]);
                    for (a, w) in adj[slot(x)].iter_mut().zip(seed) {
                        *a = f.add(*a, f.mul(w, scale));
                    }
                } else {
                    for id in [x, y] {
                        for (a, w) in adj[slot(id)].iter_mut().zip(seed) {
                            *a = f.add(*a, w);
                        }
                    }
                }
            }
            for &id in &e.ids {
                if usize::from(self.wires[id].first) != i || adj[slot(id)] == [ZERO; 3] {
                    continue;
                }
                let x = f.project(self.input(id, compact));
                let seed = std::mem::replace(&mut adj[slot(id)], [ZERO; 3]);
                for (v, a) in out.iter_mut().zip(seed) {
                    *v = f.add(*v, f.mul(a, x));
                }
            }
        }
        if weights.next().is_some() {
            return Err("unexpected extra tape row weight".into());
        }
        Ok((out, adj.capacity() * 3))
    }

    fn expand(&self, compact: &[u64]) -> Result<Vec<Vec<u64>>, String> {
        let n = self.graph.bits / 16;
        if compact.len() != self.slots * n || compact.iter().any(|&d| d >= RADIX) {
            return Err("invalid compact values".into());
        }
        let mut words = vec![Vec::new(); self.wires.len()];
        for (id, w) in self.wires.iter().enumerate() {
            if w.input != NONE {
                words[id] = self.input(id, compact).to_vec();
            }
        }
        self.check_or_fill(&mut words)?;
        Ok(words)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_laws(f: &Field, graph: &Graph, words: Vec<Vec<u64>>) {
        let tape = Tape::compile(graph).unwrap();
        let compact = tape.compact(words.clone()).unwrap();
        assert_eq!(tape.expand(&compact).unwrap(), words);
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
            let direct = graph.events.iter().all(ok);
            let replay = tape.compact(candidate).is_ok();
            assert_eq!(direct, replay);
        }

        // Pulling weights back to the boundary preserves all five linear
        // forms even when wire numbering, aliases or product cuts change.
        let events = graph
            .events
            .iter()
            .map(|e| (e.op.as_str(), e.ids.as_slice()));
        let (table, n) = f.trace_rows(events, |i| f.project(&words[i]), 0).unwrap();
        // Gathering from the compact boundary agrees row for row with
        // projecting the full record, even across cuts and skipped events.
        let expected_rows = (0..n).map(|i| std::array::from_fn(|j| table[j][i]));
        assert!(tape.rows(f, &compact).unwrap().eq(expected_rows));
        let weights = (0..n).map(|i| f.project(&[(i * i + 2) as u64]));
        let expected = table.map(|col| {
            col.into_iter()
                .zip(weights.clone())
                .fold(ZERO, |sum, (v, w)| f.add(sum, f.mul(v, w)))
        });
        assert_eq!(tape.open(f, &compact, weights.rev()).unwrap().0, expected);
    }

    #[test]
    fn forward_replay_preserves_first_use_across_comparisons() {
        // No ring row reads wire 3. The earlier comparison on 4 makes
        // its later addition a constraint rather than a definition.
        let graph = Graph::parse(
            "NO-NAT-1 16\nv\nk 4\nv\nv\nv\nv\nv\n\
             lt 3 4\nadd 0 0 2\nmul 2 1 5\nle 2 5\nadd 5 1 4\nadd 4 4 6\neq 6 6\n"
                .into(),
        )
        .unwrap();
        let words = graph.words("$values 3 6 2 28 24 56").unwrap();
        let f = Field::select(&[0x4c; 32]).unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert!(tape.live_slots() <= 3);
        assert!(tape.rows(&f, &[]).is_err());
        check_laws(&f, &graph, words);
    }

    #[test]
    fn a_chain_needs_only_adjacent_adjoint_slots() {
        let depth = 256;
        let mut source = "NO-NAT-1 16\nv\nk 1\nv\nadd 0 1 2\n".to_string();
        for i in 2..=depth {
            source.push_str(&format!("v\nadd {i} 1 {}\n", i + 1));
        }
        let graph = Graph::parse(source).unwrap();
        let tape = Tape::compile(&graph).unwrap();
        let words = tape.expand(&[1]).unwrap();
        let full = words
            .iter()
            .map(|w| w.len() * size_of::<u64>())
            .sum::<usize>();
        let compact = tape.compact(words).unwrap();
        let f = Field::select(&[0x12; 32]).unwrap();
        let (out, cells) = tape
            .open(&f, &compact, std::iter::repeat_n(f.project(&[1]), depth))
            .unwrap();
        assert_eq!(out[2], f.project(&[(2..=depth as u64 + 1).sum()]));
        assert!(cells <= 3 * 3, "allocated {cells} adjoint elements");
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
                let graph = Graph::parse(format!(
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
                let [a, b] = expected.map(|i| words[i][0]);
                assert_eq!(text, format!("$boundary {a} {b}"));
                let decoded = tape.decode_boundary(&text).unwrap();
                assert_eq!(decoded.words, words);
                assert_eq!(decoded.compact, tape.compact(words.clone()).unwrap());
                check_laws(&f, &graph, words);
            }
        }
    }

    #[test]
    fn only_retained_words_have_a_canonical_spelling() {
        let graph = Graph::parse("NO-NAT-1 16\nk 1\nv\nv\nadd 1 0 2\n".into()).unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert_eq!(
            tape.encode_boundary("$values 000 1").unwrap(),
            "$boundary 0"
        );
        assert!(tape.encode_boundary("$values 0 2").is_err());
        assert_eq!(
            tape.decode_boundary("$boundary 0\n").unwrap().words,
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
            assert!(tape.decode_boundary(bad).is_err(), "{bad:?}");
        }
        // The public plan alone determines this record.
        let graph = Graph::parse("NO-NAT-1 16\nk 1\nv\nadd 0 0 1\n".into()).unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert_eq!(tape.encode_boundary("$values 2").unwrap(), "$boundary");
        assert_eq!(
            tape.decode_boundary("$boundary").unwrap().words,
            graph.words("$values 2").unwrap()
        );
    }

    #[test]
    fn shared_subexpressions_repeated_operands_and_public_bias() {
        // p = x+x, q = 5p, r = p*5, s = q+r, t = s+5.
        let graph = Graph::parse(
            "NO-NAT-1 16\nk 5\nv\nv\nv\nv\nv\nv\nadd 1 1 2\nmul 0 2 3\nmul 2 0 4\nadd 3 4 5\nadd 5 0 6\n"
                .into(),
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
        let graph = Graph::parse(
            "NO-NAT-1 16\nv\nv\nv\nk 5\nv\nv\nv\nv\nv\n\
             add 1 2 0\neq 4 4\nadd 1 2 4\nadd 1 2 3\nadd 1 1 5\n\
             add 2 2 5\nmul 1 2 6\nadd 7 1 7\nadd 1 6 8\n"
                .into(),
        )
        .unwrap();
        let tape = Tape::compile(&graph).unwrap();
        assert!((0..graph.wires.len())
            .filter(|&i| tape.retained(i))
            .eq([1, 2, 4, 6, 7]));
        assert!(tape.gates().eq([1, 2, 3, 5, 6, 7]));
        let words = graph.words("$values 5 2 3 5 4 6 0 8").unwrap();
        assert!(!record::exact(&graph.events[5], &words));
        assert!(tape.compact(words).is_err());
        assert!(tape.expand(&[2, 3, 5, 6, 0]).is_err());
    }

    #[test]
    fn retained_and_replayed_words_must_fit_the_original_width() {
        let f = Field::select(&[0x12; 32]).unwrap();
        for n in 1..=32 {
            let graph = Graph::parse(format!(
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
            assert!(graph.events.iter().all(|e| record::exact(e, &words)));
            check_laws(&f, &graph, words);
            input[0] = RADIX;
            assert!(tape.expand(&input).is_err());
            assert!(tape.expand(&[]).is_err());
        }
    }
}
