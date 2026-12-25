//! The previous assignment affects only the affine form used to open a
//! changed product. All values are projected in the current field.
use super::{Element, Field, Gate, Layout, Tape, NONE, ZERO};

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(super) struct Product {
    pub index: usize,
    pub scales: [Element; 2],
    pub offset: Element,
}

#[cfg(test)]
#[derive(Debug, Default, PartialEq)]
pub(super) struct Trace {
    pub writes: Vec<(usize, usize, Element)>,
    pub live: Vec<(usize, Vec<Element>)>,
}

pub(crate) struct Changes {
    previous: Vec<u64>,
    products: Vec<Product>,
    forward: usize,
    #[cfg(test)]
    pub(super) trace: Option<Trace>,
}

impl Changes {
    pub fn new(previous: Vec<u64>) -> Self {
        Self {
            previous,
            products: Vec::new(),
            forward: 0,
            #[cfg(test)]
            trace: None,
        }
    }

    /// Reuse the current trace. Old inputs and product outputs are already
    /// in the checked compact record. Only affine intermediates need live
    /// storage, and only when some product differs.
    pub fn rows<'a>(
        &'a mut self,
        tape: &'a Tape,
        layout: Layout,
        f: &'a Field,
        current: &'a [u64],
    ) -> Result<impl Iterator<Item = [Element; 5]> + 'a, String> {
        let previous = std::mem::take(&mut self.previous);
        let width = tape.graph.bits / 16;
        if previous.len() != tape.slots * width || previous.len() != current.len() {
            return Err("wrong tape input count".into());
        }
        // Fresh product slots follow the supplied words. Count changed
        // integers first, even if some will project to the same value.
        let start = tape.supplied * width;
        let mut remaining = previous[start..]
            .chunks_exact(width)
            .zip(current[start..].chunks_exact(width))
            .filter(|(a, b)| a != b)
            .count();
        let mut live = Vec::new();
        let slot = |id: usize| usize::from(tape.wires[id].slot);
        tape.forward(layout, f, current, move |step, now| {
            // Current values remain observable after old scratch stops,
            // including at affine definitions omitted from the table.
            #[cfg(test)]
            if let Some(trace) = &mut self.trace {
                let reads = step.gate.reads().iter().map(|&i| now[slot(i)]).collect();
                trace.live.push((step.index, reads));
            }
            if remaining == 0 || !tape.definition(step.index) {
                return;
            }
            let (Gate::Add([x, y, z]) | Gate::Mul([x, y, z])) = *step.gate else {
                unreachable!()
            };
            let new = |id| now[slot(id)];
            let old = |id: usize| {
                if tape.wires[id].input == NONE {
                    return live[slot(id)];
                }
                let value = tape.input(id, &previous);
                if value == tape.input(id, current) {
                    new(id)
                } else {
                    f.project(value)
                }
            };
            if step.affine {
                let (a, b) = (old(x), old(y));
                let value = if (a, b) == (new(x), new(y)) {
                    new(z)
                } else if matches!(step.gate, Gate::Mul(_)) {
                    f.mul(a, b)
                } else {
                    f.add(a, b)
                };
                if live.is_empty() {
                    live.resize(tape.live_slots(), ZERO);
                    self.forward = live.capacity();
                }
                live[slot(z)] = value;
                #[cfg(test)]
                if let Some(trace) = &mut self.trace {
                    trace.writes.push((step.index, slot(z), live[slot(z)]));
                }
            } else if tape.input(z, &previous) != tape.input(z, current) {
                remaining -= 1;
                let before = f.project(tape.input(z, &previous));
                if before != new(z) {
                    // Delta(x*y) = old_y*dx + new_x*dy. A zero change
                    // needs no slope. Move the old terms to the offset:
                    // z' = (z - a*x - b*y) + a*x' + b*y'.
                    let (u, v) = (old(x), old(y));
                    let a = if u == new(x) { ZERO } else { v };
                    let b = if v == new(y) { ZERO } else { new(x) };
                    self.products.push(Product {
                        index: step.index,
                        scales: [a, b],
                        offset: f.sub(f.sub(before, f.mul(a, u)), f.mul(b, v)),
                    });
                }
            }
        })
    }

    #[cfg(test)]
    pub(super) fn notes(&self) -> &[Product] {
        &self.products
    }

    pub fn count(&self) -> usize {
        self.products.len()
    }

    pub fn bytes(&self) -> usize {
        self.products.capacity() * size_of::<Product>()
    }

    pub fn forward_elements(&self) -> usize {
        self.forward
    }

    pub fn open(
        self,
        tape: &Tape,
        layout: Layout,
        f: &Field,
        current: &[u64],
        weights: impl Iterator<Item = Element>,
    ) -> Result<([Element; 5], usize), String> {
        tape.reverse(layout, f, current, weights, &self.products)
    }
}
