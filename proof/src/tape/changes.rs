//! The reference assignment contributes only to openings. Neither its
//! root nor any of its prior field evaluations enter the new transcript.
use super::{Element, Field, Layout, Tape};

pub(super) struct Product {
    pub index: usize,
    pub old_y: Element,
    pub new_x: Element,
}

pub(crate) struct Changes {
    previous: Vec<u64>,
    products: Vec<Product>,
}

impl Changes {
    pub fn new(previous: Vec<u64>) -> Self {
        Self {
            previous,
            products: Vec::new(),
        }
    }

    /// Replay both records in the current field. Save one pair of slopes
    /// per fresh nonlinear cut, retaining every committed product row.
    pub fn rows<'a>(
        &'a mut self,
        tape: &'a Tape,
        layout: Layout,
        f: &'a Field,
        current: &'a [u64],
    ) -> Result<impl Iterator<Item = [Element; 5]> + 'a, String> {
        let prior = tape.rows(Layout::Expanded, f, &self.previous)?;
        let now = tape.rows(Layout::Expanded, f, current)?;
        let products = &mut self.products;
        let ring = tape
            .graph
            .instructions()
            .enumerate()
            .filter(|(_, (g, _))| g.row().is_some());
        Ok(ring
            .zip(prior.zip(now))
            .filter_map(move |((i, (_, definition)), (old, new))| {
                // Fresh sums and public products already belong to the affine
                // tape. An earlier comparison also counts as a use.
                if definition.is_some() && !tape.definition(i) {
                    products.push(Product {
                        index: i,
                        old_y: old[1],
                        new_x: new[0],
                    });
                }
                tape.step(layout, i).row.map(|_| new)
            }))
    }

    pub fn count(&self) -> usize {
        self.products.len()
    }

    pub fn bytes(&self) -> usize {
        self.previous.capacity() * size_of::<u64>()
            + self.products.capacity() * size_of::<Product>()
    }

    /// Both passes use the new table's outside point and domain. Selectors
    /// are public and unchanged. Only the three data columns need a delta.
    pub fn open<I: Iterator<Item = Element>>(
        self,
        tape: &Tape,
        layout: Layout,
        f: &Field,
        current: &[u64],
        seeds: impl Fn() -> I,
    ) -> Result<([Element; 5], usize), String> {
        let (mut base, cells) = tape.open(layout, f, &self.previous, seeds())?;
        let (change, _) = tape.reverse(layout, f, seeds(), &self.products, |i| {
            f.sub(
                f.project(tape.input(i, current)),
                f.project(tape.input(i, &self.previous)),
            )
        })?;
        for (value, delta) in base[..3].iter_mut().zip(change) {
            *value = f.add(*value, delta);
        }
        Ok((base, cells))
    }
}
