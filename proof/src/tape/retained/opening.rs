//! Reverse requests for the retained payload, without reconstruction.
use super::Retained;
use crate::{
    field::{Element, Field, ZERO},
    Layout,
};
use std::ops::Range;

struct Word {
    id: u16,
    bytes: u8,
    coefficients: [Element; 3],
}

/// Three linear requests and the five public offsets in one selected field.
/// This is arithmetic on disclosed data. It authenticates no value and
/// does not check the remaining integer equations.
pub struct RetainedOpening<'f> {
    field: &'f Field,
    words: Box<[Word]>,
    length: usize,
    bias: [Element; 5],
}

impl Retained<'_> {
    /// Original gate indices in the exact order that consumes weights.
    /// Comparisons without a ring row are still exact obligations.
    pub fn ring_rows(&self) -> impl Iterator<Item = usize> + '_ {
        self.residual_gates()
            .filter(|&i| self.tape.graph.gates[i].row().is_some())
    }

    /// Use one weight in this field per [Self::ring_rows] entry in
    /// forward order. No assignment participates in deriving the request.
    pub fn opening<'f>(
        &self,
        field: &'f Field,
        weights: &[Element],
    ) -> Result<RetainedOpening<'f>, String> {
        // Compile the scatter once. A byte offset alone cannot distinguish
        // consecutive zero-width slots. Plan parsing limits IDs to 4095.
        let mut rank = vec![u16::MAX; self.lengths.len()];
        let mut length = 0;
        let mut words: Vec<_> = self
            .coordinates()
            .enumerate()
            .map(|(index, (id, bytes))| {
                rank[id] = index as u16;
                length += bytes;
                Word {
                    id: id as u16,
                    bytes: bytes as u8,
                    coefficients: [ZERO; 3],
                }
            })
            .collect();
        let (bias, _) = self.tape.pullback_with(
            Layout::Residual,
            field,
            |id| self.lengths[id].is_none(),
            weights.iter().rev().copied(),
            &[],
            |id, coefficients| {
                words[usize::from(rank[id])].coefficients = coefficients;
                None
            },
        )?;
        Ok(RetainedOpening {
            field,
            words: words.into_boxed_slice(),
            length,
            bias,
        })
    }
}

impl RetainedOpening<'_> {
    /// Add the three replies to the first three entries to obtain all
    /// five columns. The last two entries are the selector sums.
    pub fn bias(&self) -> [Element; 5] {
        self.bias
    }

    /// (Original wire ID, byte range in the headerless payload, X/Y/Z
    /// coefficients). Byte j relative to a range's start has weight
    /// 256^j times the corresponding word coefficient in this field.
    pub fn requests(&self) -> impl Iterator<Item = (usize, Range<usize>, [Element; 3])> + '_ {
        let mut end = 0;
        self.words.iter().map(move |term| {
            let start = end;
            end += usize::from(term.bytes);
            (usize::from(term.id), start..end, term.coefficients)
        })
    }

    /// One X/Y/Z coefficient triple per byte in payload order. Reset
    /// the public radix at each original word, including odd byte widths.
    pub fn byte_weights(&self) -> impl Iterator<Item = [Element; 3]> + '_ {
        let f = self.field;
        let radix = f.project(&[256]);
        self.requests().flat_map(move |(_, range, mut coeff)| {
            range.map(move |_| {
                let current = coeff;
                coeff = coeff.map(|w| f.mul(w, radix));
                current
            })
        })
    }

    /// Contract the three requests directly against the retained bytes.
    /// This checks length only. Use [Retained::reconstruct] for exact replay.
    pub fn replies(&self, payload: &[u8]) -> Result<[Element; 3], String> {
        if payload.len() != self.length {
            return Err("wrong retained payload length".into());
        }
        let f = self.field;
        let mut answers = [ZERO; 3];
        for (_, range, coefficients) in self.requests() {
            if coefficients == [ZERO; 3] || range.is_empty() {
                continue;
            }
            let value = f.project_bytes(&payload[range]);
            for (a, c) in answers.iter_mut().zip(coefficients) {
                *a = f.add(*a, f.mul(c, value));
            }
        }
        Ok(answers)
    }
}
