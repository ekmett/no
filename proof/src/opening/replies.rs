//! Local residual verification using the reverse tape. Retain only
//! requested blocks of the disclosed integer message. No external
//! answers enter this path and a matching digest says nothing about
//! when the supplied pin was fixed.
use super::{
    parse_claim, prepared::Input, validate_trace, Element, Field, Layout, Plan, Projection, Tape,
};
use crate::field::ZERO;

pub(crate) struct PreparedReplies<'a> {
    root: [u8; 32],
    field: Field,
    tape: Tape<'a>,
    used: usize,
    // One-based block numbers in declaration order. Zero marks a wire
    // that is literal, eliminated, unused or read only by comparisons.
    slots: Box<[u16]>,
    blocks: Box<[u8]>,
}

pub(crate) struct Batch {
    pub bias: [Element; 5],
    pub values: [Element; 3],
    pub bytes: usize,
    #[cfg(feature = "bench")]
    pub scratch_bytes: usize,
}

impl Batch {
    pub fn openings(&self, f: &Field) -> [Element; 5] {
        let mut claims = self.bias;
        for (claim, answer) in claims.iter_mut().zip(self.values) {
            *claim = f.add(*claim, answer);
        }
        claims
    }
}

impl<'a> PreparedReplies<'a> {
    pub fn new(
        plan: &'a Plan,
        root: [u8; 32],
        nonce: &[u8; 32],
        input: &str,
    ) -> Result<Self, String> {
        let input = Input::parse(plan, input)?;
        let tape = input.tape();
        let used = tape.committed(Layout::Residual).count();
        let mut slots = vec![0u16; plan.wires.len()];
        let mut count = 0u16;
        for id in tape.requested() {
            count = count.checked_add(1).ok_or("too many requested words")?;
            slots[id] = count;
        }
        let (tape, blocks) =
            input.checked_projection(root, nonce, Layout::Residual, &slots, usize::from(count))?;
        let field = Field::select(&root)?;
        Ok(Self {
            root,
            field,
            tape,
            used,
            slots: slots.into_boxed_slice(),
            blocks: blocks.into_boxed_slice(),
        })
    }

    // The batch is an observation of the actual verifier invocation.
    // It only escapes if the rest of the sampled proof also succeeds.
    pub fn verify(&self, public: &str, bytes: &[u8]) -> Result<Batch, String> {
        let claim = parse_claim(public, bytes)?;
        validate_trace(Layout::Residual, self.used, claim)?;
        let mut batch = None;
        let query = Projection::Reverse(self, &mut batch);
        self.field
            .verify_quotient_fri(self.root, claim, bytes, Some(query))?;
        batch.ok_or_else(|| "missing reverse projection".into())
    }

    // Decode each original little-endian block once for all three
    // columns, even at zero weight. Literal terms and both selectors
    // come entirely from the tape and freshly recomputed weights.
    pub fn reply(&self, n: usize, z: Element) -> Result<Batch, String> {
        self.reply_with_reserve(n, z, &[])
    }

    // Audit only. The reserved coordinates follow the active rows, so
    // they enter the reverse traversal first. Only the sums leave here.
    pub(crate) fn reply_with_reserve(
        &self,
        n: usize,
        z: Element,
        reserve: &[[Element; 3]],
    ) -> Result<Batch, String> {
        let live = self.used + reserve.len();
        if live.next_power_of_two().max(2) != n {
            return Err("wrong reply domain".into());
        }
        let f = &self.field;
        let width = self.tape.graph.bits / 8;
        let mut weights = f.reverse_lagrange(n, live, z);
        let mut values = [ZERO; 3];
        for row in reserve.iter().rev() {
            let w = weights.next().ok_or("missing reserve weight")?;
            for (a, &cell) in values.iter_mut().zip(row) {
                *a = f.add(*a, f.mul(w, cell));
            }
        }
        let mut bytes = 0;
        let mut missing = false;
        let (bias, _cells) = self
            .tape
            .coefficients(Layout::Residual, f, weights, |id, c| {
                let Some(slot) = self.slots[id].checked_sub(1) else {
                    missing = true;
                    return;
                };
                let start = usize::from(slot) * width;
                let block = &self.blocks[start..start + width];
                bytes += block.len();
                let value = f.project_bytes(block);
                for (a, scale) in values.iter_mut().zip(c) {
                    *a = f.add(*a, f.mul(scale, value));
                }
            })?;
        if missing || bytes != self.blocks.len() {
            return Err("wrong reply footprint".into());
        }
        Ok(Batch {
            bias,
            values,
            bytes,
            #[cfg(feature = "bench")]
            scratch_bytes: (_cells + live) * size_of::<Element>(),
        })
    }

    pub fn retained(&self) -> (&[u16], &[u8]) {
        (&self.slots, &self.blocks)
    }

    #[cfg(feature = "bench")]
    pub fn retained_bytes(&self) -> usize {
        size_of::<Self>() + self.tape.bytes() + size_of_val(&*self.slots) + self.blocks.len()
    }
}
