//! Disclosed test input matching PublicMatrix.frame and FrameView.input.
//! The header participates in field selection, never in the matrix.
use super::{Element, Field, Layout, Plan, Tape, ZERO};
use std::io::Read;

pub(super) struct Frame {
    header: Vec<u8>,
    pub(super) body: Vec<u8>,
    h: usize,
    span: usize,
}

pub(super) fn span(plan: &Plan, h: usize) -> usize {
    plan.wires.len().max(h).next_power_of_two()
}

impl Frame {
    // The caller first checks the assignment and retains its tape.
    // Take coins in X, Y, Z order, then every odd slot, even beside padding.
    pub(super) fn new(
        plan: &Plan,
        h: usize,
        message: &[u8],
        rng: &mut impl Read,
    ) -> Result<Self, String> {
        if !(1..=4096).contains(&h) {
            return Err("invalid audit reserve".into());
        }
        let span = span(plan, h);
        let width = plan.bits / 8;
        let header_len = crate::opening::integer_hasher(plan, &[0; 32]).count() as usize;
        let (header, words) = message.split_at(header_len);
        assert_eq!(words.len(), width * plan.wires.len());
        let mut body = vec![0; 512 * span];
        for (row, word) in body.chunks_exact_mut(128).zip(words.chunks_exact(width)) {
            row[..width].copy_from_slice(word);
        }
        for block in body.chunks_exact_mut(128 * span).skip(1) {
            for row in block.chunks_exact_mut(128).take(h) {
                rng.read_exact(&mut row[..64]).map_err(|e| e.to_string())?;
            }
        }
        for row in body.chunks_exact_mut(128) {
            rng.read_exact(&mut row[64..]).map_err(|e| e.to_string())?;
        }
        Ok(Self {
            header: header.to_vec(),
            body,
            h,
            span,
        })
    }

    // Audit only. The original header contains the plan digest and nonce.
    pub(super) fn pin(&self) -> [u8; 32] {
        let mut hash = blake3::Hasher::new();
        hash.update(b"No/audit/public-matrix/v1");
        hash.update(&(self.h as u64).to_le_bytes());
        hash.update(&(self.span as u64).to_le_bytes());
        hash.update(&self.header);
        hash.update(&self.body);
        *hash.finalize().as_bytes()
    }

    pub(super) fn matrix(&self) -> Matrix<'_> {
        Matrix {
            body: &self.body,
            h: self.h,
            span: self.span,
        }
    }
}

// Rectangular view used *after* field selection. Its zero padding need
// not be present in the physical bytes used to select the field.
pub(super) struct Matrix<'a> {
    pub(super) body: &'a [u8],
    pub(super) h: usize,
    pub(super) span: usize,
}

impl Matrix<'_> {
    pub(super) fn reserve(&self, f: &Field) -> Vec<[Element; 3]> {
        (0..self.h)
            .map(|i| {
                std::array::from_fn(|j| {
                    let start = 128 * ((j + 1) * self.span + i);
                    f.project_bytes(&self.body[start..start + 64])
                })
            })
            .collect()
    }

    pub(super) fn reply(&self, f: &Field, request: &[[Element; 3]]) -> [Element; 3] {
        assert_eq!(request.len(), 4 * self.span);
        let mut reply = [ZERO; 3];
        for (row, weights) in self.body.chunks_exact(128).zip(request) {
            let value = f.project_bytes(&row[..64]);
            for (out, &w) in reply.iter_mut().zip(weights) {
                *out = f.add(*out, f.mul(w, value));
            }
        }
        reply
    }
}

// PublicOpening.coefficients before batching. Only public arguments are
// available here. The reversed domain visits reserve positions first.
pub(super) fn requests(
    tape: &Tape,
    f: &Field,
    h: usize,
    n: usize,
    point: Element,
) -> Result<([Element; 5], Vec<[Element; 3]>), String> {
    let k = span(tape.graph, h);
    let live = tape.committed(Layout::Residual).count() + h;
    if n != live.next_power_of_two().max(2) {
        return Err("wrong reply domain".into());
    }
    let mut request = vec![[ZERO; 3]; 4 * k];
    let mut weights = f.reverse_lagrange(n, live, point);
    for i in (0..h).rev() {
        let w = weights.next().ok_or("missing reserve weight")?;
        for j in 0..3 {
            request[(j + 1) * k + i][j] = w;
        }
    }
    let (bias, _) = tape.coefficients(Layout::Residual, f, weights, |id, c| request[id] = c)?;
    Ok((bias, request))
}

#[test]
fn framed_positions_and_pin() -> Result<(), String> {
    // K=4, h=2. One unused declaration position, two unused slots per
    // reserve block, all odd lanes present. Every coin has a distinct tag.
    let plan = Plan::parse("NO-NAT-1 16\nv\nk 3\nv\nadd 0 1 2\n")?;
    let nonce = [41; 32];
    let message = plan.record("$boundary 257")?.message_bytes(&nonce);
    let coins: Vec<_> = (1u8..=22).flat_map(|i| [i; 64]).collect();
    let mut reader = &coins[..];
    let mut frame = Frame::new(&plan, 2, &message, &mut reader)?;
    assert!(reader.is_empty());
    assert!(Frame::new(&plan, 2, &message, &mut &coins[1..]).is_err());
    assert_eq!(frame.header, &message[..85]);
    assert_eq!(frame.body.len(), 512 * 4);
    let pin = frame.pin();
    let f = &Field::select(&pin)?;
    let reserve = frame.matrix().reserve(f);
    for (i, pair) in frame.body.chunks_exact(128).enumerate() {
        let mut even = [0u8; 64];
        if i < 3 {
            even[..2].copy_from_slice(&[257u16, 3, 260][i].to_le_bytes());
        } else if i >= 4 && i % 4 < 2 {
            let (column, row) = (i / 4 - 1, i % 4);
            let tag = (2 * column + row + 1) as u8;
            even.fill(tag);
            let limb = u64::from(tag) * 257;
            assert_eq!(reserve[row][column], f.project(&[limb; 32]));
        }
        assert_eq!(pair[..64], even);
        assert_eq!(pair[64..], [7 + i as u8; 64]);
    }
    // Include a declaration, zero padding, a reserve and the last odd lane.
    for i in [0, 3 * 128, 4 * 128, frame.body.len() - 1] {
        frame.body[i] ^= 1;
        assert_ne!(frame.pin(), pin);
        frame.body[i] ^= 1;
    }
    // Plan digest and nonce in the original opening header.
    for i in [21, 84] {
        frame.header[i] ^= 1;
        assert_ne!(frame.pin(), pin);
        frame.header[i] ^= 1;
    }
    frame.h += 1;
    assert_ne!(frame.pin(), pin);
    Ok(())
}
