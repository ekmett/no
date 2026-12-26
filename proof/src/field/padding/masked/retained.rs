//! Disclosed retained-frame audit. The hash sees the physical bytes only.
//! The rectangular view is a deterministic scatter for the existing test
//! oracle, not a second opening or an authenticated commitment scheme.
use super::{frame, paired, Answers, Element, Field, Plan, TRIANGLE, ZERO};
use crate::{Retained, RetainedWidths};
use std::io::Read;

// Fixed tag, two 32-byte digests, 32-byte test nonce, then little-endian
// u32s. Both variable tables carry entry counts. Widths and h determine
// the exact physical payload length. No field, value or reply enters here.
fn header(source: &Plan, plan: &Plan, layout: &Retained<'_>, h: usize, span: usize) -> Vec<u8> {
    let mut context = b"No/audit/retained-matrix/v1".to_vec();
    context.extend(source.digest());
    context.extend(plan.digest());
    context.extend([55; 32]);
    let mut emit = |n: usize| context.extend(u32::try_from(n).unwrap().to_le_bytes());
    emit(h);
    emit(span);
    emit(layout.coordinates().count());
    for (id, width) in layout.coordinates() {
        emit(id);
        emit(width);
    }
    emit(layout.residual_gates().count());
    for gate in layout.residual_gates() {
        emit(gate);
    }
    context
}

fn pin(header: &[u8], body: &[u8]) -> [u8; 32] {
    *blake3::Hasher::new()
        .update(header)
        .update(body)
        .finalize()
        .as_bytes()
}

// The only even bytes other than the reserve come from retained words.
// Scatter by original wire ID, never by rank in the packed record.
fn scatter(layout: &Retained<'_>, body: &[u8], h: usize, span: usize) -> Result<Vec<u8>, String> {
    let n = layout.payload_bytes();
    if body.len() != n + 64 * (3 * h + 4 * span) {
        return Err("wrong retained frame length".into());
    }
    let mut view = vec![0; 512 * span];
    let mut src = body;
    for (id, width) in layout.coordinates() {
        let (word, tail) = src.split_at(width);
        view[id * 128..][..width].copy_from_slice(word);
        src = tail;
    }
    let mut coins = src.chunks_exact(64);
    for block in view.chunks_exact_mut(128 * span).skip(1) {
        for row in block.chunks_exact_mut(128).take(h) {
            row[..64].copy_from_slice(coins.next().unwrap());
        }
    }
    for row in view.chunks_exact_mut(128) {
        row[64..].copy_from_slice(coins.next().unwrap());
    }
    assert_eq!(coins.len(), 0);
    Ok(view)
}

fn requests(
    f: &Field,
    layout: &Retained<'_>,
    matrix: &frame::Matrix<'_>,
    body: &[u8],
    n: usize,
    point: Element,
) -> Result<Answers, String> {
    let active = layout.ring_rows().count();
    let live = active + matrix.h;
    assert_eq!(n, live.next_power_of_two().max(2));
    let mut weights: Vec<_> = f.reverse_lagrange(n, live, point).collect();
    weights.reverse();
    let (rows, reserve) = weights.split_at(active);
    let opening = layout.opening(f, rows)?;
    let mut request = vec![[ZERO; 3]; 4 * matrix.span];
    for (id, _, c) in opening.requests() {
        request[id] = c;
    }
    for (i, &w) in reserve.iter().enumerate() {
        for j in 0..3 {
            request[(j + 1) * matrix.span + i][j] = w;
        }
    }

    // Independently contract the physical blocks. Only the combined
    // reply goes into the terminal check and the FRI transcript.
    let (payload, coins) = body.split_at(layout.payload_bytes());
    let mut direct = opening.replies(payload)?;
    for (j, value) in direct.iter_mut().enumerate() {
        for (i, &w) in reserve.iter().enumerate() {
            let off = 64 * (j * matrix.h + i);
            *value = f.add(*value, f.mul(w, f.project_bytes(&coins[off..off + 64])));
        }
    }
    assert_eq!(direct, matrix.reply(f, &request));
    Ok((opening.bias(), request, direct))
}

fn audit(source: &Plan, values: &str, lower: bool, h: usize) -> Result<(), String> {
    if !(1..=4096).contains(&h) {
        return Err("invalid audit reserve".into());
    }
    let ring = lower.then(|| source.compile_ring()).transpose()?;
    let (plan, layout, mut body) = if let Some(ring) = &ring {
        (ring.plan(), ring.retained()?, ring.pack(values)?)
    } else {
        let r = source.retained(RetainedWidths::Derived)?;
        let payload = r.pack(values)?;
        (source, r, payload)
    };
    let span = frame::span(plan, h);
    let context = header(source, plan, &layout, h, span);
    // Check the actual retained payload and obtain the reference trace
    // inputs. These limbs are never hashed or sent to the terminal oracle.
    let words = layout.reconstruct(&body)?;
    let size = layout.payload_bytes();
    body.resize(size + 64 * (3 * h + 4 * span), 0);
    std::fs::File::open("/dev/urandom")
        .and_then(|mut rng| rng.read_exact(&mut body[size..]))
        .map_err(|e| e.to_string())?;
    let integer = pin(&context, &body);
    let f = &Field::select(&integer)?;

    let view = scatter(&layout, &body, h, span)?;
    let matrix = frame::Matrix {
        body: &view,
        h,
        span,
    };
    let n = layout.limbs();
    let rows = layout.ring_rows().map(|i| {
        f.trace_row(plan.gates[i], |id| f.project_digits(&words[id * n..][..n]))
            .expect("ring row")
    });
    paired(f, integer, rows, &matrix, |n, point| {
        requests(f, &layout, &matrix, &body, n, point)
    })
}

#[test]
fn retained_triangle() -> Result<(), String> {
    let source = Plan::parse(TRIANGLE)?;
    let full = "$values 7 24 625 49 576 625";
    // The compiled plan has seven active rows. Include room for 512
    // opposite pairs and the outside point, as in the original audit.
    audit(&source, full, true, 1025)
}

#[test]
fn retained_source_rows() -> Result<(), String> {
    let source = Plan::parse(TRIANGLE)?;
    audit(&source, "$values 7 24 625 49 576 625", false, 3)?;
    // Even a retained zero-byte coordinate keeps its own wire ID.
    let zero = Plan::parse("NO-NAT-1 16\nv\nk 0\nv\nle 0 1\nadd 0 1 2\neq 2 1\n")?;
    audit(&zero, "$values 0 0", false, 1)
}

#[test]
fn physical_input() -> Result<(), String> {
    let source = Plan::parse(TRIANGLE)?;
    let ring = source.compile_ring()?;
    let layout = ring.retained()?;
    let (h, span) = (2, frame::span(ring.plan(), 2));
    let context = header(&source, ring.plan(), &layout, h, span);
    let mut body = ring.pack("$values 7 24 625 49 576 625")?;
    assert_eq!(body, [49, 0, 64, 2, 6, 17, 23, 0, 17, 16]);
    assert_eq!(span, 32);
    // Tag each of the six reserve and 128 odd coins separately.
    body.extend((1u8..=134).flat_map(|i| [i; 64]));
    let fixed = pin(&context, &body);
    let view = scatter(&layout, &body, h, span)?;
    assert!(scatter(&layout, &body[1..], h, span).is_err());
    body.push(0);
    assert!(scatter(&layout, &body, h, span).is_err());
    body.pop();
    for (i, pair) in view.chunks_exact(128).enumerate() {
        let mut even = [0; 64];
        match i {
            6 => even[0] = 49,
            7 => even[..2].copy_from_slice(&[64, 2]),
            11..=16 => even[0] = body[4 + i - 11],
            _ if i >= span && i % span < h => {
                even.fill((1 + h * (i / span - 1) + i % span) as u8);
            }
            _ => (),
        }
        assert_eq!(pair[..64], even);
        assert_eq!(pair[64..], [(7 + i) as u8; 64]);
    }
    for i in [0, 9, 10, 10 + 6 * 64, body.len() - 1] {
        body[i] ^= 1;
        assert_ne!(pin(&context, &body), fixed);
        body[i] ^= 1;
    }
    // Two different source spellings generate exactly the same ring
    // plan and byte layout. The original statement must still be bound.
    let other = Plan::parse(&TRIANGLE.replace("k 25", "k 025"))?;
    let lowered = other.compile_ring()?;
    assert_eq!(lowered.plan().digest(), ring.plan().digest());
    let changed = header(&other, lowered.plan(), &lowered.retained()?, h, span);
    assert_ne!(pin(&changed, &body), fixed);
    Ok(())
}
