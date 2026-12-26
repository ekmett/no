//! Full-data audit of MaskedWire and MaskedMix. No public statement,
//! external reply, or hiding guarantee. All test records are disclosed.
use super::{Blend, Element, Field, Public, Trace, RATE, ZERO};
use crate::{
    field::{fri::Statement, merkle::Tree},
    opening::PreparedReplies,
    tape::Tape,
    Layout, Plan,
};
use std::collections::{BTreeMap, BTreeSet};

mod frame;
mod retained;
mod terminal;

fn horner(f: &Field, coefficients: &[Element], x: Element) -> Element {
    coefficients
        .iter()
        .rev()
        .fold(ZERO, |v, &a| f.add(f.mul(v, x), a))
}

// Use the two ordinary Merkle batches separately. They are scoped to
// this audit and never appended to the native proof.
fn sample<const W: usize>(
    f: &Field,
    tree: Tree<'_, W>,
    size: usize,
    indices: &BTreeSet<usize>,
) -> Result<BTreeMap<usize, [Element; W]>, String> {
    let root = tree.root();
    let mut batch = Vec::new();
    tree.open(indices.clone(), &mut batch);
    let mut input = &batch[..];
    let mut rows = BTreeMap::new();
    for &i in indices {
        let mut row = [ZERO; W];
        for x in &mut row {
            *x = f.read_cell(&mut input)?;
        }
        rows.insert(i, row);
    }
    let mut corrupted = rows.clone();
    let cell = &mut corrupted.first_entry().unwrap().into_mut()[0];
    *cell = f.add(*cell, f.one);
    assert!(f
        .authenticate(size, root, &corrupted, &mut &input[..])
        .is_err());
    f.authenticate(size, root, &rows, &mut input)?;
    assert!(input.is_empty());
    Ok(rows)
}

fn audit(source: &str, full: &str, nonce: [u8; 32], reserved: usize) -> Result<(), String> {
    let plan = Plan::parse(source)?;
    let record = plan.record(full)?;
    let message = record.message_bytes(&nonce);
    let (tape, inputs) = record.checked_tape()?;
    let mut coins =
        std::io::BufReader::new(std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?);
    let frame = frame::Frame::new(&plan, reserved, &message, &mut coins)?;
    let integer = frame.pin();
    let f = &Field::select(&integer)?;
    let rows = tape.rows(Layout::Residual, f, &inputs)?;
    let matrix = frame.matrix();
    paired(f, integer, rows, &matrix, |n, point, _| {
        let (bias, request) = frame::requests(&tape, f, reserved, n, point)?;
        let reply = matrix.reply(f, &request);
        Ok((bias, request, reply))
    })
}

type Answers = ([Element; 5], Vec<[Element; 3]>, [Element; 3]);

fn paired(
    f: &Field,
    integer: [u8; 32],
    rows: impl Iterator<Item = [Element; 5]>,
    matrix: &frame::Matrix<'_>,
    requests: impl FnOnce(usize, Element, blake3::Hash) -> Result<Answers, String>,
) -> Result<(), String> {
    let reserved = matrix.h;
    let reserve = matrix.reserve(f);
    let padding = reserve.iter().map(|&[x, y, z]| [x, y, z, ZERO, ZERO]);
    let (mut trace, live) = f.trace_table(rows.chain(padding), 0)?;
    let active = live - reserved;
    let n = trace[0].len();
    let size = RATE * n;
    let shift = f.coset_shift(size);
    for (j, col) in trace.iter().enumerate() {
        let start = if j < 3 { active + reserved } else { active };
        assert!(col[start..].iter().all(|&x| x == ZERO));
    }
    // Fix both oracles before the outside point or any mixing weight.
    let mut rng =
        std::io::BufReader::new(std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?);
    let mut mask = (0..2 * n)
        .map(|_| f.random(&mut rng))
        .collect::<Result<Vec<_>, _>>()?;
    // The usual fourfold extension of 2n coefficients has 8n points.
    // Its even positions are the trace's 4n-point coset in order.
    let check = horner(f, &mask, shift);
    f.extend_coefficients(&mut mask, shift);
    let masks = f.tree([mask.into_iter().step_by(2).collect()]);
    assert_eq!(masks.row(0), [check]);
    let mut direct = trace.clone();
    f.extend(&mut trace, shift)?;
    let tree = f.tree(trace);
    let layout = Trace::Residual(active);
    let mut binding = blake3::Hasher::new();
    binding.update(b"No/audit/masked-pair/v1");
    binding.update(layout.commitment(integer, tree.root()).as_bytes());
    binding.update(&(reserved as u64).to_le_bytes());
    binding.update(masks.root().as_bytes());
    let table = binding.finalize();
    let point = f.outside_point(integer, table, size, shift)?;

    // The verifier computes both public selectors and the affine
    // offsets without reading any private input. Only three sums cross.
    let (mut openings, request, reply) = requests(n, point, table)?;
    for (x, answer) in openings.iter_mut().zip(reply) {
        *x = f.add(*x, answer);
    }
    let expected = direct.each_mut().map(|col| {
        f.fft(col, true);
        horner(f, col, point)
    });
    assert_eq!(openings, expected);
    terminal::audit(f, integer, table, point, matrix.body, &request, reply)?;

    // Reuse the honest prover's Q + sum of fifteen terms. Reweight Q
    // by adding (c-1)Q, the identity in MaskedMix.payload.
    let mut first = blake3::Hasher::new();
    first.update(b"No/audit/masked-quotient/v1");
    first.update(table.as_bytes());
    first.update(&f.bytes(point));
    for value in openings {
        first.update(&f.bytes(value));
    }
    let c = f.challenge(&first);
    let mix = f.mix_parameters(integer, table, size, shift, openings);
    let mut quotient = Vec::new();
    let mut values = Blend {
        field: f,
        size,
        shift,
        point,
        mix,
        tree: &tree,
    }
    .host(Some(&mut quotient))?;
    let adjustment = f.sub(c, f.one);
    for (i, v) in values.iter_mut().enumerate() {
        *v = f.add(masks.row(i)[0], f.add(*v, f.mul(adjustment, quotient[i])));
    }
    let mut coefficients = values.clone();
    f.fft(&mut coefficients, true);
    assert!(coefficients[2 * n..].iter().all(|&x| x == ZERO));
    let initial = f.tree([values]);
    let statement = Statement {
        integer,
        shift,
        openings,
        public: Public {
            trace: layout,
            size,
            table,
            initial: initial.root(),
        },
    };
    let (proof, indices) = f.prove_fri(statement, initial)?;
    let mut input = &proof[..];
    for x in expected {
        assert_eq!(f.read_cell(&mut input)?, x);
    }
    let domain = f.query_domain(size);
    let cells = f.verify_layers(statement, &domain, &mut input)?;
    assert!(input.is_empty());
    assert!(cells.keys().eq(indices.iter()));
    let rows = sample(f, tree, size, &indices)?;
    let blind = sample(f, masks, size, &indices)?;

    // Independent equation for the verifier's authenticated pairs.
    let weights = f
        .mix_parameters(integer, table, size, shift, expected)
        .weights;
    let mut at = domain.ordered_points(size, shift);
    for (i, [value]) in cells {
        let x = at(i)?;
        let xn = f.pow(x, n as u128);
        let inv = f.inverse(f.sub(x, point));
        let row @ [a, b, d, add, mul] = rows[&i];
        let numerator = f.add(
            f.mul(add, f.sub(f.add(a, b), d)),
            f.mul(mul, f.sub(f.mul(a, b), d)),
        );
        assert_eq!(f.mul(quotient[i], f.sub(xn, f.one)), numerator);
        let q = f.mul(numerator, f.inverse(f.sub(xn, f.one)));
        let mut total = f.add(blind[&i][0], f.mul(c, q));
        for ((v, at_u), [r, s, t]) in row.into_iter().zip(expected).zip(weights) {
            total = f.add(total, f.mul(r, v));
            total = f.add(total, f.mul(s, f.mul(xn, v)));
            total = f.add(total, f.mul(t, f.mul(f.sub(v, at_u), inv)));
        }
        assert_eq!(total, value);
    }
    Ok(())
}

// no --air 256 tests/fixtures/triangle-locals.no
const TRIANGLE: &str =
    "NO-NAT-1 256\nv\nv\nk 25\nk 1\nk 24\nle 3 0\nle 0 4\nle 3 1\nle 1 4\nlt 0 1\n\
        v\nmul 2 2 5\nv\nmul 0 0 6\nv\nmul 1 1 7\nv\nadd 6 7 8\neq 8 5\n";

#[test]
fn masked_tape_and_mixed_pairs() -> Result<(), String> {
    // Omitted scale and addition, nonlinear cut, shared wire and both
    // public selectors. The reserve grows the domain and leaves alignment.
    let plan = "NO-NAT-1 32\nk 3\nv\nv\nv\nv\nv\n\
        mul 0 1 2\nadd 2 0 3\nmul 3 1 4\neq 4 5\neq 3 3\nlt 1 4\n";
    let record = "$values 7 21 24 168 168";
    // Cross-check the new request calculation against the existing
    // disclosed issuer under its original integer pin and field.
    let graph = Plan::parse(plan)?;
    let nonce = [73; 32];
    let compact = graph.boundary(record)?;
    let pin = graph.record(&compact)?.root(&nonce);
    let f = &Field::select(&pin)?;
    let issuer = PreparedReplies::new(&graph, pin, &nonce, &compact)?;
    let message = graph.record(&compact)?.message_bytes(&nonce);
    let frame = frame::Frame::new(&graph, 2, &message, &mut std::io::repeat(13))?;
    let (n, point) = (8, f.encode(2));
    let mut reserve = frame.matrix().reserve(f);
    let reply = issuer.reply_with_reserve(n, point, &reserve)?;
    let (bias, request) = frame::requests(&Tape::compile(&graph)?, f, 2, n, point)?;
    assert_eq!(bias, reply.bias);
    assert_eq!(frame.matrix().reply(f, &request), reply.values);
    assert!(issuer.reply(n, point).is_err());
    reserve[0][0] = f.add(reserve[0][0], f.one);
    let changed = issuer.reply_with_reserve(n, point, &reserve)?;
    assert_ne!(changed.values[0], reply.values[0]);
    assert_eq!(changed.values[1..], reply.values[1..]);
    assert_eq!(changed.bias, reply.bias);

    assert_eq!(
        audit(plan, "$values 7 21 24 169 169", nonce, 2).unwrap_err(),
        "incorrect mul at [3, 1, 4]"
    );
    audit(plan, record, [73; 32], 2)?;
    // A different pin and a coset wider than 512 opposite pairs.
    audit(plan, record, [74; 32], 254)?;
    // The demo triangle with room for 512 opposite pairs plus the outside point.
    audit(TRIANGLE, "$values 7 24 625 49 576 625", [55; 32], 1025)?;
    // No residual active rows. All three replies come from the reserve.
    audit("NO-NAT-1 16\nk 1\nv\nadd 0 0 1\n", "$values 2", [81; 32], 3)
}
