//! MaskedWire and MaskedMix. The disclosed audits
//! also exercise the late packet independently of any early verifier.
use super::{Element, Field, ZERO};
#[cfg(test)]
use crate::{opening::PreparedReplies, tape::Tape, Layout, Plan};

#[cfg(test)]
mod frame;
pub(in crate::field) mod packet;
#[cfg(feature = "experimental-gold")]
pub mod protocol;
#[cfg(not(test))]
mod retained {
    pub(in crate::field) mod gold;
}
#[cfg(test)]
mod retained;
#[cfg(test)]
mod terminal;

fn horner(f: &Field, coefficients: &[Element], x: Element) -> Element {
    coefficients
        .iter()
        .rev()
        .fold(ZERO, |v, &a| f.add(f.mul(v, x), a))
}

#[cfg(test)]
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

#[cfg(test)]
type Answers = ([Element; 5], Vec<[Element; 3]>, [Element; 3]);

#[cfg(test)]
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
    let (trace, live) = f.trace_table(rows.chain(padding), 0)?;
    let active = live - reserved;
    let n = trace[0].len();
    for (j, col) in trace.iter().enumerate() {
        let start = if j < 3 { live } else { active };
        assert!(col[start..].iter().all(|&x| x == ZERO));
    }

    let shape = packet::Shape {
        integer,
        active,
        reserved,
        profile: None,
    };
    let (packet, direct) = shape.produce(f, trace)?;
    let checked = shape.check(f, &packet)?;
    assert_eq!(checked, direct);
    let (point, table) = (checked.point, checked.table);
    let (mut openings, request, reply) = requests(n, point, table)?;
    for (x, answer) in openings.iter_mut().zip(reply) {
        *x = f.add(*x, answer);
    }
    assert_eq!(openings, checked.claim);
    terminal::audit(f, integer, table, point, matrix.body, &request, reply)
}

// no --air 256 tests/fixtures/triangle-locals.no
#[cfg(test)]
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
