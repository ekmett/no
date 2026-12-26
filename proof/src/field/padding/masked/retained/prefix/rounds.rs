//! Disclosed RoundMask and RoundTransfer control. The hash identifies
//! the full tape locally. Neither it nor this oracle provides hiding.
use super::{disclosed, horner, pin, Check, Field, Hash, Hasher, E, ZERO};

type Chunk = [E; 4];

// Omitting c1 fixes m(0)+m(1)=0 for every coefficient tuple.
pub(super) fn centered(f: &Field, [a, c, d, e]: Chunk, z: E) -> E {
    let b = [a, a, c, d, e].into_iter().fold(ZERO, |x, y| f.sub(x, y));
    horner(f, &[a, b, c, d, e], z)
}

pub(super) fn send(
    f: &Field,
    chunk: Chunk,
    carry: E,
    mut mask: Chunk,
    completions: usize,
) -> Chunk {
    mask[0] = f.add(mask[0], carry);
    let factor = f.encode(completions as u128);
    std::array::from_fn(|i| f.add(chunk[i], f.mul(factor, mask[i])))
}

fn bind(f: &Field, table: Hash, masks: &[Chunk]) -> Hash {
    let mut h = Hasher::new();
    h.update(b"No/audit/round-masks/v1");
    h.update(table.as_bytes());
    h.update(&(masks.len() as u64).to_le_bytes());
    h.update(&[4]);
    for &x in masks.iter().flatten() {
        h.update(&f.bytes(x));
    }
    h.finalize()
}

// Independent reference sum over all fixed masks on this exact path.
// Each nonconstant term uses z^j-z to center the two Boolean endpoints.
fn value(f: &Field, masks: &[Chunk], path: &[E]) -> E {
    let mut sum = ZERO;
    for (mask, &z) in masks.iter().zip(path) {
        sum = f.add(sum, f.mul(mask[0], f.sub(f.one, f.add(z, z))));
        let mut power = z;
        for &x in &mask[1..] {
            power = f.mul(power, z);
            sum = f.add(sum, f.mul(x, f.sub(power, z)));
        }
    }
    sum
}

fn verify<'a, T>(
    (f, table, d): (&Field, Hash, usize),
    prior: Option<Hash>,
    start: impl FnOnce(Hash) -> Check<'a>,
    proof: &[u8],
    token: Option<&T>,
    check: impl FnOnce(&T, &[E], E) -> bool,
    masks: Option<&[Chunk]>,
) -> Result<(), String> {
    let key = prior.ok_or("missing mask commitment")?;
    let masks = masks.ok_or("missing mask opening")?;
    if masks.len() != d || bind(f, table, masks) != key {
        return Err("wrong mask tape".into());
    }
    let query = start(key);
    if query.r.len() != d {
        return Err("wrong mask depth".into());
    }
    let (packet, last) = proof
        .split_last_chunk::<32>()
        .ok_or("missing mask scalar")?;
    let g = f.read_cell(&mut &last[..])?;
    query.finish(packet, token, check, |path| {
        if value(f, masks, path) != g {
            return Err("wrong terminal mask".into());
        }
        Ok(g)
    })
}

pub(in super::super) fn audit<'a>(
    f: &Field,
    table: Hash,
    d: usize,
    start: impl Fn(Hash) -> Check<'a>,
    (context, integer): (&[u8], [u8; 32]),
    body: &[u8],
) -> Result<(), String> {
    // Draw only after q is selected. Bind all 4d cells and the table
    // before a, b, the equality coordinates and the mixing challenge.
    let mut rng =
        std::io::BufReader::new(std::fs::File::open("/dev/urandom").map_err(|e| e.to_string())?);
    let mut masks = vec![[ZERO; 4]; d];
    for x in masks.iter_mut().flatten() {
        *x = f.random(&mut rng)?;
    }
    let key = bind(f, table, &masks);
    let prover = start(key);
    let bits = prover.bits;
    let v = prover.cells(body)?;
    let proof = prover.emit(v, Some(&masks));
    verify(
        (f, table, d),
        Some(key),
        start,
        &proof,
        Some(&body),
        |bytes, path, y| pin(context, bytes) == integer && disclosed(f, bits, bytes, path) == y,
        Some(&masks),
    )
}

pub(super) fn controls<'a, T>(
    f: &Field,
    table: Hash,
    start: impl Fn(Hash) -> Check<'a>,
    token: &T,
    cells: Vec<E>,
    check: impl Fn(&T, &[E], E) -> bool,
    bad: bool,
) -> Result<(), String> {
    let d = cells.len().ilog2() as usize;
    let masks: Vec<Chunk> = (0..d)
        .map(|i| std::array::from_fn(|j| f.encode((4 * i + j + 1) as u128)))
        .collect();
    let key = bind(f, table, &masks);
    let mut proof = start(key).emit(cells.clone(), Some(&masks));
    let replay =
        |p: &[u8], k, t, m: Option<&[Chunk]>| verify((f, table, d), k, &start, p, t, &check, m);
    let (prior, data, tape) = (Some(key), Some(token), Some(masks.as_slice()));
    let result = replay(&proof, prior, data, tape);
    if bad {
        assert_eq!(result.unwrap_err(), "wrong bit terminal equation");
        return Ok(());
    }
    result?;
    assert!(replay(&proof, None, data, tape).is_err());
    assert!(replay(&proof, Some(table), data, tape).is_err());
    assert!(replay(&proof, prior, None, tape).is_err());
    assert!(replay(&proof, prior, data, None).is_err());
    let short = &masks[1..];
    assert!(replay(&proof, Some(bind(f, table, short)), data, Some(short)).is_err());
    let mut changed = masks.clone();
    changed[0][0] = ZERO;
    assert!(replay(&proof, prior, data, Some(&changed)).is_err());
    // An unmasked packet plus a fabricated zero correction satisfies
    // the sum equation alone. The mask opening must reject it.
    let mut plain = start(key).prove(cells);
    plain.extend(f.bytes(ZERO));
    assert_eq!(
        replay(&plain, prior, data, tape).unwrap_err(),
        "wrong terminal mask"
    );
    let n = proof.len();
    assert!(replay(&proof[..n - 32], prior, data, tape).is_err());
    proof[n - 64] ^= 1;
    assert!(replay(&proof, prior, data, tape).is_err());
    proof[n - 64] ^= 1;
    proof[n - 32] ^= 1;
    assert_eq!(
        replay(&proof, prior, data, tape).unwrap_err(),
        "wrong terminal mask"
    );
    Ok(())
}

// The two quartic rounds at the end of RoundMask.lean.
#[test]
fn carried_constant() -> Result<(), String> {
    let f = &Field::select(&[31; 32])?;
    let x = |n: i32| {
        if n >= 0 {
            f.encode(n as u128)
        } else {
            f.sub(ZERO, f.encode((-n) as u128))
        }
    };
    let masks = [[1, 1, 0, 0].map(x), [0, 2, 0, 0].map(x)];
    let first = send(f, [3, 12, 5, -15].map(x), ZERO, masks[0], 2);
    let c = centered(f, masks[0], x(2));
    let second = send(f, [1, 0, 0, 0].map(x), c, masks[1], 1);
    assert_eq!(first, [5, 14, 5, -15].map(x));
    assert_eq!(second, [0, 2, 0, 0].map(x));
    assert_eq!(f.add(c, centered(f, masks[1], x(3))), x(11));
    assert_eq!(value(f, &masks, &[x(2), x(3)]), x(11));
    Ok(())
}
