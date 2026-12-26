//! Radix-two FRI for a cubic vector of length 4n, degree strictly below 2n.
//! The caller binds the public instance, table roots and weight transcript in
//! context, checks both signs of each mixed pair against authenticated rows,
//! and checks for trailing bytes after reading the table openings.
use super::{
    challenge,
    merkle::{read, read_rows, Gold, Tree},
    root, E, G, SHIFT,
};
use crate::field::{
    fri::{paired, queries, DRAWS},
    merkle::{take, Codec},
};
use blake3::{Hash, Hasher};
use std::collections::BTreeMap;
use winterfell::math::{ExtensionOf, FieldElement, StarkField};

pub(in crate::field) struct Verified {
    // Draws are ordered, with replacement. The map contains each row once.
    pub(in crate::field) draws: [usize; DRAWS],
    pub(in crate::field) mixed: BTreeMap<usize, E>,
}

fn start(context: Hash, n: usize) -> Result<(Hasher, usize), String> {
    if !n.is_power_of_two() || !(256..=1 << 30).contains(&n) {
        return Err("invalid Goldilocks trace size".into());
    }
    let size = n.checked_mul(4).ok_or("Goldilocks domain overflow")?;
    let mut h = Hasher::new();
    h.update(b"No/gold/fri/radix2/half/v1");
    h.update(context.as_bytes());
    h.update(&(size as u64).to_le_bytes());
    h.update(&(DRAWS as u64).to_le_bytes());
    h.update(&SHIFT.as_int().to_le_bytes());
    h.update(&root(size).as_int().to_le_bytes());
    Ok((h, size))
}

fn absorb(h: &mut Hasher, value: E) {
    for c in value.to_base_elements() {
        h.update(&c.as_int().to_le_bytes());
    }
}

fn commit(h: &mut Hasher, digest: Hash) -> E {
    h.update(digest.as_bytes());
    let beta = challenge(&mut h.finalize_xof());
    absorb(h, beta);
    beta
}

// For f(x) = a, f(-x) = b, return even(x²) + beta * odd(x²).
fn fold(a: E, b: E, beta: E, inv_x: G) -> E {
    const HALF: G = G::new(G::MODULUS.div_ceil(2));
    (a + b + beta * (a - b).mul_base(inv_x)).mul_base(HALF)
}

pub(in crate::field) fn prove(
    context: Hash,
    n: usize,
    mut mixed: Vec<E>,
    out: &mut Vec<u8>,
) -> Result<[usize; DRAWS], String> {
    let (mut h, size) = start(context, n)?;
    if mixed.len() != size {
        return Err("wrong Goldilocks FRI length".into());
    }
    let mut layers = Vec::new();
    let mut inv_shift = SHIFT.inv();
    let mut step = root(size).inv();
    while mixed.len() > 2 {
        let tree = Tree::new([mixed])?;
        let beta = commit(&mut h, tree.root());
        let values = tree.evals();
        let (left, right) = values.split_at(values.len() / 2);
        let mut inv_x = inv_shift;
        mixed = left
            .iter()
            .zip(right)
            .map(|(&a, &b)| {
                let y = fold(a, b, beta, inv_x);
                inv_x *= step;
                y
            })
            .collect();
        layers.push(tree);
        step = step.square();
        inv_shift = inv_shift.square();
    }
    if mixed[0] != mixed[1] {
        return Err("nonconstant Goldilocks FRI terminal".into());
    }
    // Serialize all roots and the terminal constant before the batch openings.
    for tree in &layers {
        out.extend(tree.root().as_bytes());
    }
    Gold.append(mixed[0], out);
    absorb(&mut h, mixed[0]);
    let draws = queries(&h, size);
    for tree in layers {
        let indices = paired(&draws, tree.evals().len());
        tree.open(indices, out);
    }
    Ok(draws)
}

pub(in crate::field) fn verify(
    context: Hash,
    n: usize,
    input: &mut &[u8],
) -> Result<Verified, String> {
    let (mut h, size) = start(context, n)?;
    let mut rounds = Vec::new();
    let mut len = size;
    while len > 2 {
        let digest = Hash::from_bytes(take(input)?);
        rounds.push((len, digest, commit(&mut h, digest)));
        len /= 2;
    }
    let terminal = read(input)?;
    absorb(&mut h, terminal);
    let draws = queries(&h, size);
    let mut mixed = BTreeMap::new();
    let mut expected = BTreeMap::new();
    let mut inv_shift = SHIFT.inv();
    for (len, digest, beta) in rounds {
        let rows = read_rows::<E, 1>(len, digest, paired(&draws, len), input)?;
        for (i, y) in expected {
            if rows.get(&i) != Some(&[y]) {
                return Err("inconsistent Goldilocks FRI fold".into());
            }
        }
        // At every level i and i + len/2 share child i on the squared coset.
        let step = root(len).inv();
        expected = rows
            .range(..len / 2)
            .map(|(&i, &[a])| {
                let b = rows[&(i + len / 2)][0];
                let inv_x = inv_shift * step.exp(i as u64);
                (i, fold(a, b, beta, inv_x))
            })
            .collect();
        if len == size {
            mixed = rows.into_iter().map(|(i, [y])| (i, y)).collect();
        }
        inv_shift = inv_shift.square();
    }
    if expected.values().any(|&y| y != terminal) {
        return Err("incorrect Goldilocks FRI endpoint".into());
    }
    Ok(Verified { draws, mixed })
}

#[test]
fn degree_boundary_and_ordered_draws() {
    let n = 256;
    let context = blake3::hash(b"committed early and late tables");
    let (mut transcript, size) = start(context, n).unwrap();
    let point = |i: usize| SHIFT * G::new(7).exp((G::MODULUS - 1) / size as u64 * i as u64);
    let mut stream = Hasher::new().finalize_xof();
    let (a, b, c) = (
        challenge(&mut stream),
        challenge(&mut stream),
        challenge(&mut stream),
    );
    let polynomial = |degree: usize| {
        (0..size)
            .map(|i| {
                let x = point(i);
                a + b.mul_base(x) + c.mul_base(x.exp(degree as u64))
            })
            .collect::<Vec<_>>()
    };
    let mut proof = vec![];
    assert!(prove(context, n, polynomial(2 * n), &mut proof).is_err());
    let values = polynomial(2 * n - 1);
    let draws = prove(context, n, values.clone(), &mut proof).unwrap();
    let mut input = proof.as_slice();
    let opened = verify(context, n, &mut input).unwrap();
    assert!(input.is_empty());
    assert_eq!(opened.draws, draws);
    assert!(opened.mixed.len() < 2 * DRAWS);
    for i in draws {
        assert!(i < 2 * n);
        for j in [i, i + 2 * n] {
            assert_eq!(opened.mixed[&j], values[j]);
        }
    }

    // The top monomial is odd at every level. The linear term becomes
    // constant immediately. Check the terminal independently of fold().
    let mut input = proof.as_slice();
    let mut constant = a;
    let mut top = c;
    for round in 0..(2 * n).ilog2() {
        let beta = commit(&mut transcript, Hash::from_bytes(take(&mut input).unwrap()));
        if round == 0 {
            constant += beta * b;
        }
        top *= beta;
    }
    let terminal = read::<E>(&mut input).unwrap();
    assert_eq!(terminal, constant + top);
    absorb(&mut transcript, terminal);
    let mut words = [0; 4 * DRAWS];
    transcript.finalize_xof().fill(&mut words);
    for (i, word) in draws.into_iter().zip(words.chunks_exact(4)) {
        assert_eq!(
            i,
            u32::from_le_bytes(word.try_into().unwrap()) as usize % (2 * n)
        );
    }

    assert!(verify(blake3::hash(b"other context"), n, &mut proof.as_slice()).is_err());
    for wrong in [0, 128, 257, 2 * n, 1 << 31, usize::MAX] {
        assert!(verify(context, wrong, &mut proof.as_slice()).is_err());
    }
    assert!(prove(context, 2 * n, values, &mut vec![]).is_err());
    let end = (2 * n).ilog2() as usize * 32;
    for len in [0, 31, end, end + 23, proof.len() - 1] {
        assert!(verify(context, n, &mut &proof[..len]).is_err());
    }
    for i in [0, 32, end, end + 24, proof.len() / 2, proof.len() - 1] {
        proof[i] ^= 1;
        assert!(verify(context, n, &mut proof.as_slice()).is_err());
        proof[i] ^= 1;
    }
    for j in [0, 8, 16] {
        let offset = end + j;
        let mut bad = proof.clone();
        bad[offset..offset + 8].copy_from_slice(&G::MODULUS.to_le_bytes());
        assert!(
            matches!(verify(context,n,&mut bad.as_slice()),Err(e) if e=="noncanonical Goldilocks cell")
        );
    }
}

#[test]
fn authenticated_but_inconsistent_layers() {
    let n = 256;
    let context = blake3::hash(b"constant tables");
    for (bad_len, error) in [
        (2, "incorrect Goldilocks FRI endpoint"),
        (2 * n, "inconsistent Goldilocks FRI fold"),
    ] {
        // A step from the zero oracle to the one oracle. Rebuild every
        // commitment and path under the resulting transcript.
        let (mut h, size) = start(context, n).unwrap();
        let mut proof = vec![];
        let mut layers = Vec::new();
        let mut len = size;
        while len > 2 {
            let value = if len > bad_len { E::ZERO } else { E::ONE };
            let tree = Tree::new([vec![value; len]]).unwrap();
            proof.extend(tree.root().as_bytes());
            commit(&mut h, tree.root());
            layers.push(tree);
            len /= 2;
        }
        Gold.append(E::ONE, &mut proof);
        absorb(&mut h, E::ONE);
        let draws = queries(&h, size);
        for tree in layers {
            let indices = paired(&draws, tree.evals().len());
            tree.open(indices, &mut proof);
        }
        assert!(matches!(verify(context,n,&mut proof.as_slice()),Err(e) if e==error));
    }
}
