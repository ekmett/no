//! Canonical base and cubic row encodings for the shared Merkle tree.
use super::G;
use crate::field::merkle::{recover_with, Codec, RowTree, Salts, Tag};
use blake3::Hash;
use std::collections::{BTreeMap, BTreeSet};
use winterfell::math::FieldElement;

#[derive(Clone, Copy)]
pub(in crate::field) struct Gold;

impl<T: FieldElement<BaseField = G>> Codec<T> for Gold {
    fn prefix(self, width_hint: usize) -> Vec<u8> {
        const TAG: &[u8] = b"No/gold/merkle/row/v1";
        let mut bytes = Vec::with_capacity(TAG.len() + 32 + width_hint * T::ELEMENT_BYTES);
        bytes.extend_from_slice(TAG);
        // Distinguish one cubic cell from three base cells.
        bytes.extend((T::EXTENSION_DEGREE as u64).to_le_bytes());
        bytes
    }

    fn append(self, value: T, out: &mut Vec<u8>) {
        value.write_into(out);
    }
}

pub(in crate::field) type Tree<T, const W: usize> = RowTree<Gold, T, W>;

impl<T: FieldElement<BaseField = G>, const W: usize> Tree<T, W> {
    pub(in crate::field) fn new(columns: [Vec<T>; W]) -> Result<Self, String> {
        Self::with_salts(columns, Salts::default())
    }
    pub(super) fn with_salts(columns: [Vec<T>; W], salts: Salts) -> Result<Self, String> {
        let size = columns.first().ok_or("empty Goldilocks table")?.len();
        if !size.is_power_of_two() || columns.iter().any(|c| c.len() != size) {
            return Err("invalid Goldilocks table dimensions".into());
        }
        Ok(Self::build_with(Gold, columns, salts))
    }
}

pub(super) fn read<T: FieldElement<BaseField = G>>(input: &mut &[u8]) -> Result<T, String> {
    let (head, rest) = input
        .split_at_checked(T::ELEMENT_BYTES)
        .ok_or("truncated Goldilocks cell")?;
    let value = T::try_from(head).map_err(|_| "noncanonical Goldilocks cell")?;
    *input = rest;
    Ok(value)
}

pub(in crate::field) fn read_rows<T: FieldElement<BaseField = G>, const W: usize>(
    size: usize,
    root: Hash,
    indices: BTreeSet<usize>,
    input: &mut &[u8],
) -> Result<BTreeMap<usize, [T; W]>, String> {
    read_with(size, root, indices, input, Tag::default())
}

pub(super) fn read_with<T: FieldElement<BaseField = G>, const W: usize>(
    size: usize,
    root: Hash,
    indices: BTreeSet<usize>,
    input: &mut &[u8],
    tag: Tag,
) -> Result<BTreeMap<usize, [T; W]>, String> {
    if W == 0 {
        return Err("empty Goldilocks table".into());
    }
    let mut salts = Salts::disclosed(tag);
    let mut rows = BTreeMap::new();
    for i in indices {
        salts.read(input)?;
        let mut row = [T::ZERO; W];
        for x in &mut row {
            *x = read(input)?;
        }
        rows.insert(i, row);
    }
    if recover_with(Gold, size, &rows, input, &salts)? != root {
        return Err("Goldilocks Merkle authentication failed".into());
    }
    Ok(rows)
}

#[test]
fn canonical_openings_and_paths() {
    use super::{challenges, E};
    use winterfell::math::StarkField;

    let values = challenges::<16>(blake3::Hasher::new().finalize_xof(), 256).unwrap();
    let columns =
        std::array::from_fn::<_, 3, _>(|j| values.iter().map(|v| v.base_element(j)).collect());
    let tree = Tree::new(columns).unwrap();
    let root = tree.root();
    let indices = BTreeSet::from([0, 1, 7, 14]);
    let expected: BTreeMap<_, _> = indices.iter().map(|&i| (i, tree.row(i))).collect();
    let mut proof = vec![];
    tree.open(indices.clone(), &mut proof);
    let verify = |root, mut proof: &[u8]| read_rows::<G, 3>(16, root, indices.clone(), &mut proof);
    assert_eq!(verify(root, &proof).unwrap(), expected);
    assert_eq!(
        &proof[..8],
        &values[0].base_element(0).as_int().to_le_bytes()
    );
    assert!(verify(Tree::new([values.to_vec()]).unwrap().root(), &proof).is_err());
    assert!(read_rows::<E, 1>(16, root, indices.clone(), &mut proof.as_slice()).is_err());
    assert!(verify(root, &proof[..proof.len() - 1]).is_err());
    for i in [0, proof.len() - 1] {
        proof[i] ^= 1;
        assert!(verify(root, &proof).is_err());
        proof[i] ^= 1;
    }
    proof[..8].copy_from_slice(&G::MODULUS.to_le_bytes());
    assert_eq!(
        verify(root, &proof).unwrap_err(),
        "noncanonical Goldilocks cell"
    );
    assert!(Tree::new([vec![G::ZERO; 2], vec![G::ZERO; 3]]).is_err());
}
