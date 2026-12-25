//! Binary Merkle commitments and canonical batch openings for field rows.
//! The verifier derives the order and shape from the requested indices.
use super::{canonical, mont, Element, Field};
use blake3::Hash;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn take(input: &mut &[u8]) -> Result<[u8; 32], String> {
    let (head, rest) = input.split_at_checked(32).ok_or("truncated opening")?;
    *input = rest;
    Ok(head.try_into().unwrap())
}

fn parent(left: Hash, right: Hash) -> Hash {
    let mut h = blake3::Hasher::new();
    h.update(b"No/merkle/node/v1");
    h.update(left.as_bytes());
    h.update(right.as_bytes());
    h.finalize()
}

pub(super) struct Tree {
    layers: Vec<Vec<Hash>>,
}
impl Tree {
    pub(super) fn root(&self) -> Hash {
        self.layers.last().unwrap()[0]
    }
    // Only siblings outside the requested subtree travel on the wire.
    pub(super) fn open(&self, mut indices: BTreeSet<usize>, out: &mut Vec<u8>) {
        for layer in &self.layers[..self.layers.len() - 1] {
            for &i in &indices {
                if !indices.contains(&(i ^ 1)) {
                    out.extend(layer[i ^ 1].as_bytes());
                }
            }
            indices = indices.iter().map(|i| i / 2).collect();
        }
    }
}

impl Field {
    pub(super) fn bytes(&self, x: Element) -> [u8; 32] {
        let mut bytes = [0; 32];
        for (chunk, limb) in bytes.chunks_exact_mut(8).zip(self.canonical(x)) {
            chunk.copy_from_slice(&limb.to_le_bytes());
        }
        bytes
    }
    pub(super) fn read_cell(&self, input: &mut &[u8]) -> Result<Element, String> {
        let bytes = take(input)?;
        let limbs = std::array::from_fn(|i| {
            u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap())
        });
        if canonical(limbs, self.q) != limbs {
            return Err("noncanonical field cell".into());
        }
        Ok(Element(mont(limbs, self.r2, self.q)))
    }
    fn leaf(&self, n: usize, i: usize, row: impl ExactSizeIterator<Item = Element>) -> Hash {
        let mut h = blake3::Hasher::new();
        h.update(b"No/merkle/row/v1");
        for limb in self.q {
            h.update(&limb.to_le_bytes());
        }
        for word in [n, row.len(), i] {
            h.update(&(word as u64).to_le_bytes());
        }
        for x in row {
            h.update(&self.bytes(x));
        }
        h.finalize()
    }
    pub(super) fn tree(&self, cols: &[Vec<Element>]) -> Tree {
        let n = cols[0].len();
        assert!(n.is_power_of_two() && cols.iter().all(|c| c.len() == n));
        let leaves: Vec<_> = (0..n)
            .map(|i| self.leaf(n, i, cols.iter().map(|c| c[i])))
            .collect();
        let mut layers = vec![leaves];
        while layers.last().unwrap().len() > 1 {
            let upper = layers
                .last()
                .unwrap()
                .chunks_exact(2)
                .map(|p| parent(p[0], p[1]))
                .collect();
            layers.push(upper);
        }
        Tree { layers }
    }
    pub(super) fn row_root(&self, cols: &[Vec<Element>]) -> Hash {
        self.tree(cols).root()
    }
    pub(super) fn authenticate<const W: usize>(
        &self,
        n: usize,
        root: Hash,
        rows: &BTreeMap<usize, [Element; W]>,
        input: &mut &[u8],
    ) -> Result<(), String> {
        if self.recover_root(n, rows, input)? != root {
            return Err("Merkle authentication failed".into());
        }
        Ok(())
    }

    pub(super) fn recover_root<const W: usize>(
        &self,
        n: usize,
        rows: &BTreeMap<usize, [Element; W]>,
        input: &mut &[u8],
    ) -> Result<Hash, String> {
        if !n.is_power_of_two() || rows.is_empty() || rows.keys().any(|&i| i >= n) {
            return Err("invalid Merkle query set".into());
        }
        let mut nodes: BTreeMap<_, _> = rows
            .iter()
            .map(|(&i, row)| (i, self.leaf(n, i, row.iter().copied())))
            .collect();
        for _ in 0..n.ilog2() {
            let mut upper = BTreeMap::new();
            for (&i, &value) in &nodes {
                if i & 1 == 1 && nodes.contains_key(&(i ^ 1)) {
                    continue;
                }
                let other = match nodes.get(&(i ^ 1)) {
                    Some(&x) => x,
                    None => Hash::from_bytes(take(input)?),
                };
                let digest = if i & 1 == 0 {
                    parent(value, other)
                } else {
                    parent(other, value)
                };
                upper.insert(i / 2, digest);
            }
            nodes = upper;
        }
        Ok(nodes[&0])
    }
}

#[test]
fn every_nonempty_batch_at_depth_three() {
    let field = Field::select(&[14; 32]).unwrap();
    let cols: [Vec<_>; 2] =
        std::array::from_fn(|j| (0..8).map(|i| field.encode(10 * j as u128 + i)).collect());
    let tree = field.tree(&cols);
    for mask in 1..256 {
        let indices: BTreeSet<_> = (0..8).filter(|i| mask & (1 << i) != 0).collect();
        let mut rows: BTreeMap<_, _> = indices
            .iter()
            .map(|&i| (i, [cols[0][i], cols[1][i]]))
            .collect();
        let mut proof = Vec::new();
        tree.open(indices, &mut proof);
        let mut input = proof.as_slice();
        field
            .authenticate(8, tree.root(), &rows, &mut input)
            .unwrap();
        assert!(input.is_empty());
        if !proof.is_empty() {
            proof[0] ^= 1;
            assert!(field
                .authenticate(8, tree.root(), &rows, &mut proof.as_slice())
                .is_err());
            proof[0] ^= 1;
        }
        rows.first_entry().unwrap().get_mut().swap(0, 1);
        assert!(field
            .authenticate(8, tree.root(), &rows, &mut proof.as_slice())
            .is_err());
    }
}
