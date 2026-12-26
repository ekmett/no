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
    const TAG: &[u8] = b"No/merkle/node/v1";
    let mut bytes = [0; TAG.len() + 64];
    let (tag, children) = bytes.split_at_mut(TAG.len());
    tag.copy_from_slice(TAG);
    children[..32].copy_from_slice(left.as_bytes());
    children[32..].copy_from_slice(right.as_bytes());
    blake3::hash(&bytes)
}

// The two fields share tree shape, traversal and sibling encoding.
// Each codec supplies its own tagged leaf prefix and canonical cells.
pub(super) trait Codec<T>: Copy {
    fn prefix(self, width_hint: usize) -> Vec<u8>;
    fn append(self, value: T, out: &mut Vec<u8>);
}

impl Codec<Element> for &Field {
    fn prefix(self, width_hint: usize) -> Vec<u8> {
        const TAG: &[u8] = b"No/merkle/row/v1";
        let mut bytes = Vec::with_capacity(TAG.len() + 32 + 24 + width_hint * 32);
        bytes.extend_from_slice(TAG);
        for limb in self.q {
            bytes.extend(limb.to_le_bytes());
        }
        bytes
    }

    fn append(self, value: Element, out: &mut Vec<u8>) {
        out.extend(self.bytes(value));
    }
}

// One row buffer per pass over a tree. Its prefix binds the original
// field and domain even when rebuilding a sibling. The width hint
// only reserves space. Each leaf commits to the actual row length.
struct Leaves<C> {
    field: C,
    bytes: Vec<u8>,
}

impl<C> Leaves<C> {
    fn new<T>(field: C, n: usize, width_hint: usize) -> Self
    where
        C: Codec<T>,
    {
        let mut bytes = field.prefix(width_hint);
        bytes.extend((n as u64).to_le_bytes());
        Self { field, bytes }
    }

    fn leaf<T>(&mut self, i: usize, row: impl ExactSizeIterator<Item = T>) -> Hash
    where
        C: Codec<T>,
    {
        let prefix = self.bytes.len();
        self.bytes.extend((row.len() as u64).to_le_bytes());
        self.bytes.extend((i as u64).to_le_bytes());
        for x in row {
            self.field.append(x, &mut self.bytes);
        }
        let hash = blake3::hash(&self.bytes);
        self.bytes.truncate(prefix);
        hash
    }

    fn subtree<T: Copy>(&mut self, cols: &[Vec<T>], start: usize, height: u32) -> Hash
    where
        C: Codec<T>,
    {
        if height == 0 {
            self.leaf(start, cols.iter().map(|c| c[start]))
        } else {
            parent(
                self.subtree(cols, start, height - 1),
                self.subtree(cols, start + (1 << (height - 1)), height - 1),
            )
        }
    }
}

// Cache subtrees of four rows and larger. Per queried row this bounds
// reconstruction by three leaf hashes and one parent, at any tree size.
// All columns and all FRI layers use the same rule.
const REBUILD_LEVELS: u32 = 2;

pub(super) type Tree<'a, const W: usize> = RowTree<&'a Field, Element, W>;

pub(super) struct RowTree<C, T, const W: usize> {
    field: C,
    columns: [Vec<T>; W],
    layers: Vec<Vec<Hash>>,
}

impl<T: Copy, C: Codec<T>, const W: usize> RowTree<C, T, W> {
    pub(super) fn build(field: C, columns: [Vec<T>; W]) -> Self {
        let layers = levels(field, &columns);
        Self {
            field,
            columns,
            layers,
        }
    }

    pub(super) fn root(&self) -> Hash {
        self.layers.last().unwrap()[0]
    }
    pub(super) fn row(&self, i: usize) -> [T; W] {
        std::array::from_fn(|j| self.columns[j][i])
    }

    // Cells come first, then missing siblings in level and row order.
    // Consuming the tree releases its rows before the verifier self-check.
    pub(super) fn open(self, indices: BTreeSet<usize>, out: &mut Vec<u8>) {
        for &i in &indices {
            for col in &self.columns {
                self.field.append(col[i], out);
            }
        }
        self.open_path(indices, out);
    }

    fn open_path(&self, mut indices: BTreeSet<usize>, out: &mut Vec<u8>) {
        let n = self.columns[0].len();
        let mut leaves = Leaves::new::<T>(self.field, n, W);
        let height = n.ilog2();
        for level in 0..height {
            for &i in &indices {
                let j = i ^ 1;
                if !indices.contains(&j) {
                    let sibling = if level < REBUILD_LEVELS {
                        leaves.subtree(&self.columns, j << level, level)
                    } else {
                        self.layers[(level - REBUILD_LEVELS) as usize][j]
                    };
                    out.extend(sibling.as_bytes());
                }
            }
            indices = indices.iter().map(|i| i / 2).collect();
        }
    }
}

impl<C, T> RowTree<C, T, 1> {
    pub(super) fn evals(&self) -> &[T] {
        &self.columns[0]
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
    pub(super) fn tree<const W: usize>(&self, columns: [Vec<Element>; W]) -> Tree<'_, W> {
        RowTree::build(self, columns)
    }
    pub(super) fn row_root(&self, cols: &[Vec<Element>]) -> Hash {
        levels(self, cols).last().unwrap()[0]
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
        recover(self, n, rows, input)
    }
}

fn levels<T: Copy>(field: impl Codec<T>, cols: &[Vec<T>]) -> Vec<Vec<Hash>> {
    let n = cols[0].len();
    assert!(n.is_power_of_two() && cols.iter().all(|c| c.len() == n));
    let skip = n.ilog2().min(REBUILD_LEVELS);
    let mut leaves = Leaves::new::<T>(field, n, cols.len());
    let lowest: Vec<_> = (0..(n >> skip))
        .map(|i| leaves.subtree(cols, i << skip, skip))
        .collect();
    let mut layers = vec![lowest];
    while layers.last().unwrap().len() > 1 {
        let upper = layers
            .last()
            .unwrap()
            .chunks_exact(2)
            .map(|p| parent(p[0], p[1]))
            .collect();
        layers.push(upper);
    }
    layers
}

pub(super) fn recover<T: Copy, const W: usize>(
    field: impl Codec<T>,
    n: usize,
    rows: &BTreeMap<usize, [T; W]>,
    input: &mut &[u8],
) -> Result<Hash, String> {
    if !n.is_power_of_two() || rows.is_empty() || rows.keys().any(|&i| i >= n) {
        return Err("invalid Merkle query set".into());
    }
    let mut leaves = Leaves::new::<T>(field, n, W);
    let mut nodes: BTreeMap<_, _> = rows
        .iter()
        .map(|(&i, row)| (i, leaves.leaf(i, row.iter().copied())))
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

// Reference path scans every pair left to right, including unrequested
// subtrees. It has no retention cut and no sparse index projection.
#[cfg(test)]
fn materialized(
    field: &Field,
    cols: &[Vec<Element>],
    indices: &BTreeSet<usize>,
) -> (Hash, Vec<u8>) {
    let n = cols[0].len();
    let mut leaves = Leaves::new(field, n, cols.len());
    let mut layer: Vec<_> = (0..n)
        .map(|i| {
            (
                leaves.leaf(i, cols.iter().map(|col| col[i])),
                indices.contains(&i),
            )
        })
        .collect();
    let mut path = Vec::new();
    while layer.len() > 1 {
        layer = layer
            .chunks_exact(2)
            .map(|pair| {
                let (a, left) = pair[0];
                let (b, right) = pair[1];
                if left != right {
                    let sibling = if left { b } else { a };
                    path.extend(sibling.as_bytes());
                }
                (parent(a, b), left || right)
            })
            .collect();
    }
    (layer[0].0, path)
}

// Independent, streaming definition of both tagged input sequences.
#[test]
fn packed_hashes_match_incremental_updates() {
    let field = Field::select(&[23; 32]).unwrap();
    let n = 1024;
    let mut left = blake3::hash(b"left");
    let mut leaves = Leaves::new(&field, n, 5);
    for width in [1, 2, 5, 29, 30, 1] {
        for i in [0, n - 1, 3, 0] {
            let row = (0..width).map(|j| field.encode((i + j) as u128));
            let mut h = blake3::Hasher::new();
            h.update(b"No/merkle/row/v1");
            for limb in field.q {
                h.update(&limb.to_le_bytes());
            }
            for word in [n, row.len(), i] {
                h.update(&(word as u64).to_le_bytes());
            }
            for x in row.clone() {
                h.update(&field.bytes(x));
            }
            let right = leaves.leaf(i, row);
            assert_eq!(right, h.finalize());

            let mut h = blake3::Hasher::new();
            h.update(b"No/merkle/node/v1");
            h.update(left.as_bytes());
            h.update(right.as_bytes());
            assert_eq!(parent(left, right), h.finalize());
            left = right;
        }
    }
}

#[test]
fn canonical_paths_for_complete_and_sparse_batches() {
    let field = Field::select(&[14; 32]).unwrap();
    for n in [1, 2, 4, 8, 1024] {
        let cols: [Vec<_>; 2] = std::array::from_fn(|j| {
            (0..n)
                .map(|i| field.encode(10 * j as u128 + i as u128))
                .collect()
        });
        let tree = field.tree(cols.clone());
        let check = |indices: BTreeSet<usize>| {
            let (root, expected) = materialized(&field, &cols, &indices);
            let mut rows: BTreeMap<_, _> = indices
                .iter()
                .map(|&i| (i, [cols[0][i], cols[1][i]]))
                .collect();
            let mut proof = Vec::new();
            tree.open_path(indices, &mut proof);
            assert_eq!(tree.root(), root);
            assert_eq!(proof, expected);
            proof.push(42);
            let mut input = proof.as_slice();
            field.authenticate(n, root, &rows, &mut input).unwrap();
            assert_eq!(input, &[42]);
            proof.pop();
            if !proof.is_empty() {
                proof[0] ^= 1;
                assert!(field
                    .authenticate(n, root, &rows, &mut proof.as_slice())
                    .is_err());
                proof[0] ^= 1;
            }
            rows.first_entry().unwrap().get_mut().swap(0, 1);
            assert!(field
                .authenticate(n, root, &rows, &mut proof.as_slice())
                .is_err());
        };
        if n <= 8 {
            for mask in 1..1 << n {
                check((0..n).filter(|i| mask & (1 << i) != 0).collect());
            }
        } else {
            check([0, 1, 4, 6, n / 2, n - 1].into_iter().collect());
            check((0..n).step_by(4).collect());
            check((0..n).collect());
        }
    }
}
