//! Radix-two, rate-1/2 FRI for a committed evaluation vector.
//! Batch openings use one transcript and a fixed number of draws.
//! The first layer is bound to the five arithmetic columns by composition.
use super::{
    merkle::{take, Tree},
    Element, Field, ZERO,
};
use crate::plan::Layout;
use blake3::{Hash, Hasher};
use std::collections::{BTreeMap, BTreeSet};

// No.Proximity.draws512 bounds only the final path-sampling error
// under its distance and regularity hypotheses. Keep this parameter in
// the transcript and statement so changing it cannot downgrade a claim.
const DRAWS: usize = 512;

// The count in a residual claim is part of the commitment. Absorb the
// tagged root everywhere an expanded trace used the bare table root,
// starting with the outside point. This also binds a zero-row trace.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Trace {
    Expanded,
    Residual(usize),
}

impl Trace {
    pub(crate) fn new(layout: Layout, rows: usize) -> Self {
        match layout {
            Layout::Expanded => Self::Expanded,
            Layout::Residual => Self::Residual(rows),
        }
    }

    pub(crate) fn layout(self) -> Layout {
        match self {
            Self::Expanded => Layout::Expanded,
            Self::Residual(_) => Layout::Residual,
        }
    }

    pub(super) fn commitment(self, integer: [u8; 32], raw: Hash) -> Hash {
        match self {
            Self::Expanded => raw,
            Self::Residual(active) => {
                let mut h = Hasher::new();
                h.update(b"No/trace/residual/v1");
                h.update(&integer);
                h.update(&(active as u64).to_le_bytes());
                h.update(raw.as_bytes());
                h.finalize()
            }
        }
    }
}

// The verifier pins this header independently of the proof bytes.
#[derive(Clone, Copy)]
pub(crate) struct Public {
    pub trace: Trace,
    pub size: usize,
    pub table: Hash,
    pub initial: Hash,
}

impl Public {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        let fields: Vec<_> = text.split(':').collect();
        let (trace, size, table, initial) = match fields.as_slice() {
            ["NO-FRI-4", size, _, table, initial] => (Trace::Expanded, size, table, initial),
            ["NO-FRI-5", active, size, _, table, initial] => {
                let used = active.parse().map_err(|_| "invalid active row count")?;
                (Trace::Residual(used), size, table, initial)
            }
            _ => return Err("invalid FRI statement".into()),
        };
        let size: usize = size.parse().map_err(|_| "invalid FRI length")?;
        if !(8..=1 << 17).contains(&size) || !size.is_power_of_two() {
            return Err("invalid FRI size".into());
        }
        if let Trace::Residual(active) = trace {
            if active > size / 4 || active.next_power_of_two().max(2) != size / 4 {
                return Err("wrong public trace length".into());
            }
        }
        let public = Self {
            trace,
            size,
            table: Hash::from_hex(table).map_err(|_| "invalid table commitment")?,
            initial: Hash::from_hex(initial).map_err(|_| "invalid FRI commitment")?,
        };
        if public.external() != text {
            return Err("noncanonical FRI statement".into());
        }
        Ok(public)
    }

    pub(super) fn external(&self) -> String {
        let tag = match self.trace {
            Trace::Expanded => "NO-FRI-4".to_string(),
            Trace::Residual(used) => format!("NO-FRI-5:{used}"),
        };
        format!(
            "{tag}:{}:{DRAWS}:{}:{}",
            self.size, self.table, self.initial
        )
    }
}

// A power-of-two degree bound (exclusive) halves exactly at every round.
#[derive(Clone, Copy)]
pub(super) struct Statement {
    pub public: Public,
    pub integer: [u8; 32],
    pub openings: [Element; 5],
    pub shift: Element,
}

// A commitment and the exact ordered evaluations it authenticates travel
// together from the initial statement through batched opening.
pub(super) struct Layer {
    evals: Vec<Element>,
    tree: Tree,
}

impl Layer {
    pub(super) fn root(&self) -> Hash {
        self.tree.root()
    }
}

impl Statement {
    fn start(&self, field: &Field) -> Result<Hasher, String> {
        if !self.public.size.is_power_of_two()
            || !(4..=1 << 30).contains(&self.public.size)
            || self.shift == ZERO
        {
            return Err("invalid FRI domain".into());
        }
        let mut h = Hasher::new();
        h.update(b"No/fri/radix2/half/v4");
        h.update(&self.integer);
        for limb in field.q {
            h.update(&limb.to_le_bytes());
        }
        h.update(&field.bytes(self.shift));
        h.update(&(self.public.size as u64).to_le_bytes());
        h.update(&(DRAWS as u64).to_le_bytes());
        h.update(self.public.table.as_bytes());
        for value in self.openings {
            h.update(&field.bytes(value));
        }
        h.update(self.public.initial.as_bytes());
        Ok(h)
    }
}

// Commit to the terminal constant before deriving any sampled indices.
// The domain size is a power of two, so masking is uniform.
fn queries(h: &Hasher, size: usize) -> BTreeSet<usize> {
    let mut stream = h.finalize_xof();
    let mut indices = BTreeSet::new();
    for _ in 0..DRAWS {
        let mut b = [0; 4];
        stream.fill(&mut b);
        indices.insert(u32::from_le_bytes(b) as usize & (size / 2 - 1));
    }
    indices
}

fn paired(indices: &BTreeSet<usize>, n: usize) -> BTreeSet<usize> {
    indices
        .iter()
        .flat_map(|i| [i % (n / 2), i % (n / 2) + n / 2])
        .collect()
}

impl Field {
    pub(super) fn coset_shift(&self, size: usize) -> Element {
        let mut shift = self.encode(2);
        while self.pow(shift, size as u128) == self.one {
            shift = self.add(shift, self.one);
        }
        shift
    }

    // This protocol fixes four extension points per original trace row.
    // The selected prime and shift follow from the pinned root and length.
    pub(crate) fn verify_quotient_fri(
        &self,
        integer: [u8; 32],
        public: Public,
        proof: &[u8],
        expected: Option<super::Projection<'_>>,
    ) -> Result<(), String> {
        let size = public.size;
        let mut input = proof;
        let mut openings = [ZERO; 5];
        for value in &mut openings {
            *value = self.read_cell(&mut input)?;
        }
        let claim = Statement {
            openings,
            integer,
            public,
            shift: self.coset_shift(size),
        };
        if let Some(query) = expected {
            let z = self.outside_point(integer, public.table, size, claim.shift)?;
            if query.evaluate(self, size / 4, z)? != openings {
                return Err("out-of-domain opening disagrees with committed rows".into());
            }
        }
        let domain = self.query_domain(size);
        let cells = self.verify_layers(claim, &domain, &mut input)?;
        self.verify_composition(claim, &domain, &cells, &mut input)?;
        if !input.is_empty() {
            return Err("trailing FRI proof bytes".into());
        }
        Ok(())
    }

    fn draw_fold(&self, h: &mut Hasher) -> Element {
        let beta = self.challenge(h);
        h.update(&self.bytes(beta));
        beta
    }

    pub(super) fn commit_layer(&self, evals: Vec<Element>) -> Layer {
        let tree = self.tree(std::slice::from_ref(&evals));
        Layer { evals, tree }
    }

    pub(super) fn prove_fri(
        &self,
        statement: Statement,
        mut layer: Layer,
    ) -> Result<(Vec<u8>, BTreeSet<usize>), String> {
        let mut h = statement.start(self)?;
        if layer.evals.len() != statement.public.size {
            return Err("wrong FRI length".into());
        }
        if layer.root() != statement.public.initial {
            return Err("incorrect initial FRI commitment".into());
        }
        let mut proof = Vec::new();
        for x in statement.openings {
            proof.extend(self.bytes(x));
        }
        let mut layers = Vec::new();
        let mut inv_shift = self.inverse(statement.shift);
        // The initial root is already in the public statement. Only
        // subsequent nonterminal roots travel in the proof itself.
        let terminal = loop {
            let beta = self.draw_fold(&mut h);
            let next = self.fold_evals(&layer.evals, beta, inv_shift);
            layers.push(layer);
            if next.len() == 2 {
                if next[0] != next[1] {
                    return Err("nonconstant FRI terminal".into());
                }
                break self.bytes(next[0]);
            }
            layer = self.commit_layer(next);
            let root = layer.root();
            proof.extend(root.as_bytes());
            h.update(root.as_bytes());
            inv_shift = self.mul(inv_shift, inv_shift);
        };
        proof.extend(terminal);
        h.update(&terminal);
        let picked = queries(&h, statement.public.size);
        for layer in layers {
            let indices = paired(&picked, layer.evals.len());
            for &i in &indices {
                proof.extend(self.bytes(layer.evals[i]));
            }
            layer.tree.open(indices, &mut proof);
        }
        Ok((proof, paired(&picked, statement.public.size)))
    }

    // The only inputs are the public statement, the field and proof bytes.
    fn verify_layers(
        &self,
        statement: Statement,
        domain: &super::deep::QueryDomain<'_>,
        input: &mut &[u8],
    ) -> Result<BTreeMap<usize, [Element; 1]>, String> {
        let mut h = statement.start(self)?;
        let mut rounds = Vec::new();
        let mut n = statement.public.size;
        while n > 2 {
            let root = if rounds.is_empty() {
                statement.public.initial
            } else {
                let bytes = take(input)?;
                h.update(&bytes);
                Hash::from_bytes(bytes)
            };
            rounds.push((n, root, self.draw_fold(&mut h)));
            n /= 2;
        }
        let terminal = self.read_cell(input)?;
        h.update(&self.bytes(terminal));
        let picked = queries(&h, statement.public.size);
        let half = self.inverse(self.encode(2));
        let mut inv_shift = self.inverse(statement.shift);
        let mut expected = BTreeMap::new();
        let mut first = BTreeMap::new();
        for (n, root, beta) in rounds {
            let mut rows = BTreeMap::new();
            for i in paired(&picked, n) {
                rows.insert(i, [self.read_cell(input)?]);
            }
            self.authenticate(n, root, &rows, input)?;
            for (i, x) in expected {
                if rows.get(&i) != Some(&[x]) {
                    return Err("inconsistent FRI fold".into());
                }
            }
            expected = BTreeMap::new();
            // Read authenticated pairs in descending index order so that
            // n - i advances, giving inv_shift * g^(n-i) at each pair.
            let mut inverse = domain.ordered_points(n, inv_shift);
            for (&i, &[a]) in rows.range(..n / 2).rev() {
                let b = rows[&(i + n / 2)][0];
                let inv_x = inverse(n - i)?;
                let even = self.mul(half, self.add(a, b));
                let odd = self.mul(self.mul(half, inv_x), self.sub(a, b));
                expected.insert(i, self.add(even, self.mul(beta, odd)));
            }
            if n == statement.public.size {
                first = rows;
            }
            inv_shift = self.mul(inv_shift, inv_shift);
        }
        if expected.values().any(|x| *x != terminal) {
            return Err("incorrect FRI endpoint".into());
        }
        Ok(first)
    }
    #[cfg(test)]
    fn verify_fri(&self, statement: Statement, mut input: &[u8]) -> Result<(), String> {
        for x in statement.openings {
            if x != self.read_cell(&mut input)? {
                return Err("changed trace opening".into());
            }
        }
        self.verify_layers(
            statement,
            &self.query_domain(statement.public.size),
            &mut input,
        )?;
        if !input.is_empty() {
            return Err("extra test data".into());
        }
        Ok(())
    }
}

#[test]
fn separate_verifier_and_canonical_openings() {
    let integer = [63; 32];
    let f = Field::select(&integer).unwrap();
    for size in [4, 8, 128, 4096] {
        let shift = f.encode(7);
        let mut data = vec![ZERO; size];
        for (i, x) in data[..size / 2].iter_mut().enumerate() {
            *x = f.mul(f.encode(i as u128 + 1), f.pow(shift, i as u128));
        }
        f.fft(&mut data, false);
        let statement = Statement {
            integer,
            openings: [ZERO; 5],
            public: Public {
                trace: Trace::Expanded,
                table: blake3::hash(b"public table"),
                initial: f.row_root(std::slice::from_ref(&data)),
                size,
            },
            shift,
        };
        let (mut proof, _) = f
            .prove_fri(statement, f.commit_layer(data.clone()))
            .unwrap();
        f.verify_fri(statement, &proof).unwrap();
        for pos in [0, proof.len() / 2, proof.len() - 1] {
            proof[pos] ^= 1;
            assert!(f.verify_fri(statement, &proof).is_err());
            proof[pos] ^= 1;
        }
        for len in [0, 1, 31, proof.len() - 1] {
            assert!(f.verify_fri(statement, &proof[..len]).is_err());
        }
        let other = Statement {
            public: Public {
                table: blake3::hash(b"different"),
                ..statement.public
            },
            ..statement
        };
        assert!(f.verify_fri(other, &proof).is_err());
        proof.push(0);
        assert!(f.verify_fri(statement, &proof).is_err());
        let valid = f.commit_layer(data.clone());
        data[0] = f.add(data[0], f.one);
        let changed = Statement {
            public: Public {
                initial: f.row_root(std::slice::from_ref(&data)),
                ..statement.public
            },
            ..statement
        };
        // Correct evaluations for a different first root must be rejected
        // even when their degree is valid under every folding challenge.
        assert!(f.prove_fri(changed, valid).is_err());
        assert!(f.prove_fri(changed, f.commit_layer(data)).is_err());
    }
}
