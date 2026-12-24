//! Batch the quotient and five trace columns at the common degree bound.
//! The table commitment precedes all ten independent mixing challenges.
use super::{fri::Statement, Element, Field, ZERO};
use std::collections::BTreeMap;

pub(super) struct Mix {
    weights: [[Element; 2]; 5],
    powers: [Element; 4],
    inverse: [Element; 4],
}

impl Field {
    pub(super) fn mix_parameters(
        &self,
        integer: [u8; 32],
        table: blake3::Hash,
        size: usize,
        shift: Element,
    ) -> Mix {
        let mut h = blake3::Hasher::new();
        h.update(b"No/quotient/mix/v1");
        h.update(&integer);
        for limb in self.q {
            h.update(&limb.to_le_bytes());
        }
        h.update(table.as_bytes());
        h.update(&(size as u64).to_le_bytes());
        h.update(&self.bytes(shift));
        let mut weights = [[ZERO; 2]; 5];
        for (i, a) in weights.iter_mut().flatten().enumerate() {
            *a = self.challenge(h.clone().update(&[i as u8]));
        }
        // On a 4n point coset X^n cycles through four values.
        let mut fourth = self.root;
        for _ in 2..128 {
            fourth = self.mul(fourth, fourth);
        }
        let mut power = self.pow(shift, (size / 4) as u128);
        let powers = std::array::from_fn(|_| {
            let value = power;
            power = self.mul(power, fourth);
            value
        });
        let inverse = powers.map(|v| self.inverse(self.sub(v, self.one)));
        Mix {
            weights,
            powers,
            inverse,
        }
    }

    pub(super) fn compose_row(&self, mix: &Mix, i: usize, row: [Element; 5]) -> (Element, Element) {
        let [x, y, z, add, mul] = row;
        let sum = self.mul(add, self.sub(self.add(x, y), z));
        let prod = self.mul(mul, self.sub(self.mul(x, y), z));
        let q = self.mul(self.add(sum, prod), mix.inverse[i % 4]);
        let mut blended = q;
        for (v, [a, b]) in row.into_iter().zip(mix.weights) {
            let factor = self.add(a, self.mul(b, mix.powers[i % 4]));
            blended = self.add(blended, self.mul(factor, v));
        }
        (q, blended)
    }

    pub(super) fn verify_composition(
        &self,
        statement: Statement,
        cells: &BTreeMap<usize, [Element; 1]>,
        input: &mut &[u8],
    ) -> Result<(), String> {
        let mut rows = BTreeMap::new();
        for &i in cells.keys() {
            let mut row = [ZERO; 5];
            for value in &mut row {
                *value = self.read_cell(input)?;
            }
            rows.insert(i, row);
        }
        self.authenticate(statement.size, statement.table, &rows, input)?;
        let mix = self.mix_parameters(
            statement.integer,
            statement.table,
            statement.size,
            statement.shift,
        );
        for (i, row) in rows {
            let (_, value) = self.compose_row(&mix, i, row);
            if cells[&i][0] != value {
                return Err("quotient composition mismatch".into());
            }
        }
        Ok(())
    }
}

#[test]
fn authentic_but_unrelated_column() {
    let integer = [78; 32];
    let f = Field::select(&integer).unwrap();
    let size = 512;
    let table = [
        vec![f.one; size],
        vec![f.one; size],
        vec![f.encode(2); size],
        vec![f.one; size],
        vec![ZERO; size],
    ];
    let tree = f.tree(&table);
    let evals = vec![ZERO; size];
    let statement = Statement {
        integer,
        size,
        shift: f.coset_shift(size),
        table: tree.root(),
        initial: f.row_root(std::slice::from_ref(&evals)),
    };
    // All arithmetic rows satisfy 1+1=2. Zero is also a low-degree
    // polynomial, but it is not the committed table's mixed column.
    let (mut proof, indices) = f.prove_fri(statement, evals).unwrap();
    for &i in &indices {
        for col in &table {
            proof.extend(f.bytes(col[i]));
        }
    }
    tree.open(indices, &mut proof);
    assert_eq!(
        f.verify_quotient_fri(integer, &statement.external(), &proof)
            .unwrap_err(),
        "quotient composition mismatch"
    );
}

#[test]
fn four_denominators_match_direct_coset_evaluation() {
    let integer = [29; 32];
    let f = Field::select(&integer).unwrap();
    let size = 256usize;
    let n = size / 4;
    let shift = f.coset_shift(size);
    let mix = f.mix_parameters(integer, blake3::hash(b"rows"), size, shift);
    let mut root = f.root;
    for _ in size.ilog2()..128 {
        root = f.mul(root, root);
    }
    let mut x = shift;
    for i in 0..size {
        let row = [x, f.one, f.encode(3), f.one, f.encode(5)];
        let (q, blend) = f.compose_row(&mix, i, row);
        let xn = f.pow(x, n as u128);
        let numerator = f.sub(f.mul(f.encode(6), x), f.encode(17));
        assert_eq!(f.mul(q, f.sub(xn, f.one)), numerator);
        let mut expected = q;
        for (v, [a, b]) in row.into_iter().zip(mix.weights) {
            expected = f.add(expected, f.mul(v, a));
            expected = f.add(expected, f.mul(f.mul(xn, v), b));
        }
        assert_eq!(expected, blend);
        x = f.mul(x, root);
    }
}
