//! Batch the quotient and five trace columns at the common degree bound.
//! The table commitment precedes all fifteen independent mixing challenges.
use super::{fold::Sampler, fri::Statement, Element, Field, ZERO};
use std::collections::BTreeMap;

pub(super) struct Mix {
    pub(super) weights: [[Element; 3]; 5],
    pub(super) openings: [Element; 5],
    pub(super) powers: [Element; 4],
    pub(super) inverse: [Element; 4],
}

impl Field {
    pub(super) fn mix_parameters(
        &self,
        sampler: Sampler,
        integer: [u8; 32],
        table: blake3::Hash,
        size: usize,
        shift: Element,
        openings: [Element; 5],
    ) -> Result<Mix, String> {
        let mut h = blake3::Hasher::new();
        h.update(b"No/quotient/mix/v2");
        h.update(&integer);
        for limb in self.q {
            h.update(&limb.to_le_bytes());
        }
        h.update(table.as_bytes());
        h.update(&(size as u64).to_le_bytes());
        h.update(&self.bytes(shift));
        for value in openings {
            h.update(&self.bytes(value));
        }
        let mut weights = [[ZERO; 3]; 5];
        for (i, a) in weights.iter_mut().flatten().enumerate() {
            *a = sampler.draw(self, h.clone().update(&[i as u8]))?;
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
        Ok(Mix {
            openings,
            weights,
            powers,
            inverse,
        })
    }

    pub(super) fn compose_row(
        &self,
        mix: &Mix,
        i: usize,
        row: [Element; 5],
        inv: Element,
    ) -> (Element, Element) {
        let [x, y, z, add, mul] = row;
        let sum = self.mul(add, self.sub(self.add(x, y), z));
        let prod = self.mul(mul, self.sub(self.mul(x, y), z));
        let q = self.mul(self.add(sum, prod), mix.inverse[i % 4]);
        let mut blended = q;
        for ((v, [a, b, c]), at_z) in row.into_iter().zip(mix.weights).zip(mix.openings) {
            let factor = self.add(a, self.mul(b, mix.powers[i % 4]));
            blended = self.add(blended, self.mul(factor, v));
            let divided = self.mul(self.sub(v, at_z), inv);
            blended = self.add(blended, self.mul(c, divided));
        }
        (q, blended)
    }

    pub(super) fn verify_composition(
        &self,
        statement: Statement,
        domain: &super::deep::QueryDomain<'_>,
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
        let raw = self.recover_root(statement.public.size, &rows, input)?;
        if statement.public.trace.commitment(statement.integer, raw) != statement.public.table {
            return Err("Merkle authentication failed".into());
        }
        let mix = self.mix_parameters(
            statement.sampler,
            statement.integer,
            statement.public.table,
            statement.public.size,
            statement.shift,
            statement.openings,
        )?;
        let z = self.outside_point(
            statement.sampler,
            statement.integer,
            statement.public.table,
            statement.public.size,
            statement.shift,
        )?;
        let mut point = domain.ordered_points(statement.public.size, statement.shift);
        let mut inverses = Vec::with_capacity(rows.len());
        for &i in rows.keys() {
            inverses.push(self.sub(point(i)?, z));
        }
        self.invert_all(&mut inverses)?;
        for ((i, row), inv) in rows.into_iter().zip(inverses) {
            let (_, value) = self.compose_row(&mix, i, row, inv);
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
    let tree = f.tree(table);
    let evals = vec![ZERO; size];
    let statement = Statement {
        sampler: Sampler::Legacy,
        integer,
        openings: [f.one, f.one, f.encode(2), f.one, ZERO],
        shift: f.coset_shift(size),
        public: super::Public {
            trace: super::Trace::Expanded,
            size,
            table: tree.root(),
            initial: f.row_root(std::slice::from_ref(&evals)),
        },
    };
    // All arithmetic rows satisfy 1+1=2. Zero is also a low-degree
    // polynomial, but it is not the committed table's mixed column.
    let (mut proof, indices, _) = f.prove_fri(statement, f.tree([evals])).unwrap();
    tree.open(indices, &mut proof);
    assert_eq!(
        f.verify_quotient_fri(integer, statement.public, &proof, None)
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
    let root_hash = blake3::hash(b"rows");
    let z = f
        .outside_point(Sampler::Legacy, integer, root_hash, size, shift)
        .unwrap();
    let mix = f
        .mix_parameters(
            Sampler::Legacy,
            integer,
            root_hash,
            size,
            shift,
            [z, f.one, f.encode(3), f.one, f.encode(5)],
        )
        .unwrap();
    let mut root = f.root;
    for _ in size.ilog2()..128 {
        root = f.mul(root, root);
    }
    let mut x = shift;
    for i in 0..size {
        let row = [x, f.one, f.encode(3), f.one, f.encode(5)];
        let (q, blend) = f.compose_row(&mix, i, row, f.inverse(f.sub(x, z)));
        let xn = f.pow(x, n as u128);
        let numerator = f.sub(f.mul(f.encode(6), x), f.encode(17));
        assert_eq!(f.mul(q, f.sub(xn, f.one)), numerator);
        let mut expected = f.add(q, mix.weights[0][2]);
        for (v, [a, b, _]) in row.into_iter().zip(mix.weights) {
            expected = f.add(expected, f.mul(v, a));
            expected = f.add(expected, f.mul(f.mul(xn, v), b));
        }
        assert_eq!(expected, blend);
        x = f.mul(x, root);
    }
}

#[test]
fn product_cut_preserves_the_constraint_quotient() -> Result<(), String> {
    let integer = [0x32; 32];
    let f = Field::select(&integer)?;
    for n in [2, 4, 16] {
        let mut table: super::Table = std::array::from_fn(|_| Vec::new());
        let mut products = Vec::new();
        for i in 0..n {
            let x = f.encode((i + 1) as u128);
            let y = f.encode((2 * i + 3) as u128);
            let p = f.mul(x, y);
            products.push(p);
            let row = match i % 3 {
                0 => [x, y, f.add(x, y), f.one, ZERO],
                1 => [x, y, p, ZERO, f.one],
                _ => [x, y, x, ZERO, ZERO],
            };
            for (col, value) in table.iter_mut().zip(row) {
                col.push(value);
            }
        }
        // P interpolates the pointwise products on every trace root.
        f.fft(&mut products, true);
        let size = 4 * n;
        let shift = f.coset_shift(size);
        let mut extended = table.clone();
        f.extend(&mut extended, shift)?;
        let tree = f.tree(extended);
        let point = f.outside_point(Sampler::Legacy, integer, tree.root(), size, shift)?;
        let eval = |col: &[Element], t| col.iter().rev().fold(ZERO, |v, &c| f.add(c, f.mul(t, v)));
        let openings = table.map(|mut col| {
            f.fft(&mut col, true);
            eval(&col, point)
        });
        let mix = f.mix_parameters(Sampler::Legacy, integer, tree.root(), size, shift, openings)?;
        let mut cut = Vec::new();
        let mut rest = Vec::new();
        let mut full = Vec::new();
        let mut blended = Vec::new();
        for (i, t) in f.points(size, shift).enumerate() {
            let row @ [x, y, z, a, m] = tree.row(i);
            let (q, mix_value) = f.compose_row(&mix, i, row, f.inverse(f.sub(t, point)));
            let inv = f.inverse(f.sub(f.pow(t, n as u128), f.one));
            let p = eval(&products, t);
            let d = f.mul(f.sub(f.mul(x, y), p), inv);
            let sum = f.mul(a, f.sub(f.add(x, y), z));
            let r = f.mul(f.add(sum, f.mul(m, f.sub(p, z))), inv);
            assert_eq!(q, f.add(r, f.mul(m, d)));
            cut.push(d);
            rest.push(r);
            full.push(q);
            blended.push(mix_value);
        }
        assert_ne!(rest, full);
        // Inverse transforms retain the coset scaling of each coefficient.
        for (mut column, degree) in [
            (cut, n - 2),
            (rest, n - 2),
            (full, 2 * n - 3),
            (blended, 2 * n - 1),
        ] {
            f.fft(&mut column, true);
            assert!(column[degree + 1..].iter().all(|&c| c == ZERO));
        }
    }
    Ok(())
}
