//! Pull a change of a column evaluation back to the independent inputs.
//! Both records must already satisfy every gate over bounded integers.
use super::{hex, Element, Field, Link, ZERO};
use crate::tape::Definition;

impl Field {
    /// Pull a product seed through two checked endpoints. The orientation
    /// matches No.DeltaTape.product, even for two reads of the same wire.
    pub(crate) fn product_pullback<const N: usize>(
        &self,
        seed: [Element; N],
        old_y: Element,
        new_x: Element,
    ) -> [[Element; N]; 2] {
        [old_y, new_x].map(|k| seed.map(|w| self.mul(k, w)))
    }
}

// For any seeds a, <a, new - old> is invariant under this substitution.
// In particular, d(x*y) = old[y]*dx + new[x]*dy includes the cross term.
// Process both reads even if x == y. At each destination its weight already
// includes all uses by later definitions.
fn pullback(
    f: &Field,
    definitions: &[Definition],
    weights: &mut [Element],
    mut old: impl FnMut(usize) -> Element,
    new: &[Element],
) {
    for d in definitions.iter().rev() {
        let w = std::mem::replace(&mut weights[d.output], ZERO);
        let [x, y] = d.inputs;
        let [[a], [b]] = if d.product {
            f.product_pullback([w], old(y), new[x])
        } else {
            [[w], [w]]
        };
        weights[x] = f.add(weights[x], a);
        weights[y] = f.add(weights[y], b);
    }
}

impl Link<'_> {
    /// Use this revision's q and z for both endpoints. A prior field
    /// fingerprint cannot be carried across a change of transcript.
    pub(crate) fn audit_delta(
        &self,
        old: &[Vec<u64>],
        definitions: &[Definition],
    ) -> Result<String, String> {
        let f = self.field;
        let z = self.point;
        let changed = |i: usize| old[i] != self.exact[i];
        let prior = |i: usize, reads: &mut usize| {
            if changed(i) {
                *reads += 1;
                f.project(&old[i])
            } else {
                self.values[i]
            }
        };
        // Independent direct control, using the same unchanged-cell rule.
        let mut direct_reads = 0;
        let previous = (0..old.len()).rev().fold(ZERO, |acc, i| {
            f.add(f.mul(z, acc), prior(i, &mut direct_reads))
        });
        let mut weights: Vec<_> = std::iter::successors(Some(f.one), |&w| Some(f.mul(w, z)))
            .take(old.len())
            .collect();
        let mut reads = 0;
        pullback(
            f,
            definitions,
            &mut weights,
            |i| prior(i, &mut reads),
            self.values,
        );
        let mut delta = ZERO;
        for (i, w) in weights.into_iter().enumerate() {
            if w != ZERO && changed(i) {
                let dx = f.sub(self.values[i], prior(i, &mut reads));
                delta = f.add(delta, f.mul(w, dx));
            }
        }
        if f.add(previous, delta) != self.fingerprint {
            return Err("pulled change disagrees with column fingerprint".into());
        }
        let inputs = direct_reads - definitions.iter().filter(|d| changed(d.output)).count();
        let products = definitions.iter().filter(|d| d.product).count();
        Ok(format!(
            "delta={} delta_inputs={inputs} delta_products={products} delta_direct_reads={direct_reads} delta_pullback_reads={reads}",
            hex(f.canonical(delta)),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Plan;

    #[test]
    fn arbitrary_seeds_preserve_the_weighted_change() {
        // The comparison makes wire 4 a boundary, despite its later product.
        // A second occurrence of a definition is an ordinary constraint.
        let plan = Plan::parse(
            "NO-NAT-1 16\nv\nv\nv\nv\nv\nv\nle 0 4\nmul 0 1 2\nmul 0 1 2\n\
             mul 2 2 3\nmul 1 2 4\nadd 2 3 5\n",
        )
        .unwrap();
        let definitions: Vec<_> = plan.definitions().collect();
        let f = Field::select(&[8; 32]).unwrap();
        let values = |x: u128, y: u128| {
            let p = x * y;
            [x, y, p, p * p, p * y, p + p * p].map(|n| f.encode(n))
        };
        for (x, y) in [(2, 3), (4, 1), (0, 7), (5, 7)] {
            let old = values(x, y);
            let new = values(5, 7);
            let dot = |weights: &[Element]| {
                weights
                    .iter()
                    .enumerate()
                    .fold(ZERO, |s, (i, &w)| f.add(s, f.mul(w, f.sub(new[i], old[i]))))
            };
            // Test every basis vector and a dense combination.
            for j in 0..=old.len() {
                let mut w = [ZERO; 6];
                if j < old.len() {
                    w[j] = f.one;
                } else {
                    w = [8, 0, 11, 5, 19, 13].map(|n| f.encode(n));
                }
                let direct = dot(&w);
                let boundary = w[4];
                pullback(&f, &definitions, &mut w, |i| old[i], &new);
                assert_eq!(w[4], boundary);
                assert_eq!([w[2], w[3], w[5]], [ZERO; 3]);
                assert_eq!(dot(&w), direct);
            }
        }
    }

    #[test]
    fn product_on_four_roots_keeps_its_off_domain_quotient() {
        use crate::field::fold::Sampler::Legacy;
        let root = [42; 32];
        let f = Field::select(&root).unwrap();
        let mut x = [ZERO, ZERO, ZERO, f.one];
        f.fft(&mut x, false);
        let mut product = x.map(|v| f.mul(v, v));
        f.fft(&mut product, true);
        assert_eq!(product, [ZERO, ZERO, f.one, ZERO]);

        // X^3 * X^3 agrees with X^2 on the four roots, but replacing
        // the interpolated output by the product off-domain would drop
        // the quotient (X^6 - X^2)/(X^4 - 1) = X^2.
        let size = 16;
        let shift = f.coset_shift(size);
        let table = blake3::hash(b"four roots");
        let z = f.outside_point(Legacy, root, table, size, shift).unwrap();
        let mix = f
            .mix_parameters(Legacy, root, table, size, shift, [ZERO; 5])
            .unwrap();
        for (i, t) in f.points(size, shift).enumerate() {
            let a = f.pow(t, 3);
            let c = product
                .iter()
                .rev()
                .fold(ZERO, |s, &v| f.add(f.mul(s, t), v));
            let (quotient, _) =
                f.compose_row(&mix, i, [a, a, c, ZERO, f.one], f.inverse(f.sub(t, z)));
            assert_ne!(c, f.mul(a, a));
            assert_eq!(quotient, f.mul(t, t));
        }
    }

    #[test]
    fn transport_opens_the_product_column_at_the_outside_point() {
        use crate::{
            record::arithmetic,
            tape::{Changes, Tape},
            Layout,
        };

        // On four roots of unity the interpolation of X³ * X³ is X².
        // Use 512-bit naturals to fit the full product of two field representatives.
        let f = Field::select(&[0x7c; 32]).unwrap();
        let limbs = |x| {
            let mut word = vec![0; 32];
            let repr = f.canonical(x);
            for (i, digit) in word[..16].iter_mut().enumerate() {
                *digit = (repr[i / 4] >> (16 * (i % 4))) & 0xffff;
            }
            word
        };
        let one = f.one;
        let mut plan = "NO-NAT-1 512\n".to_owned();
        let mut now = Vec::new();
        for omega in f.points(4, one) {
            let a = limbs(f.pow(omega, 3));
            let product = arithmetic(true, &a, &a).unwrap().to_vec();
            let i = now.len();
            plan.push_str(&format!("v\nv\nmul {i} {i} {}\n", i + 1));
            now.extend([a, product]);
        }
        let plan = Plan::parse(&plan).unwrap();
        let tape = Tape::compile(&plan).unwrap();
        let compact = tape.compact(now).unwrap();
        let old = tape.compact(vec![limbs(one); 8]).unwrap();
        let mut changes = Changes::new(old);
        let layout = Layout::Residual;
        let rows: Vec<_> = changes.rows(&tape, layout, &f, &compact).unwrap().collect();
        assert_eq!(rows.len(), 4);
        // The square is 1 at both 1 and -1, even though the integer at -1 changed.
        assert_eq!(changes.count(), 2);
        let z = f.encode(3);
        let (actual, _) = changes
            .open(&tape, layout, &f, &compact, f.reverse_lagrange(4, 4, z))
            .unwrap();
        let x = f.pow(z, 3);
        assert_eq!(actual, [x, x, f.mul(z, z), ZERO, one]);
        assert_ne!(actual[2], f.mul(actual[0], actual[1]));
    }
}
