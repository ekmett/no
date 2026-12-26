//! EarlyMasked packs eight prior columns, three helper columns and
//! 24 accumulator columns. Only tests evaluate the entire coset directly.
use super::{
    request::{Columns, Late, Public, B, C},
    G,
};
#[cfg(test)]
use super::{root, SHIFT};
use winterfell::math::{fft, FieldElement};

pub(super) const HELP: usize = 28 + 7 * 29;
pub(super) type Row = [G; 35];
pub(super) type Params = [G; 37];
pub(super) type Bias = [G; 24];
type Rules = [G; 59];

pub(super) fn bias(p: &Public) -> Bias {
    std::array::from_fn(|k| {
        let j = k % 8;
        let end = |i| if i == 0 || i == 8 { G::new(C) } else { G::ZERO };
        G::new(C * (B - 1)) - G::from(p.y[k / 8][j]) + end(j) - G::new(B) * end(j + 1)
    })
}

// active bytes, active helpers, first, live, next live, eight public
// carry corrections and 24 canonical late coefficient digits.
pub(super) fn params(p: &Public, n: usize, i: usize) -> Params {
    let bytes = p.coeff.len();
    let live = bytes.max(HELP);
    let mut row = [G::ZERO; 37];
    for (s, condition) in
        row.iter_mut()
            .zip([i < bytes, i < HELP, i == 0, i < live, (i + 1) % n < live])
    {
        *s = G::from(u32::from(condition));
    }
    if i < 28 {
        for (out, &q) in row[5..13].iter_mut().zip(&p.q) {
            *out = -G::from(q) * G::new(1 << i);
        }
    } else if i < HELP {
        let j = 1 + (i - 28) / 29;
        let v = G::new(1 << ((i - 28) % 29));
        row[5 + j] = v;
        row[5 + j - 1] = -G::new(B) * v;
    }
    if let Some(coeff) = p.coeff.get(i) {
        for (out, &x) in row[13..].iter_mut().zip(coeff.iter().flatten()) {
            *out = G::from(x);
        }
    }
    row
}

pub(super) fn byte(u: &Row) -> G {
    u[..8].iter().rev().fold(G::ZERO, |a, &x| a + a + x)
}

// The same equations work on roots and the extended coset. Off-grid
// the interpolated selectors are field elements, never branching flags.
pub(super) fn residual(u: &Row, v: &Row, s: &Params, b: &Bias) -> Rules {
    let mut out = [G::ZERO; 59];
    for k in 0..11 {
        out[k] = s[usize::from(k >= 8)] * u[k] * (u[k] - G::ONE);
    }
    let byte = byte(u);
    for k in 0..24 {
        out[11 + k] = s[2] * u[11 + k];
        out[35 + k] = s[4] * v[11 + k]
            - (s[3] * u[11 + k] + byte * s[13 + k] + u[8 + k / 8] * s[5 + k % 8] + b[k] * s[2]);
    }
    out
}

pub(super) struct Trace<'a> {
    early: &'a [[G; 8]],
    pub(super) helper: Vec<[G; 3]>,
    pub(super) sums: Vec<Columns<G>>,
}

impl<'a> Trace<'a> {
    pub(super) fn pack(
        early: &'a [[G; 8]],
        p: &Public,
        late: Late,
        mut pad: impl FnMut() -> G,
    ) -> Self {
        let n = early.len();
        let bytes = p.coeff.len();
        let live = bytes.max(HELP);
        assert!(live < n);
        let mut helper = Vec::with_capacity(n);
        for i in 0..HELP {
            helper.push(late.end.each_ref().map(|t| {
                if i < 28 {
                    t.quotient[i]
                } else {
                    t.carry[1 + (i - 28) / 29][(i - 28) % 29]
                }
            }));
        }
        helper.resize_with(n, || std::array::from_fn(|_| pad()));
        // Add prefix corrections to the ordinary partial sums in place.
        let mut sums = late.sums;
        let last = sums[bytes];
        sums.resize(live, last);
        let mut offset = bias(p);
        for i in 0..live {
            if i != 0 {
                for (cell, x) in sums[i].iter_mut().flatten().zip(offset) {
                    *cell += x;
                }
            }
            if i < HELP {
                let s = params(p, n, i);
                for (k, x) in offset.iter_mut().enumerate() {
                    *x += helper[i][k / 8] * s[5 + k % 8];
                }
            }
        }
        sums.resize_with(n, || {
            std::array::from_fn(|_| std::array::from_fn(|_| pad()))
        });
        Self {
            early,
            helper,
            sums,
        }
    }

    fn row(&self, i: usize) -> Row {
        let mut row = [G::ZERO; 35];
        row[..8].copy_from_slice(&self.early[i]);
        row[8..11].copy_from_slice(&self.helper[i]);
        row[11..].copy_from_slice(self.sums[i].as_flattened());
        row
    }

    pub(super) fn valid(&self, p: &Public) -> bool {
        let n = self.early.len();
        let b = bias(p);
        let mut u = self.row(0);
        for i in 0..n {
            let v = self.row((i + 1) % n);
            if residual(&u, &v, &params(p, n, i), &b) != [G::ZERO; 59] {
                return false;
            }
            u = v;
        }
        true
    }
}

// Supply EarlyGeometry's root explicitly, in Winterfell bit-reversed order.
pub(super) fn twiddles(root: G, n: usize) -> Vec<G> {
    let mut w = vec![G::ONE; n / 2];
    let mut x = G::ONE;
    for i in 0..n / 2 {
        w[fft::permute_index(n / 2, i)] = x;
        x *= root;
    }
    w
}

#[cfg(test)]
fn extend<const W: usize>(
    inverse: &[G],
    outer: &[G],
    get: impl Fn(usize) -> [G; W],
) -> Vec<[G; W]> {
    let n = 2 * inverse.len();
    let mut table = vec![[G::ZERO; W]; 4 * n];
    let mut col = vec![G::ZERO; 4 * n];
    for j in 0..W {
        for (i, x) in col[..n].iter_mut().enumerate() {
            *x = get(i)[j];
        }
        fft::interpolate_poly(&mut col[..n], inverse);
        let mut shift = G::ONE;
        for x in &mut col[..n] {
            *x *= shift;
            shift *= SHIFT;
        }
        col[n..].fill(G::ZERO);
        fft::evaluate_poly(&mut col, outer);
        for (row, &x) in table.iter_mut().zip(&col) {
            row[j] = x;
        }
    }
    table
}

#[cfg(test)]
pub(super) fn off_grid(t: &Trace, p: &Public) {
    let n = t.early.len();
    let size = 4 * n;
    let omega = root(size);
    assert_eq!(omega.exp((size / 2) as u64), -G::ONE);
    let inverse = twiddles(omega.exp(4).inv(), n);
    let outer = twiddles(omega, size);
    let rows = extend(&inverse, &outer, |i| t.row(i));
    let public = extend(&inverse, &outer, |i| params(p, n, i));
    let mut quotients = Vec::with_capacity(size);
    let b = bias(p);
    let mut x = SHIFT;
    for i in 0..size {
        let next = (i + 4) % size;
        assert_eq!(public[i][4], public[next][3]);
        let den = x.exp(n as u64) - G::ONE;
        assert_ne!(den, G::ZERO);
        let inv = den.inv();
        quotients.push(residual(&rows[i], &rows[next], &public[i], &b).map(|q| q * inv));
        x *= omega;
    }
    let inv = twiddles(omega.inv(), size);
    for j in 0..59 {
        let mut col: Vec<_> = quotients.iter().map(|q| q[j]).collect();
        fft::interpolate_poly(&mut col, &inv);
        let bound = if j < 11 { 2 * n } else { n };
        assert!(col[bound..].iter().all(|&x| x == G::ZERO));
    }
}
