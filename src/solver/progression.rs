//! Joint integer values of two equal linear coefficients. The line
//! parameter is private to the proof of agreement. Search continues
//! in the original coordinates.
use super::*;
use affine::negate;

// One charged remainder sequence. Scale cancellation needs only the
// divisor. To parameterize a whole equality, carry the transformations
// of both coefficients along that same sequence.
pub(super) fn reduce<T: Copy>(
    p: &mut Pool,
    [mut a, mut b]: [Word; 2],
    [mut u, mut v]: [T; 2],
    left: &mut usize,
    mut update: impl FnMut(&mut Pool, T, Word, T) -> Option<T>,
) -> Option<(Word, T)> {
    while b != zero() && a != one() && b != one() {
        *left = left.checked_sub(1)?;
        let (q, r) = p.divide(a, b)?;
        let next = update(p, u, q, v)?;
        a = b;
        b = r;
        u = v;
        v = next;
    }
    Some(if b == one() { (b, v) } else { (a, u) })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Line {
    pub origin: Word,
    pub step: Word,
}

pub(super) enum Solutions {
    Empty,
    Family([Line; 2]),
}

fn product(p: &mut Pool, mut a: Word, b: Word) -> Word {
    p.mul(&mut a, b);
    a
}

fn quotient(p: &mut Pool, n: Word, d: Word) -> Option<Word> {
    let (q, r) = p.divide(n, d)?;
    (r == zero()).then_some(q)
}

// For a*r+b = c*t+d, verify u*a+v*c=g and one integral base (x,y).
// Every solution is (x,y)+k*(c/g,a/g), with k=u*(t-y)+v*(r-x).
// Crossing a width or work limit supplies no equation to the caller.
pub(super) fn solve(
    p: &mut Pool,
    [a, b, c, d]: [Word; 4],
    limit: usize,
    left: &mut usize,
) -> Option<Solutions> {
    let mut delta = d;
    p.sub(&mut delta, b);
    if a == zero()
        || c == zero()
        || ![a, b, c, d, delta]
            .iter()
            .all(|&v| Domain::fits(p, v, limit))
    {
        return None;
    }
    // Preserve the signed-unit traversal, including its charges.
    if a == c || a == negate(p, c) {
        let (origin, r) = p.divide(delta, a)?;
        if r != zero() {
            return Some(Solutions::Empty);
        }
        let step = if a == c { one() } else { negate(p, one()) };
        return Some(Solutions::Family([
            Line { origin, step },
            Line {
                origin: zero(),
                step: one(),
            },
        ]));
    }
    let basis = [[one(), zero()], [zero(), one()]];
    let (mut g, [mut u, mut v]) = reduce(p, [a, c], basis, left, |p, mut old, q, recent| {
        for (x, y) in old.iter_mut().zip(recent) {
            let k = product(p, q, y);
            p.sub(x, k);
            if !Domain::fits(p, *x, limit) {
                return None;
            }
        }
        Some(old)
    })?;
    if p.negative(g) {
        g = negate(p, g);
        u = negate(p, u);
        v = negate(p, v);
    }
    let mut check = product(p, u, a);
    let other = product(p, v, c);
    p.add(&mut check, other);
    if g == zero() || check != g {
        return None;
    }
    let xstep = quotient(p, c, g)?;
    let ystep = quotient(p, a, g)?;
    let (q, rem) = p.divide(delta, g)?;
    if rem != zero() {
        return Some(Solutions::Empty);
    }
    // The first Bézout solution can put the origin far outside the
    // bounded terms. Pick its least nonnegative first coordinate
    // instead, then recheck the second coordinate by exact division.
    let raw = product(p, u, q);
    let (_, x) = p.divide(raw, xstep)?;
    let mut numerator = product(p, a, x);
    p.sub(&mut numerator, delta);
    let y = quotient(p, numerator, c)?;
    if ![x, y, xstep, ystep]
        .iter()
        .all(|&n| Domain::fits(p, n, limit))
    {
        return None;
    }
    Some(Solutions::Family([
        Line {
            origin: x,
            step: xstep,
        },
        Line {
            origin: y,
            step: ystep,
        },
    ]))
}

impl Line {
    // Pull the closed run back to integral parameter values. A narrow
    // run may contain no multiple even when its real image is nonempty.
    fn pull(self, p: &mut Pool, (mut lo, mut hi): (Word, Word), reverse: bool) -> (Word, Word) {
        if reverse {
            let (mut a, mut b) = (self.origin, self.origin);
            p.sub(&mut a, hi);
            p.sub(&mut b, lo);
            lo = a;
            hi = b;
        } else {
            p.sub(&mut lo, self.origin);
            p.sub(&mut hi, self.origin);
        }
        let stride = if p.negative(self.step) {
            negate(p, self.step)
        } else {
            self.step
        };
        if stride == one() {
            return (lo, hi);
        }
        let (mut first, rem) = p.divide(lo, stride).unwrap();
        if rem != zero() {
            p.add(&mut first, one());
        }
        (first, p.divide(hi, stride).unwrap().0)
    }
}

pub(super) enum Intersection {
    Empty,
    At(Word),
}

// Shift both origins by the same legal parameter. This keeps the
// symbolic replay near the terms it is about to check.
pub(super) fn centered(
    p: &mut Pool,
    mut lines: [Line; 2],
    k: Word,
    limit: usize,
) -> Option<[Line; 2]> {
    for line in &mut lines {
        let movement = product(p, k, line.step);
        p.add(&mut line.origin, movement);
        if !Domain::fits(p, line.origin, limit) {
            return None;
        }
    }
    Some(lines)
}

// Orient the parameter so the first coordinate increases. Each pair
// of runs costs one comparison and advances at least one cursor.
pub(super) fn overlap(
    p: &mut Pool,
    r: &RankedRuns,
    t: &RankedRuns,
    [x, y]: [Line; 2],
    left: &mut usize,
) -> Option<Intersection> {
    let reverse = p.negative(x.step) != p.negative(y.step);
    let (mut i, mut j) = (0, 0);
    while let (Some(a), Some(b)) = (r.span(p, i, false), t.span(p, j, reverse)) {
        *left = left.saturating_sub(1);
        if *left == 0 {
            return None;
        }
        let (lo, hi) = x.pull(p, a, false);
        let (low, high) = y.pull(p, b, reverse);
        if p.less(hi, lo) {
            i += 1;
        } else if p.less(high, low) {
            j += 1;
        } else if p.less(hi, low) {
            i += 1;
        } else if p.less(high, lo) {
            j += 1;
        } else {
            let k = if p.less(lo, low) { low } else { lo };
            return Some(Intersection::At(if p.negative(x.step) {
                negate(p, k)
            } else {
                k
            }));
        }
    }
    Some(Intersection::Empty)
}
