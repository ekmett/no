//! Early Goldilocks domain and its cubic challenge field.
use winterfell::math::{fields::CubeExtension, FieldElement};

pub(super) mod fri;
pub(super) mod merkle;

pub(super) use winterfell::math::fields::f64::BaseElement as G;
pub(super) type E = CubeExtension<G>;

// EarlyGeometry. The library's default primitive root would permute rows.
const W: G = G::new(1_753_635_133_440_165_772);
pub(super) const SHIFT: G = G::new((1 << 32) - 1);

pub(super) fn root(size: usize) -> G {
    assert!(size.is_power_of_two() && size.ilog2() <= 32);
    W.exp(1 << (32 - size.ilog2()))
}

pub(super) fn sample(stream: &mut blake3::OutputReader) -> G {
    loop {
        let mut word = [0; 8];
        stream.fill(&mut word);
        if let Ok(value) = G::try_from(word) {
            break value;
        }
    }
}

// Sample each coordinate separately, in the basis 1, u, u² (u³ = u + 1).
pub(super) fn challenge(stream: &mut blake3::OutputReader) -> E {
    E::new(sample(stream), sample(stream), sample(stream))
}

#[test]
fn early_geometry_and_extension() {
    assert_eq!(W, G::new(7).exp((1 << 32) - 1));
    assert_eq!(root(4), G::new(1 << 48));
    let u = E::new(G::ZERO, G::ONE, G::ZERO);
    assert_eq!(u.cube(), u + E::ONE);
    for n in [256, 512, 4096] {
        let outer = root(4 * n);
        assert_eq!(outer.exp(4), root(n));
        assert_ne!(SHIFT.exp(4 * n as u64), G::ONE);
        let point = |i: usize| SHIFT * outer.exp(i as u64);
        for i in [0, 1, 2 * n - 1] {
            assert_eq!(point(i + 2 * n), -point(i));
        }
        assert_eq!(root(n) * point(4 * n - 1), point(3));
    }
}
