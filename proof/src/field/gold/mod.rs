//! Early Goldilocks domain and its cubic challenge field.
use winterfell::math::{fields::CubeExtension, FieldElement};

#[cfg(feature = "experimental-gold")]
pub(crate) mod admission;
mod agreement;
mod cyclic;
mod domain;
mod fri;
#[cfg(all(feature = "bench", feature = "experimental-gold"))]
#[path = "../../../bench/helpers.rs"]
pub mod helpers;
pub(super) mod layout;
mod merkle;
#[cfg(feature = "experimental-gold")]
pub mod protocol;
pub(super) mod request;

pub(super) use winterfell::math::fields::f64::BaseElement as G;
pub(super) type E = CubeExtension<G>;

// EarlyGeometry. The library's default primitive root would permute rows.
const W: G = G::new(1_753_635_133_440_165_772);
pub(super) const SHIFT: G = G::new((1 << 32) - 1);

pub(super) fn root(size: usize) -> G {
    assert!(size.is_power_of_two() && size.ilog2() <= 32);
    W.exp(1 << (32 - size.ilog2()))
}

// GoldSampler.challenges. Each XOF has a finite budget of 64-bit words.
// Keep accepted coordinates across retries, including at triple boundaries.
pub(super) fn challenges<const N: usize>(
    mut stream: blake3::OutputReader,
    budget: usize,
) -> Result<[E; N], String> {
    triples((0..budget).map(|_| {
        let mut word = [0; 8];
        stream.fill(&mut word);
        u64::from_le_bytes(word)
    }))
}

fn triples<const N: usize>(words: impl IntoIterator<Item = u64>) -> Result<[E; N], String> {
    let mut canonical = words.into_iter().filter_map(|x| G::try_from(x).ok());
    let mut draw = || {
        canonical
            .next()
            .ok_or("exhausted Goldilocks challenge stream")
    };
    let mut out = [E::ZERO; N];
    for x in &mut out {
        *x = E::new(draw()?, draw()?, draw()?);
    }
    Ok(out)
}

#[test]
fn contiguous_rejection_and_exhaustion() {
    use winterfell::math::StarkField;
    let p = G::MODULUS;
    let words = [p, 0, p - 1, u64::MAX, 2, p, 3, 4, p, 5];
    assert!(triples::<2>(words.into_iter().take(9)).is_err());
    assert_eq!(
        triples(words).unwrap(),
        [
            E::new(G::ZERO, -G::ONE, G::new(2)),
            E::new(G::new(3), G::new(4), G::new(5)),
        ]
    );
    assert!(challenges::<1>(blake3::Hasher::new().finalize_xof(), 2).is_err());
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
