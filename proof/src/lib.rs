//! Arithmetic records, exact replay and late-prime proof experiments.
//!
//! The plan fixes the original statement bytes as well as the checked
//! wire layout. Every record borrows its plan. Reconstructing a boundary
//! preserves the expanded payload and therefore the commitment for a fixed
//! nonce. Both producers use that same commitment and external verifier.

#[cfg(feature = "comparison")]
pub mod comparison;
pub mod field;
#[cfg(feature = "experimental-gold")]
mod limb;
mod opening;
mod plan;
mod record;
mod ring;
mod tape;

#[cfg(feature = "experimental-gold")]
pub use field::gold::admission::GoldAdmission;
#[cfg(feature = "experimental-gold")]
pub use field::gold::protocol as gold;
pub use opening::{
    verify_fri, Opening, PreparedProjection, Producer, Proof, Record, VerificationOrder,
    MAX_PROOF_BYTES,
};
pub use plan::{Layout, Plan};
pub use ring::RingPlan;
pub use tape::{
    Disclosure, GateDisclosure, Magnitude, MagnitudeSource, PublicEvaluation, RangeLimit, Retained,
    RetainedOpening, RetainedWidths, RevisionProver,
};
