//! Reconstruct both domains from the source and the caller's mode.
//! The proof carries no sizes, reserve counts or rotation parameters.
use super::{cyclic::HELP, root, SHIFT};
use crate::field::merkle::Tag;
use crate::{field::fri::DRAWS, plan::MAX_GATES, Plan, Retained, RingPlan};
use blake3::{Hash, Hasher};

const LATE_LIMIT: usize = 1 << 15;
const EARLY_LIMIT: usize = 1 << 18;
const PADDED_KEYS: usize = 3 * 64;

/// The verifier supplies this choice independently of the proof file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Mode {
    /// Version 1, no reserve rows, free random cells or additive masks.
    Plain = 0,
    /// Version 3, one prior key per column and a rotated late reserve.
    Padded = 1,
}

impl Mode {
    fn spare(self) -> usize {
        match self {
            Self::Plain => 0,
            Self::Padded => 2048,
        }
    }

    fn dimensions(self, active: usize, payload: usize) -> Result<(usize, usize, usize), String> {
        if active > MAX_GATES {
            return Err("oversized late trace".into());
        }
        let (used, extra) = match self {
            Self::Plain => (active.max(2), 0),
            // Two signed batches of 512 pairs plus the outside point.
            Self::Padded => (active + 4 * DRAWS + 1, PADDED_KEYS),
        };
        let late = used.next_power_of_two();
        if late > LATE_LIMIT {
            return Err("experimental proof exceeds late domain limit".into());
        }
        let bytes = payload.checked_add(extra).ok_or("oversized early input")?;
        let rows = bytes
            .max(HELP)
            .checked_add(self.spare())
            .filter(|&n| n < EARLY_LIMIT)
            .ok_or("experimental proof exceeds early domain limit")?;
        Ok((late, bytes, (rows + 1).next_power_of_two()))
    }
}

pub(super) fn helper_count(n: usize, bytes: usize) -> usize {
    3 * (n - HELP) + 24 * (n - bytes.max(HELP))
}

pub(in crate::field) struct Instance<'a> {
    pub(in crate::field) mode: Mode,
    pub(in crate::field) source: &'a Plan,
    pub(in crate::field) ring: &'a Plan,
    pub(in crate::field) layout: Retained<'a>,
    pub(in crate::field) active: usize,
    pub(in crate::field) late: usize,
    pub(in crate::field) bytes: usize,
    pub(in crate::field) n: usize,
}

impl<'a> Instance<'a> {
    pub(in crate::field) fn new(
        source: &'a Plan,
        ring: &'a RingPlan<'_>,
        mode: Mode,
    ) -> Result<Self, String> {
        let layout = ring.retained()?;
        let active = layout.ring_rows().count();
        let (late, bytes, n) = mode.dimensions(active, layout.payload_bytes())?;
        Ok(Self {
            source,
            ring: ring.plan(),
            layout,
            mode,
            active,
            late,
            bytes,
            n,
        })
    }

    pub(in crate::field) fn reserved(&self) -> usize {
        match self.mode {
            Mode::Plain => 0,
            Mode::Padded => self.late - self.active,
        }
    }

    /// GoldPaddedStream.limit on the effective plan. All scans share
    /// the same byte allowance, including rejected field candidates.
    #[cfg(feature = "experimental-gold")]
    pub(super) fn padded_limit(&self) -> Result<u64, String> {
        let n = self.n;
        let late = self.late;
        if self.mode != Mode::Padded
            || late > LATE_LIMIT
            || self.active > late
            || n > EARLY_LIMIT
            || self.bytes.max(HELP) > n
        {
            return Err("invalid padded entropy dimensions".into());
        }
        // With n <= 2^18 and late <= 2^15, every count fits 32 bits
        // and the combined byte bound is below 2^29.
        let salts = 4 * (3 * n + 2 * late);
        let bits = 8 * (n - self.bytes);
        let native = 2 * late + 3 * self.reserved();
        let remaining = helper_count(n, self.bytes) + 3 * (2 * n);
        let words = |k: usize| 3 * (k as u64 + 256);
        Ok(PADDED_KEYS as u64
            + 32
            + 32 * salts as u64
            + 8 * words(bits)
            + 32 * words(native)
            + 8 * words(remaining))
    }

    pub(in crate::field) fn native_tags(&self, nonce: [u8; 32]) -> [Tag; 2] {
        match self.mode {
            Mode::Plain => Default::default(),
            Mode::Padded => [Tag::named(nonce, 1, 0), Tag::named(nonce, 1, 1)],
        }
    }
    pub(super) fn gold_tags(&self, nonce: [u8; 32]) -> [Tag; 3] {
        match self.mode {
            Mode::Plain => Default::default(),
            Mode::Padded => [
                Tag::named(nonce, 0, 0),
                Tag::named(nonce, 2, 0),
                Tag::named(nonce, 2, 1),
            ],
        }
    }

    pub(super) fn pin(&self, nonce: [u8; 32], early: Hash) -> [u8; 32] {
        let mut context = Hasher::new();
        context.update(match self.mode {
            Mode::Plain => b"No/gold/early-masked/v1",
            Mode::Padded => b"No/gold/early-masked/v3",
        });
        context.update(&self.source.digest());
        context.update(&self.ring.digest());
        context.update(&nonce);
        for x in [
            self.reserved(),
            self.mode.spare(),
            self.bytes,
            self.n,
            4 * self.n,
            HELP,
            8,
            27,
            177,
            DRAWS,
            self.active,
            self.layout.coordinates().count(),
        ] {
            context.update(&(x as u64).to_le_bytes());
        }
        for (id, width) in self.layout.coordinates() {
            context.update(&(id as u64).to_le_bytes());
            context.update(&(width as u64).to_le_bytes());
        }
        for x in [root(4 * self.n), SHIFT] {
            context.update(&x.as_int().to_le_bytes());
        }
        *context.update(early.as_bytes()).finalize().as_bytes()
    }
}

#[test]
fn bounds() {
    assert_eq!(Mode::Plain.dimensions(0, 0), Ok((2, 0, 256)));
    assert_eq!(Mode::Padded.dimensions(0, 0), Ok((4096, 192, 4096)));
    for active in [0, 1, 7, 2047, 2048, 2049, MAX_GATES] {
        let (late, _, _) = Mode::Padded.dimensions(active, 0).unwrap();
        assert!(late.is_power_of_two() && late <= 1 << 15);
        assert!(late - active >= 2049 && late / 2 < active + 2049);
    }
    for mode in [Mode::Plain, Mode::Padded] {
        let limit = (1 << 18) - mode.spare() - if mode == Mode::Padded { 192 } else { 0 };
        assert_eq!(mode.dimensions(0, limit - 1).unwrap().2, 1 << 18);
        assert!(mode.dimensions(0, limit).is_err());
        assert!(mode.dimensions(0, usize::MAX).is_err());
        assert!(mode.dimensions(MAX_GATES + 1, 0).is_err());
    }
}
