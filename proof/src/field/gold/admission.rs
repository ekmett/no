//! Select one canonical public statement before consuming a record or
//! proof. The packet writer and verifier still operate on ordinary plans.
use super::{
    layout::{Instance, Mode},
    protocol,
};
use crate::{limb::Lowered, Plan};
use std::io::Read;

/// A public plan admitted for the requested Goldilocks mode. Both
/// directions use the same deterministic expansion, if any.
pub struct GoldAdmission {
    mode: Mode,
    source: Plan,
    lowered: Option<Lowered>,
}

impl GoldAdmission {
    pub fn new(mode: Mode, text: &str) -> Result<Self, String> {
        let source = Plan::parse(text)?;
        let lowered = if mode == Mode::Padded {
            let ring = source.compile_ring()?;
            let shape = Instance::new(&source, &ring, mode)?;
            if shape.layout.divisor_cap()? == 0 {
                None
            } else {
                let lower = Lowered::build(ring.plan(), text.as_bytes())?;
                let checked = lower.plan.compile_ring()?;
                let target = Instance::new(&lower.plan, &checked, mode)?;
                if target.layout.divisor_cap()? != 0 {
                    return Err("limb expansion exceeds padded capacity".into());
                }
                Some(lower)
            }
        } else {
            None
        };
        Ok(Self {
            mode,
            source,
            lowered,
        })
    }

    pub fn prove(&self, values: &str) -> Result<Vec<u8>, String> {
        self.prove_using(values, protocol::prove)
    }

    #[cfg(test)]
    pub(super) fn prove_with_reader(
        &self,
        values: &str,
        rng: &mut impl Read,
    ) -> Result<Vec<u8>, String> {
        self.prove_using(values, |source, mode, record| {
            protocol::prove_with_reader(source, mode, record, rng)
        })
    }

    fn prove_using(
        &self,
        values: &str,
        issue: impl FnOnce(&Plan, Mode, &str) -> Result<Vec<u8>, String>,
    ) -> Result<Vec<u8>, String> {
        if let Some(lowered) = &self.lowered {
            let ring = self.source.compile_ring()?;
            let words = ring.lift(values)?;
            let record = lowered.encode(ring.plan().bits, &words)?;
            issue(&lowered.plan, self.mode, &record)
        } else {
            issue(&self.source, self.mode, values)
        }
    }

    #[cfg(test)]
    pub(super) fn padded_limit(&self) -> Result<u64, String> {
        let target = self.lowered.as_ref().map_or(&self.source, |l| &l.plan);
        let ring = target.compile_ring()?;
        Instance::new(target, &ring, self.mode)?.padded_limit()
    }

    pub fn verify_reader(&self, input: impl Read) -> Result<(), String> {
        let target = self.lowered.as_ref().map_or(&self.source, |l| &l.plan);
        protocol::verify_reader(target, self.mode, input)
    }
}
