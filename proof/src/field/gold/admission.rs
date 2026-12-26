//! Select one canonical public statement before consuming a record or
//! proof. The packet writer and verifier still operate on ordinary plans.
use super::{
    agreement::{Cpu, Helpers},
    layout::{Instance, Mode},
    protocol,
};
use crate::{
    limb::{Encoder, Lowered},
    Plan, RingPlan,
};
use std::{
    fs::File,
    io::{self, Read},
};

/// A public plan admitted for the requested Goldilocks mode. Both
/// directions use the same deterministic expansion, if any.
pub struct GoldAdmission(Route);

enum Route {
    Plain(Plan),
    Padded {
        ring: RingPlan<'static>,
        lift: Option<Box<(RingPlan<'static>, Encoder)>>,
    },
}

fn padded<'a>(ring: &'a RingPlan<'_>) -> Result<Instance<'a>, String> {
    Instance::new(ring.source(), ring, Mode::Padded)
}

impl GoldAdmission {
    pub fn new(mode: Mode, text: &str) -> Result<Self, String> {
        let source = Plan::parse(text)?;
        if mode == Mode::Plain {
            return Ok(Self(Route::Plain(source)));
        }
        let ring = source.into_ring()?;
        if padded(&ring)?.layout.divisor_cap()? == 0 {
            return Ok(Self(Route::Padded { ring, lift: None }));
        }
        let lower = Lowered::build(ring.plan(), text.as_bytes())?;
        let target = lower.plan.into_ring()?;
        if padded(&target)?.layout.divisor_cap()? != 0 {
            return Err("limb expansion exceeds padded capacity".into());
        }
        Ok(Self(Route::Padded {
            ring: target,
            lift: Some(Box::new((ring, lower.encoder))),
        }))
    }

    pub fn prove(&self, values: &str) -> Result<Vec<u8>, String> {
        self.prove_using(values, || File::open("/dev/urandom"), &mut Cpu)
    }

    #[cfg(test)]
    pub(super) fn prove_with_reader(
        &self,
        values: &str,
        rng: &mut impl Read,
    ) -> Result<Vec<u8>, String> {
        self.prove_using(values, || Ok(rng), &mut Cpu)
    }

    pub(super) fn prove_using<R: Read>(
        &self,
        values: &str,
        open: impl FnOnce() -> io::Result<R>,
        helpers: &mut impl Helpers,
    ) -> Result<Vec<u8>, String> {
        match &self.0 {
            Route::Plain(plan) => {
                protocol::prove_using(&plan.compile_ring()?, Mode::Plain, values, open, helpers)
            }
            Route::Padded { ring, lift } => {
                let record = lift
                    .as_deref()
                    .map(|(source, encoder)| {
                        encoder.encode(source.plan().bits, &source.lift(values)?)
                    })
                    .transpose()?;
                protocol::prove_using(
                    ring,
                    Mode::Padded,
                    record.as_deref().unwrap_or(values),
                    open,
                    helpers,
                )
            }
        }
    }

    #[cfg(any(test, feature = "bench"))]
    pub(super) fn padded_limit(&self) -> Result<u64, String> {
        match &self.0 {
            Route::Plain(plan) => {
                Instance::new(plan, &plan.compile_ring()?, Mode::Plain)?.padded_limit()
            }
            Route::Padded { ring, .. } => padded(ring)?.padded_limit(),
        }
    }

    pub fn verify_reader(&self, input: impl Read) -> Result<(), String> {
        match &self.0 {
            Route::Plain(plan) => protocol::verify_reader(plan, Mode::Plain, input),
            Route::Padded { ring, .. } => protocol::verify_ring(ring, Mode::Padded, input),
        }
    }
}
