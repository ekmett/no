//! Inclusive timing of Winterfell spans for the single-threaded profiler.
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use tracing_core::{
    dispatcher::{self, Dispatch},
    span::{Attributes, Id, Record},
    Event, Metadata, Subscriber,
};

#[derive(Default, Clone)]
pub struct Timings(Arc<Mutex<Vec<Span>>>);
struct Span {
    name: &'static str,
    start: Option<Instant>,
    elapsed: Duration,
}
impl Subscriber for Timings {
    fn enabled(&self, _: &Metadata<'_>) -> bool {
        true
    }
    fn new_span(&self, attrs: &Attributes<'_>) -> Id {
        let mut spans = self.0.lock().unwrap();
        spans.push(Span {
            name: attrs.metadata().name(),
            start: None,
            elapsed: Duration::ZERO,
        });
        Id::from_u64(spans.len() as u64)
    }
    fn record(&self, _: &Id, _: &Record<'_>) {}
    fn record_follows_from(&self, _: &Id, _: &Id) {}
    fn event(&self, _: &Event<'_>) {}
    fn enter(&self, id: &Id) {
        self.0.lock().unwrap()[id.into_u64() as usize - 1].start = Some(Instant::now());
    }
    fn exit(&self, id: &Id) {
        let mut v = self.0.lock().unwrap();
        let span = &mut v[id.into_u64() as usize - 1];
        span.elapsed += span.start.take().unwrap().elapsed();
    }
}
impl Timings {
    pub fn install() -> Self {
        let t = Self::default();
        dispatcher::set_global_default(Dispatch::new(t.clone())).unwrap();
        t
    }
    pub fn clear(&self) {
        self.0.lock().unwrap().clear();
    }
    pub fn ms(&self, name: &str) -> f64 {
        self.0
            .lock()
            .unwrap()
            .iter()
            .filter(|s| s.name == name)
            .map(|s| s.elapsed.as_secs_f64() * 1000.)
            .sum()
    }
}
