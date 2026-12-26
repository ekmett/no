//! Per-attempt entropy for the experimental packet writer.
use std::io::{self, Read};

// GoldPaddedChunks.State.need applies to all draws, including salts.
pub(super) const WORDS: usize = 1024;

// A pending chunk either fits in full or stops before reading any bytes.
// Read::read_exact retries short reads against the remaining allowance.
struct Entropy<R>(io::Take<R>);

impl<R: Read> Read for Entropy<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.len() as u64 > self.0.limit() {
            return Err(io::Error::other("proof entropy limit exhausted"));
        }
        self.0.read(buf)
    }
}

pub(super) fn bounded(source: impl Read, limit: u64) -> impl Read {
    Entropy(source.take(limit))
}

// GoldPaddedChunks.State.need. A whole request must fit the remaining
// byte allowance before reading. A rejection spends a word, but only an
// accepted sample reduces the number still needed. No request can reach
// the next stage, even if every remaining candidate succeeds.
pub(super) fn draws<'a, const W: usize, T>(
    rng: &'a mut impl Read,
    mut left: usize,
    sample: impl Fn([u8; W]) -> Option<T> + 'a,
) -> impl FnMut() -> Result<T, String> + 'a {
    let mut chunk = vec![[0; W]; left.min(WORDS)];
    let mut at = 0;
    let mut end = 0;
    move || loop {
        if at == end {
            if left == 0 {
                return Err("too many proof draws".into());
            }
            end = left.min(chunk.len());
            rng.read_exact(chunk[..end].as_flattened_mut())
                .map_err(|e| e.to_string())?;
            at = 0;
        }
        let word = chunk[at];
        at += 1;
        if let Some(value) = sample(word) {
            left -= 1;
            return Ok(value);
        }
    }
}

#[test]
fn whole_requests() -> io::Result<()> {
    // A short underlying read can split a permitted request. If the
    // next chunk cannot fit, none of its bytes may be consumed.
    let bytes = &[7; 96][..];
    let mut raw = bytes[..3].chain(&bytes[3..]);
    {
        let mut tape = bounded(&mut raw, 40);
        tape.read_exact(&mut [0; 32])?;
        assert!(tape.read_exact(&mut [0; 32]).is_err());
        tape.read_exact(&mut [0; 8])?;
    }
    assert_eq!(raw.get_ref().1.len(), bytes.len() - 40);
    Ok(())
}
