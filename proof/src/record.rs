//! Exact bounded assignments, field replay and incremental checking.
use crate::{
    field::{Element, Field},
    plan::{Gate, Plan},
    tape::Definition,
};
use std::thread;
pub(crate) const RADIX: u64 = 1 << 16;
pub(crate) fn digits(text: &str, n: usize) -> Result<Vec<u64>, String> {
    let mut v = vec![0; n];
    parse_digits(text, &mut v)?;
    Ok(v)
}

pub(crate) fn parse_digits(text: &str, v: &mut [u64]) -> Result<(), String> {
    if text.is_empty() || !text.bytes().all(|x| x.is_ascii_digit()) || text.len() > 160 {
        return Err("invalid natural literal".into());
    }
    // One multiply-add imports a block of decimal digits. At base
    // B every carry is below B, hence the accumulator is at most
    // RADIX*B-1. Any overflow is final since all digits are unsigned.
    const BLOCK: usize = (u64::MAX / RADIX).ilog10() as usize;
    v.fill(0);
    for block in text.as_bytes().chunks(BLOCK) {
        let base = 10u64.pow(block.len() as u32);
        let mut c = block
            .iter()
            .fold(0, |n, &digit| n * 10 + u64::from(digit - b'0'));
        for x in v.iter_mut() {
            let y = *x * base + c;
            *x = y % RADIX;
            c = y / RADIX;
        }
        if c != 0 {
            return Err("natural exceeds statement width".into());
        }
    }
    Ok(())
}

pub(crate) fn workers() -> Result<usize, String> {
    if let Ok(s) = std::env::var("NO_JOBS") {
        return s
            .parse()
            .ok()
            .filter(|&n| (1..=64).contains(&n))
            .ok_or("NO_JOBS must be 1 through 64".into());
    }
    Ok(thread::available_parallelism()
        .map_or(1, usize::from)
        .min(8))
}

// All inputs to a job come from the frozen record. Merge answers in
// program order even when the chunks finish in another order.
pub(crate) fn parallel<T: Sync, U: Send>(
    xs: &[T],
    jobs: usize,
    run: impl Fn(&T) -> Result<U, String> + Sync,
) -> Result<Vec<U>, String> {
    if jobs == 1 || xs.len() <= 1 {
        return xs.iter().map(run).collect();
    }
    thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in xs.chunks(xs.len().div_ceil(jobs)) {
            let run = &run;
            handles.push(
                scope.spawn(move || chunk.iter().map(run).collect::<Result<Vec<_>, String>>()),
            );
        }
        let mut results = Vec::with_capacity(xs.len());
        for handle in handles {
            results.extend(handle.join().map_err(|_| "worker failed")??);
        }
        Ok(results)
    })
}

pub(crate) fn value_fields(mut line: &str) -> Result<impl Iterator<Item = &str>, String> {
    let mut fields = std::iter::from_fn(move || {
        if !line.as_bytes().first()?.is_ascii_graphic() {
            line = line.trim_start();
            if line.is_empty() {
                return None;
            }
        }
        // Only skip complete blocks of non-whitespace ASCII. End on a
        // character boundary and use the Unicode predicate for the tail.
        let mut tail = line;
        while let Some(block) = tail.as_bytes().first_chunk::<16>() {
            if !block.iter().fold(true, |all, c| all & c.is_ascii_graphic()) {
                break;
            }
            tail = &tail[block.len()..];
        }
        let (last, rest) = tail.split_once(char::is_whitespace).unwrap_or((tail, ""));
        let field = &line[..line.len() - tail.len() + last.len()];
        line = rest;
        Some(field)
    });
    if fields.next() != Some("$values") {
        return Err("expected $values".into());
    }
    Ok(fields)
}

impl Plan {
    pub(crate) fn tokens<'a>(
        &'a self,
        line: &'a str,
        visit: impl FnMut(usize, &'a str) -> Result<(), String>,
    ) -> Result<(), String> {
        self.visit_values(value_fields(line)?, visit)
    }

    pub(crate) fn visit_values<'a, 'b: 'a>(
        &'a self,
        mut fields: impl Iterator<Item = &'b str>,
        mut visit: impl FnMut(usize, &'a str) -> Result<(), String>,
    ) -> Result<(), String> {
        for (id, wire) in self.wires.iter().enumerate() {
            let text = match wire {
                Some(s) => s.as_str(),
                None => fields.next().ok_or("short record")?,
            };
            visit(id, text)?;
        }
        if fields.next().is_some() {
            return Err("extra recorded values".into());
        }
        Ok(())
    }

    pub(crate) fn cells<T>(
        &self,
        line: &str,
        mut build: impl FnMut(&str, Vec<u64>) -> T,
    ) -> Result<Vec<T>, String> {
        let mut v = Vec::with_capacity(self.wires.len());
        self.tokens(line, |_, text| {
            v.push(build(text, digits(text, self.bits / 16)?));
            Ok(())
        })?;
        Ok(v)
    }
    pub(crate) fn words(&self, line: &str) -> Result<Vec<Vec<u64>>, String> {
        self.cells(line, |_, digits| digits)
    }

    pub(crate) fn check_words(
        &self,
        words: &[Vec<u64>],
        required: impl Fn(usize) -> bool,
    ) -> Result<(), String> {
        self.check_at(|id| &words[id], required)
    }

    pub(crate) fn check_at<'a>(
        &self,
        at: impl Fn(usize) -> &'a [u64],
        required: impl Fn(usize) -> bool,
    ) -> Result<(), String> {
        for (i, gate) in self.gates.iter().enumerate() {
            if required(i) {
                check_gate(gate, &at)?;
            }
        }
        Ok(())
    }

    // The parser has already validated the digits and the width. Stream
    // at most 64 bytes per wire and never allocate a second full tape.
    pub(crate) fn absorb(&self, h: &mut blake3::Hasher, values: &[Vec<u64>]) {
        debug_assert_eq!(values.len(), self.wires.len());
        for word in values {
            self.absorb_word(h, word);
        }
    }
    pub(crate) fn absorb_word<T: Copy + Into<u64>>(&self, h: &mut blake3::Hasher, word: &[T]) {
        self.emit_word(word, |bytes| {
            h.update(bytes);
        });
    }

    pub(crate) fn emit_word<T: Copy + Into<u64>>(&self, word: &[T], emit: impl FnOnce(&[u8])) {
        let mut bytes = [0u8; 64];
        let active = &mut bytes[..self.bits / 8];
        self.write_word(word, active);
        emit(active);
    }

    pub(crate) fn write_word<T: Copy + Into<u64>>(&self, word: &[T], active: &mut [u8]) {
        debug_assert_eq!(word.len() * 2, active.len());
        for (pair, &x) in active.chunks_exact_mut(2).zip(word) {
            let x = x.into();
            debug_assert!(x < RADIX);
            pair.copy_from_slice(&(x as u16).to_le_bytes());
        }
    }
    fn freeze(&self, values: &[Vec<u64>], audit: Option<usize>) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"No/record/1");
        h.update(&self.digest());
        if let Some(n) = audit {
            h.update(b"No/padding-audit/v1");
            h.update(&(n as u64).to_le_bytes());
        }
        self.absorb(&mut h, values);
        *h.finalize().as_bytes()
    }
}

// Both representations hold little-endian base-65536 digits. A gate
// can read a public literal and a private revision word together.
// Dispatch on the two borrowed slices once, before any convolution.
#[derive(Clone, Copy)]
pub(crate) enum Digits<'a> {
    Wide(&'a [u64]),
    Narrow(&'a [u16]),
}

impl<'a> From<&'a [u64]> for Digits<'a> {
    fn from(x: &'a [u64]) -> Self {
        Self::Wide(x)
    }
}

impl<'a> Digits<'a> {
    pub(crate) fn arithmetic(self, mul: bool, other: Self) -> Option<[u64; 32]> {
        match (self, other) {
            (Self::Wide(x), Self::Wide(y)) => arithmetic(mul, x, y),
            (Self::Wide(x), Self::Narrow(y)) => arithmetic(mul, x, y),
            (Self::Narrow(x), Self::Wide(y)) => arithmetic(mul, x, y),
            (Self::Narrow(x), Self::Narrow(y)) => arithmetic(mul, x, y),
        }
    }

    fn len(self) -> usize {
        match self {
            Self::Wide(w) => w.len(),
            Self::Narrow(w) => w.len(),
        }
    }

    fn compare(self, other: Self) -> std::cmp::Ordering {
        match (self, other) {
            (Self::Wide(x), Self::Wide(y)) => x.iter().rev().cmp(y.iter().rev()),
            (Self::Wide(x), Self::Narrow(y)) => x
                .iter()
                .rev()
                .copied()
                .cmp(y.iter().rev().copied().map(u64::from)),
            (Self::Narrow(_), Self::Wide(_)) => other.compare(self).reverse(),
            (Self::Narrow(x), Self::Narrow(y)) => x.iter().rev().cmp(y.iter().rev()),
        }
    }

    pub(crate) fn project(self, f: &Field) -> Element {
        match self {
            Self::Wide(w) => f.project(w),
            Self::Narrow(w) => f.project_digits(w),
        }
    }
}

// Both replay and reconstruction use bounded naturals. Carry out of
// the declared width is an error, including at a recomputed wire.
// The maximum convolution coefficient is 32*(65535^2), which fits u64.
pub(crate) fn arithmetic<A: Copy + Into<u64>, B: Copy + Into<u64>>(
    mul: bool,
    a: &[A],
    b: &[B],
) -> Option<[u64; 32]> {
    let n = a.len();
    let mut accum = [0u64; 64];
    if mul {
        // A zero digit contributes an empty row. Discard only a
        // zero suffix of the other operand, keeping every offset.
        let used = b.iter().rposition(|&y| y.into() != 0).map_or(0, |j| j + 1);
        for (i, &x) in a.iter().enumerate() {
            let x = x.into();
            if x != 0 {
                for (cell, &y) in accum[i..].iter_mut().zip(&b[..used]) {
                    *cell += x * y.into();
                }
            }
        }
    } else {
        for i in 0..n {
            accum[i] = a[i].into() + b[i].into();
        }
    }
    let mut out = [0; 32];
    for i in 0..n {
        out[i] = accum[i] % RADIX;
        accum[i + 1] += accum[i] / RADIX;
    }
    accum[n..2 * n].iter().all(|&v| v == 0).then_some(out)
}

// A claimed output is an observation too, even when the tape could
// produce it from the two operands. The caller supplies a checked base.
pub(crate) fn unchanged(gate: &Gate, same: impl Fn(usize) -> bool) -> bool {
    gate.reads().iter().copied().all(same)
}

#[cfg(test)]
pub(crate) fn exact(e: &Gate, words: &[Vec<u64>]) -> bool {
    check_gate(e, |i| words[i].as_slice()).is_ok()
}

// Every operand, including the result, has already been supplied or
// reconstructed. Checking this gate never changes the assignment.
pub(crate) fn check_gate<'a, W: Into<Digits<'a>>>(
    e: &Gate,
    at: impl Fn(usize) -> W,
) -> Result<(), String> {
    let a = at(e.reads()[0]).into();
    let b = at(e.reads()[1]).into();
    let holds = match *e {
        Gate::Eq(_) => a.compare(b).is_eq(),
        Gate::Ne(_) => !a.compare(b).is_eq(),
        Gate::Lt(_) => a.compare(b).is_lt(),
        Gate::Le(_) => a.compare(b).is_le(),
        Gate::Mul([_, _, z]) | Gate::Add([_, _, z]) => a
            .arithmetic(matches!(e, Gate::Mul(_)), b)
            .is_some_and(|out| Digits::Wide(&out[..a.len()]).compare(at(z).into()).is_eq()),
    };
    holds.then_some(()).ok_or_else(|| e.error())
}

pub(crate) fn residue(e: &Gate, f: &[Element], q: &Field) -> bool {
    match *e {
        Gate::Add([x, y, z]) => q.add(f[x], f[y]) == f[z],
        Gate::Mul([x, y, z]) => q.mul(f[x], f[y]) == f[z],
        Gate::Eq([x, y]) => f[x] == f[y],
        Gate::Ne(_) | Gate::Lt(_) | Gate::Le(_) => true,
    }
}

impl Plan {
    /// Check one or more full revisions. Only an unchanged complete
    /// read set justifies reusing the exact check of a previous revision.
    pub fn replay(&self, records: &str, audit: Option<usize>) -> Result<String, String> {
        self.revisions(records, audit, None)
    }

    /// Independently check every revision, then audit the change of its
    /// weighted wire evaluation from the preceding checked assignment.
    pub fn audit_delta(&self, records: &str) -> Result<String, String> {
        if records.lines().nth(1).is_none() {
            return Err("delta audit requires at least two revisions".into());
        }
        let definitions: Vec<_> = self.definitions().collect();
        self.revisions(records, None, Some(&definitions))
    }

    fn revisions(
        &self,
        records: &str,
        audit: Option<usize>,
        definitions: Option<&[Definition]>,
    ) -> Result<String, String> {
        if records.is_empty() {
            return Err("missing record".into());
        }
        let jobs = workers()?;
        let mut reports = Vec::new();
        let mut previous: Option<Vec<Vec<u64>>> = None;
        for (i, line) in records.lines().enumerate() {
            let words = self.words(line)?;
            let root = self.freeze(&words, audit);
            let field = Field::select(&root)?;
            let f: Vec<_> = words.iter().map(|w| field.project(w)).collect();
            let sample = field.roundtrip(&f)?;
            let link = field.link(root, &words, &f)?;
            let commitment: String = root.iter().map(|b| format!("{b:02x}")).collect();
            // Read sets include the recorded output. Only a fully checked
            // previous revision can justify skipping an exact calculation.
            let reused = parallel(&self.gates, jobs, |e| {
                let hit = previous
                    .as_ref()
                    .is_some_and(|old| unchanged(e, |j| old[j] == words[j]));
                if !hit {
                    check_gate(e, |id| words[id].as_slice())?;
                }
                if !residue(e, &f, &field) {
                    return Err("field replay disagrees".into());
                }
                Ok(usize::from(hit))
            })?;
            let mut report = format!(
            "exact replay revision {} q={} root={commitment} attempts={} coeff1={sample} {link} gates={} exact_reused={} chunks={}",
            i + 1,
            field.modulus(),field.attempts,
            self.gates.len(),
            reused.iter().sum::<usize>(),
            self
                .gates
                .len()
                .div_ceil(self.gates.len().div_ceil(jobs))
        );
            if let (Some(steps), Some(old)) = (definitions, &previous) {
                report.push(' ');
                report.push_str(&link.audit_delta(old, steps)?);
            }
            reports.push(report);
            if let Some(n) = audit {
                reports.push(format!(
                    "public padding test {}",
                    field.audit(&self.gates, &f, Some(n), root)?.report
                ));
            }
            previous = Some(words);
        }
        Ok(reports.join("\n"))
    }
}

#[test]
fn decimal_width_boundaries() {
    // An independent printer supplies 2^(16n)-1 and 2^(16n), crossing
    // every decimal block boundary throughout the supported widths.
    for n in 1usize..=32 {
        let mut max = vec![u32::MAX; n.div_ceil(2)];
        if n % 2 == 1 {
            max[n / 2] = u32::from(u16::MAX);
        }
        let text = no_numbers::decimal_limbs(max);
        let expected = vec![RADIX - 1; n];
        assert_eq!(digits(&text, n).unwrap(), expected);
        assert_eq!(digits(&format!("{text:0>160}"), n).unwrap(), expected);
        let mut next = vec![0; n / 2 + 1];
        next[n / 2] = 1 << (16 * (n % 2));
        assert!(digits(&no_numbers::decimal_limbs(next), n).is_err());
    }
}

// Place products on every side of the declared boundary. A high
// nonzero coefficient and a carry out of the last digit both fail.
#[test]
fn product_offsets() {
    for n in 1..=32 {
        let mut a = [0; 32];
        let mut b = [0; 32];
        for i in 0..n {
            a[i] = RADIX - 1;
            for j in 0..n {
                let column = i + j;
                for y in [0, 1, RADIX - 1] {
                    b[j] = y;
                    let product = (RADIX - 1) * y;
                    let mut digits = [0; 32];
                    let mut outside = false;
                    for (k, limb) in [(column, product % RADIX), (column + 1, product / RADIX)] {
                        if k < n {
                            digits[k] = limb;
                        } else {
                            outside |= limb != 0;
                        }
                    }
                    assert_eq!(
                        arithmetic(true, &a[..n], &b[..n]),
                        (!outside).then_some(digits)
                    );
                }
                b[j] = 0;
            }
            a[i] = 0;
        }
    }
}

#[test]
fn full_fields_follow_unicode_whitespace() {
    let compare = |line: &str| {
        let mut expected = line.split_whitespace();
        if expected.next() == Some("$values") {
            assert!(value_fields(line).unwrap().eq(expected), "{line:?}");
        } else {
            assert_eq!(
                value_fields(line).err().as_deref(),
                Some("expected $values")
            );
        }
    };
    for text in [
        "",
        " ",
        "\t$values",
        "$values0",
        "$values\u{b}1 ",
        "$values 2",
    ] {
        compare(text);
    }
    // Move both separators and non-separators through the entire
    // range of decimal lengths, including a final unterminated word.
    for n in 0..=160 {
        let run = "3".repeat(n);
        for c in ('\0'..=' ').chain([
            '\u{7f}', '\u{85}', '\u{a0}', '\u{2003}', '\u{200b}', '\u{3000}', 'λ', '𐀀',
        ]) {
            compare(&format!("\u{3000}$values  {run}{c}7\t\r{c}{run}"));
        }
    }
}
