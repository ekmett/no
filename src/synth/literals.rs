use super::Choice;
use crate::decoder::Decoder;
use crate::lf::{Id, Kernel, Node};
use crate::number::{decimal_limbs, one, zero, Digits, Pool, Word};
use crate::solver::Offers;

fn choose(d: &mut Decoder, k: &mut Kernel, p: &mut Pool) -> Result<Option<usize>, String> {
    k.tick()?;
    Ok(d.lf_uniform(k, 2, p))
}

// Payloads give the low bits of x+1 first. The stop supplies its high 1.
fn literal(
    d: &mut Decoder,
    k: &mut Kernel,
    p: &mut Pool,
    signed: bool,
) -> Result<Option<(bool, Vec<u32>)>, String> {
    let negative = if signed {
        let Some(sign) = choose(d, k, p)? else {
            return Ok(None);
        };
        sign != 0
    } else {
        false
    };
    let mut bits = 0usize;
    let mut words = Vec::new();
    loop {
        let Some(more) = choose(d, k, p)? else {
            return Ok(None);
        };
        let b = if more == 0 {
            1
        } else {
            if !d.literal_step() {
                return Ok(None);
            }
            let Some(low) = choose(d, k, p)? else {
                return Ok(None);
            };
            low as u32
        };
        if bits % 32 == 0 {
            words.push(0u32);
        }
        words[bits / 32] |= b << (bits % 32);
        if more == 0 {
            break;
        }
        bits += 1;
    }
    for x in &mut words {
        let (v, carry) = x.overflowing_sub(1);
        *x = v;
        if !carry {
            break;
        }
    }
    Ok(Some((negative, words)))
}

fn flip(p: &mut Pool, x: Word) -> Word {
    let mut r = zero();
    p.sub(&mut r, x);
    r
}

fn width(p: &Pool, x: Word) -> usize {
    match p.digits(x) {
        Digits::Inline(_) => 1,
        Digits::Pooled(v) => v.len().div_ceil(8) + 1,
    }
}

pub(super) fn select(
    d: &mut Decoder,
    k: &mut Kernel,
    p: &mut Pool,
    signed: bool,
    choices: &[Choice],
    offer: Option<&mut Offers>,
) -> Result<Option<Id>, String> {
    let Some((negative, digits)) = literal(d, k, p, signed)? else {
        return Ok(None);
    };
    let mut numbers = Pool::new();
    let mut w = digits.len() + 1;
    k.charge(w.saturating_mul(w).saturating_mul(3));
    k.check_budget()?;
    let mut rank = numbers.integer(&decimal_limbs(digits));
    let mut cuts = Vec::new();
    // Only actual literal positions count; an equal named body keeps its own address.
    for choice in choices {
        k.tick()?;
        let super::Choice::Rule(rule) = choice else {
            continue;
        };
        if rule.current().is_some() || rule.resolve.is_some() {
            continue;
        }
        let n = match k.node(rule.head) {
            Node::Num(n) if !negative => n,
            Node::Integer(n) if negative => n,
            _ => continue,
        };
        w = w.max(width(k.pool(), n));
        k.charge(w);
        k.check_budget()?;
        let x = numbers.import(k.pool(), n);
        let x = if negative { flip(&mut numbers, x) } else { x };
        cuts.push((x, x));
    }
    if let Some(m) = offer {
        m.literal_spans(k, &mut numbers, &mut cuts, negative, &mut w)?;
    }
    k.charge(
        (w + 1).saturating_mul(
            cuts.len()
                .saturating_mul(3 + cuts.len().max(1).ilog2() as usize),
        ),
    );
    k.check_budget()?;
    cuts.sort_unstable_by(|(a, _), (b, _)| {
        if numbers.less(*a, *b) {
            std::cmp::Ordering::Less
        } else if a.same(*b) {
            std::cmp::Ordering::Equal
        } else {
            std::cmp::Ordering::Greater
        }
    });
    let mut floor = zero();
    for (mut lo, mut hi) in cuts {
        if numbers.less(rank, lo) {
            break;
        }
        if numbers.less(hi, floor) {
            continue;
        }
        if numbers.less(lo, floor) {
            lo = floor;
        }
        numbers.add(&mut hi, one());
        floor = hi;
        numbers.sub(&mut hi, lo);
        numbers.add(&mut rank, hi);
    }
    k.charge((w + 1).saturating_mul(w + 1));
    k.check_budget()?;
    if negative && rank.same(zero()) {
        return Ok(Some(k.push(Node::Integer(zero()))));
    }
    if negative {
        rank = flip(&mut numbers, rank);
    }
    Ok(Some(k.import_literal(&numbers, rank)))
}
