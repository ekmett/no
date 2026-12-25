//! Shared multiplication table for the CPU opening and CUDA controls.
use std::{collections::BTreeMap, fmt::Write};

// The first axis is reconstructed by affine replay. The second is private.
// Sharing equal products keeps the 96 x 96 case under the wire limit.
pub(crate) fn instance(side: usize) -> (String, String) {
    let mut plan = String::from("NO-NAT-1 256\n");
    let mut record = String::from("$values");
    let mut wires = 0;
    let mut declare = |value: usize, zeros| {
        plan.push_str("v\n");
        write!(record, " {value}{}", "0".repeat(zeros)).unwrap();
        wires += 1;
        wires - 1
    };
    let x: Vec<_> = (1..=side + 1).map(|i| declare(i, 32)).collect();
    let y: Vec<_> = (1..=side).map(|j| declare(j, 32)).collect();
    let mut gates = String::new();
    for pair in x.windows(2) {
        writeln!(gates, "add {} {} {}", x[0], pair[0], pair[1]).unwrap();
    }
    let mut products = BTreeMap::new();
    for (i, a) in x[1..].iter().enumerate() {
        for (j, b) in y.iter().enumerate() {
            let value = (i + 2) * (j + 1);
            let z = products.entry(value).or_insert_with(|| declare(value, 64));
            writeln!(gates, "mul {a} {b} {z}").unwrap();
        }
    }
    plan.push_str(&gates);
    record.push('\n');
    (plan, record)
}
