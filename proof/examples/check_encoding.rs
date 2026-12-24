//! Compare the actual decimal parser and streaming commitment input
//! to the byte sequence independently evaluated by Lean.
#[allow(dead_code)]
#[path = "../src/record.rs"]
mod record;
use std::io::{self, BufRead};

fn main() {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split_whitespace();
        let width = parts.next().unwrap().parse::<usize>().unwrap();
        let fields: Vec<_> = parts.by_ref().take(3).collect();
        let expected: Vec<_> = parts.map(|x| x.parse::<u8>().unwrap()).collect();
        assert_eq!(expected.len(), 4 * width / 8);
        let plan =
            record::Graph::parse(format!("NO-NAT-1 {width}\nv\nk 01\nv\nv\neq 0 3\n")).unwrap();
        let values = plan
            .words(&format!("$values {}", fields.join(" ")))
            .unwrap();
        let mut h = blake3::Hasher::new();
        plan.absorb(&mut h, &values);
        assert_eq!(
            h.finalize(),
            blake3::hash(&expected),
            "width {width} case {count}"
        );
        count += 1;
    }
    assert_eq!(count, 256);
    println!("Integer opening: {count} Lean payloads match the Rust streaming hash");
}
