//! Compare the actual decimal parser and streaming commitment input
//! to the byte sequence independently evaluated by Lean.
use no_proof::Plan;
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
        let plan = Plan::parse(&format!("NO-NAT-1 {width}\nv\nk 01\nv\nv\neq 0 3\n")).unwrap();
        let record = plan
            .record(&format!("$values {}", fields.join(" ")))
            .unwrap();
        assert_eq!(
            record.payload_digest(),
            *blake3::hash(&expected).as_bytes(),
            "width {width} case {count}"
        );
        count += 1;
    }
    assert_eq!(count, 256);
    println!("Integer opening: {count} Lean payloads match the Rust streaming hash");
}
