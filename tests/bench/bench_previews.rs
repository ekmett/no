// Cost of one range request, after the live document has been checked.
use super::*;
use std::time::Instant;

#[test]
#[ignore = "compare checked and cold editor actions"]
fn preview_cost() {
    println!("kind,before,count,after,cold_ns,prefix_ns");
    for (kind, before, count, after) in [
        ("explicit", 0, 1, 5000),
        ("explicit", 2500, 1, 0),
        ("explicit", 500, 128, 0),
        ("synth", 200, 48, 0),
        ("hole", 1000, 1, 0),
    ] {
        let mut text = "u : type\nv : u\n".to_string();
        for i in 0..before {
            text.push_str(&format!("left{i} = {i}\n"));
        }
        for i in 0..count {
            text.push_str(&match kind {
                "explicit" => format!("id{i} : A -o A = x => x\n"),
                "synth" => format!("%synth g{i} : u\n"),
                _ => "copy : A -o A = _\n".into(),
            });
        }
        for i in 0..after {
            text.push_str(&format!("right{i} = {i}\n"));
        }
        let stop = Interrupt::default();
        let mut doc =
            Analysis::new("entry.no", text, 1).check(|_, _, _| Ok(Rc::default()), &stop, None);
        let msg=Json::parse(&format!(r#"{{"range":{{"start":{{"line":{},"character":0}},"end":{{"line":{},"character":0}}}}}}"#,before+2,before+count+2)).unwrap();
        let run = |d: &Document| d.actions("entry.no", &msg, msg.root, true, &stop).unwrap();
        let expected = run(&doc);
        assert_eq!(expected.matches("documentChanges").count(), count);
        let mut samples = [[0; 9]; 2];
        for i in 0..9 {
            for j in [i % 2, (i + 1) % 2] {
                let saved = if j == 0 { doc.prefix.take() } else { None };
                let now = Instant::now();
                let result = run(&doc);
                samples[j][i] = now.elapsed().as_nanos();
                assert_eq!(result, expected);
                if saved.is_some() {
                    doc.prefix = saved;
                }
            }
        }
        for row in &mut samples {
            row.sort_unstable();
        }
        println!(
            "{kind},{before},{count},{after},{},{}",
            samples[0][4], samples[1][4]
        );
    }
}
