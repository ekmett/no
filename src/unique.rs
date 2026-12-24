//! Positive certificates for the number of Sudoku completions, capped at
//! two. A split covers every permitted choice in a cited obligation. For
//! multiplicity we can discard the search tree and keep just two solutions.
const CELLS: usize = 81;
const SLOTS: usize = 4 * CELLS;

fn digits(s: &str) -> Result<Vec<usize>, String> {
    let mut cells = Vec::new();
    for b in s.bytes().filter(|c| !c.is_ascii_whitespace()) {
        if !b.is_ascii_digit() {
            return Err("expected Sudoku digits".to_string());
        }
        cells.push((b - b'0') as usize);
    }
    if cells.len() != CELLS {
        return Err("expected 81 cells".to_string());
    }
    Ok(cells)
}
fn render(cells: &[usize]) -> String {
    cells.iter().map(|&x| (b'0' + x as u8) as char).collect()
}
// Placement ids pack a zero-based cell and zero-based digit.
fn covers(p: usize) -> [usize; 4] {
    let (c, d) = (p / 9, p % 9);
    let (i, j) = (c / 9, c % 9);
    [
        c,
        CELLS + 9 * i + d,
        2 * CELLS + 9 * j + d,
        3 * CELLS + 9 * (3 * (i / 3) + j / 3) + d,
    ]
}
struct Problem {
    owners: Vec<Vec<usize>>,
    clues: Vec<usize>,
}
#[derive(Clone)]
struct Board {
    used: Vec<bool>,
    cells: Vec<usize>,
    left: usize,
}
impl Board {
    fn allowed(&self, p: usize) -> bool {
        covers(p).iter().all(|&i| !self.used[i])
    }
    fn place(&mut self, p: usize) -> Result<(), String> {
        if p >= CELLS * 9 || !self.allowed(p) {
            return Err("conflicting placement".to_string());
        }
        for i in covers(p) {
            self.used[i] = true;
        }
        self.cells[p / 9] = p % 9 + 1;
        self.left -= 1;
        Ok(())
    }
}
impl Problem {
    fn new(raw: &str) -> Result<Self, String> {
        let mut owners = vec![Vec::new(); SLOTS];
        for p in 0..CELLS * 9 {
            for i in covers(p) {
                owners[i].push(p);
            }
        }
        Ok(Self {
            owners,
            clues: digits(raw)?,
        })
    }
    fn start(&self) -> Result<Board, String> {
        let mut b = Board {
            cells: vec![0; CELLS],
            used: vec![false; SLOTS],
            left: CELLS,
        };
        for (i, &x) in self.clues.iter().enumerate() {
            if x != 0 {
                b.place(9 * i + x - 1)?;
            }
        }
        Ok(b)
    }
    fn check(&self, grid: &str) -> Result<Vec<usize>, String> {
        let cells = digits(grid)?;
        let mut b = self.start()?;
        for (i, &d) in cells.iter().enumerate() {
            if d == 0 {
                return Err("incomplete grid".to_string());
            }
            if b.cells[i] == 0 {
                b.place(i * 9 + d - 1)?;
            }
            if b.cells[i] != d {
                return Err("changed clue".to_string());
            }
        }
        Ok(cells)
    }
    fn choices(&self, b: &Board, i: usize) -> Result<Vec<usize>, String> {
        if i >= SLOTS || b.used[i] {
            return Err("expected an uncovered slot".to_string());
        }
        Ok(self.owners[i]
            .iter()
            .copied()
            .filter(|&p| b.allowed(p))
            .collect())
    }
    fn search(&self, b: &Board, work: &mut Work) -> Result<(), String> {
        work.budget = work
            .budget
            .checked_sub(1)
            .ok_or("uniqueness search budget exhausted".to_string())?;
        if b.left == 0 {
            work.log.push_str("done\n");
            work.answers.push(render(&b.cells));
            return Ok(());
        }
        let mut best = SLOTS;
        let mut candidates = Vec::new();
        for i in 0..SLOTS {
            if b.used[i] {
                continue;
            }
            let xs = self.choices(b, i)?;
            if best == SLOTS || xs.len() < candidates.len() {
                best = i;
                candidates = xs;
                if candidates.len() <= 1 {
                    break;
                }
            }
        }
        let kind = match candidates.len() {
            0 => "closed",
            1 => "force",
            _ => "split",
        };
        work.log.push_str(&format!("{} {}\n", kind, best));
        for p in candidates {
            let mut child = b.clone();
            child.place(p)?;
            self.search(&child, work)?;
            if work.answers.len() == 2 {
                break;
            }
        }
        Ok(())
    }
    // No branch selection or guessing here. Recompute only the named
    // nine-way local test, then require one subproof per possible move.
    fn replay(
        &self,
        b: &Board,
        proof: &mut std::str::SplitWhitespace<'_>,
        answer: &mut Option<String>,
    ) -> Result<(), String> {
        let op = proof.next().ok_or("missing proof step".to_string())?;
        if b.left == 0 {
            if op != "done" || answer.is_some() {
                return Err("invalid or repeated completion".to_string());
            }
            *answer = Some(render(&b.cells));
            return Ok(());
        }
        let i = index(proof.next())?;
        let choices = self.choices(b, i)?;
        let expected = match choices.len() {
            0 => "closed",
            1 => "force",
            _ => "split",
        };
        if op != expected {
            return Err(format!(
                "invalid {} step at slot {}: expected {}",
                op, i, expected
            ));
        }
        for p in choices {
            let mut next = b.clone();
            next.place(p)?;
            self.replay(&next, proof, answer)?;
        }
        Ok(())
    }
}
struct Work {
    budget: usize,
    log: String,
    answers: Vec<String>,
}
fn index(s: Option<&str>) -> Result<usize, String> {
    s.and_then(|n| n.parse().ok())
        .ok_or("invalid proof index".to_string())
}
pub fn verify(raw: &str, evidence: &str) -> Result<String, String> {
    let p = Problem::new(raw)?;
    let mut tokens = evidence.split_whitespace();
    let kind = tokens
        .next()
        .ok_or("empty uniqueness certificate".to_string())?;
    match kind {
        "rival" => {
            let a = p.check(tokens.next().unwrap_or(""))?;
            let b = p.check(tokens.next().unwrap_or(""))?;
            let i = index(tokens.next())?;
            if i >= CELLS || a[i] == b[i] {
                return Err("expected a distinguishing cell".to_string());
            }
        }
        "unique" | "empty" => {
            let mut result = None;
            let expected = if kind == "unique" {
                Some(tokens.next().unwrap_or("").to_string())
            } else {
                None
            };
            p.replay(&p.start()?, &mut tokens, &mut result)?;
            if result != expected {
                return Err("wrong solution count or grid".to_string());
            }
        }
        _ => return Err("unknown uniqueness claim".to_string()),
    }
    if tokens.next().is_some() {
        return Err("extra uniqueness evidence".to_string());
    }
    Ok(format!("verified {}\n", kind))
}

pub fn prove(raw: &str, budget: usize) -> Result<String, String> {
    let p = Problem::new(raw)?;
    let mut work = Work {
        budget,
        log: String::new(),
        answers: Vec::new(),
    };
    p.search(&p.start()?, &mut work)?;
    let proof = match work.answers.len() {
        0 => format!("empty\n{}", work.log),
        1 => format!("unique {}\n{}", work.answers[0], work.log),
        _ => {
            let a = &work.answers[0];
            let b = &work.answers[1];
            let i = a
                .bytes()
                .zip(b.bytes())
                .position(|(x, y)| x != y)
                .ok_or("duplicate solutions".to_string())?;
            format!("rival {} {} {}\n", a, b, i)
        }
    };
    verify(raw, &proof)?;
    Ok(proof)
}
