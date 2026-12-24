import Usage

/- Generated differential tests. The interpreter in Usage.lean supplies the
   verdict independently of the No elaborator, checker and proof reader. -/
open No.Usage

private def atoms (d : Nat) := Flow.skip :: (List.range d).map Flow.read

-- Enumerate by size. A binary node costs one plus both children.
private def generate : Nat → Nat → List Flow
  | 0, d => atoms d
  | n+1, d =>
    let same := generate n d
    let unary := (generate n (d+1)).map Flow.bind ++
      same.map Flow.erased ++ same.map Flow.many
    let binary := (List.range (n+1)).flatMap fun k =>
      if _hk : k ≤ n then
        (generate k d).flatMap fun x =>
          (generate (n-k) d).flatMap fun y => [Flow.alt x y, Flow.seq x y]
      else []
    unary ++ binary
termination_by n _ => n
decreasing_by all_goals omega

private def emit : Flow → Nat → String
  | .skip, _ => "0"
  | .read i, d => s!"x{d-1-i}"
  | .seq x y, d => s!"(add {emit x d} {emit y d})"
  | .alt x y, d => s!"(fst <{emit x d}, {emit y d}>)"
  | .bind b, d => s!"(bind (fn x{d} => {emit b (d+1)}))"
  | .erased b, d => s!"(ghost {emit b d})"
  | .many b, d => s!"(reuse {emit b d})"

def main : IO Unit := do
  for n in [0:4] do
    for body in generate n 1 do
      let f := Flow.bind body
      let verdict := if run f [] = some [] then "accept" else "reject"
      IO.println s!"{verdict} {emit f 0}"
