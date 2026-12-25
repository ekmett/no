import DrawCursor

/- Test-only driver for solver::ambient::cursor_steps. Each line
   supplies clause widths, slot choices, per-call allowances and
   the complete rank/branch/row reply table for a small program. -/
open No.DrawCursor

private def reply : Nat → Option Reply
  | 0 => some .mismatch
  | 1 => some .miss
  | 2 => some .hit
  | 3 => some .error
  | _ => none

private def code : Reply → Nat
  | .mismatch => 0
  | .miss => 1
  | .hit => 2
  | .error => 3

private def steps (line : String) : Option (List String) := do
  let size :: clauses :: calls :: args ← (line.splitOn " ").mapM String.toNat? | failure
  let widths := args.take clauses
  let slots := (args.drop clauses).take size
  let budgets := (args.drop (clauses+size)).take calls
  let table ← (args.drop (clauses+size+calls)).mapM reply
  guard (widths.length == clauses && widths.all (· > 0) && slots.length == size &&
    budgets.length == calls && table.length == size * widths.sum)
  let plan := Plan.fixed widths.toArray fun c =>
    table[c.rank * widths.sum + (widths.take c.branch).sum + c.row]?.getD .error
  let mut s := start size slots
  let mut output := []
  for fuel in budgets do
    let result := next plan s fuel
    let status ← match result.status with
      | .done => some 0
      | .pause => some 1
      | .found _ => some 2
      | .error _ => some 3
      | _ => failure
    let t := result.state
    let pending := match t.pending with
      | none => [0,0,0]
      | some c => [c.rank+1,c.branch,c.row]
    let events := (t.events.take (t.events.length - s.events.length)).reverse
    let trace := events.flatMap fun (c,r) => [c.rank,c.branch,c.row,code r]
    let words := [status,size-t.deck.left,t.events.length] ++ pending ++ trace
    output := String.intercalate " " (words.map toString) :: output
    s := t
  return output.reverse

def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).trim.splitOn "\n" do
    let some rows := steps line | throw (IO.userError "invalid cursor test")
    for row in rows do IO.println row
