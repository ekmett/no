import Judgment
import PlanText

/- Compare the actual exported plans against the object of checked_iff.
   Compare the decoded slots and gates at each width. Cryptographic commitments still bind raw bytes. -/
open No

def main (args : List String) : IO Unit := do
  unless args.length == 32 do
    throw (IO.userError "expected one plan per width, 16 through 512")
  for (path,i) in args.zipIdx do
    let width := 16 * (i+1)
    let actual := TextRecord.decodePlan (← IO.FS.readFile path)
    let expected := Lowering.compile (Triangle.program width)
    let some parsed := actual | throw (IO.userError "failed to decode triangle plan")
    unless Scalar.validate parsed Judgment.annotated do
      throw (IO.userError s!"invalid LF lowering at width {width}")
    let valid := fun p => Scalar.validate p Judgment.annotated
    -- Every gate matters in this example. Literal and final output
    -- mutations must also fail when the number of gates is unchanged.
    for j in [:parsed.gates.length] do
      if valid {parsed with gates := parsed.gates.eraseIdx j} then
        throw (IO.userError s!"accepted missing gate {j}")
    for wrong in [{parsed with slots := parsed.slots.set 2 (some 26)},
                  {parsed with slots := parsed.slots.dropLast},
                  {parsed with gates := parsed.gates.dropLast ++ [.eq 8 8]},
                  {parsed with gates := parsed.gates ++ [.lt 1 0]}] do
      if valid wrong then throw (IO.userError "accepted wrong plan")
    unless valid {parsed with gates := parsed.gates.reverse ++ parsed.gates} do
      throw (IO.userError "repeating and reordering the obligations changed the judgment")
    unless parsed = expected do
      throw (IO.userError s!"plan mismatch at width {width}")
  IO.println "All 32 decoded plans agree with the Lean triangle theorem."
