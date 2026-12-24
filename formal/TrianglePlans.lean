import Triangle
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
    unless actual = some expected do
      throw (IO.userError s!"plan mismatch at width {width}")
  IO.println "All 32 decoded plans agree with the Lean triangle theorem."
