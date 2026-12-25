import CaseFlow

/- A batch contains the original source, both graphs produced by Rust,
   the original event rows and a second well-formed candidate graph.
   Only the original term must have a linked typing derivation. -/
open No

private def compare (source dag rows actual other : String) : Option Unit := do
  let plan ← EventProof.planText dag source
  let record ← EventProof.valuesText rows dag source
  guard (EventProof.linkText dag source plan record)
  guard (EventText.observes source dag actual)
  let _ ← EventText.readGraph (← EventText.header source) other
  guard (!EventText.observes source dag other)

def main : IO Unit := do
  let batches := (← (← IO.getStdin).readToEnd).trim.splitOn "\n\n"
  unless batches.length % 5 = 0 do throw (IO.userError "incomplete case comparison")
  for i in [:batches.length / 5] do
    let src :: dag :: rows :: actual :: other :: _ := batches.drop (5*i)
      | throw (IO.userError "missing case")
    if (compare src (dag ++ "\n") (rows ++ "\n") (actual ++ "\n") (other ++ "\n")).isNone then
      throw (IO.userError s!"case reduction disagreed in batch {i}")
  IO.println s!"Checked {batches.length / 5} ordinary case outputs and alternatives"
