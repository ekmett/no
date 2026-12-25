import CaseReduct

/- A batch contains the original source, both graphs produced by Rust,
   the original event rows and a second well-formed candidate graph.
   Only the original term must have a linked typing derivation. -/
open No

private def compareMethod (source dag rows actual other : String) : Option Unit := do
  let plan ← EventProof.planText dag source
  let record ← EventProof.valuesText rows dag source
  guard (EventProof.linkText dag source plan record)
  guard (EventText.observes source dag actual)
  let _ ← EventText.readGraph (← EventText.header source) other
  guard (!EventText.observes source dag other)

-- The comparison also supplies the premises of the preservation theorem.
example {source dag rows actual other}
    (ok : compareMethod source dag rows actual other = some ()) :
    ∃ h g j r rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ EventText.readGraph h actual = some r ∧
      r.expand 256 r.root = some rhs ∧ EventText.TypedReduct g j rhs := by
  simp [compareMethod,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,link,seen,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,src,graph,built,_,_,output,exp,_,_,typed⟩ :=
    EventText.observed_reduct link seen
  exact ⟨_,_,_,_,_,src,graph,built,output,exp,typed⟩

def main : IO Unit := do
  let batches := (← (← IO.getStdin).readToEnd).trim.splitOn "\n\n"
  unless batches.length % 5 = 0 do throw (IO.userError "incomplete case comparison")
  for i in [:batches.length / 5] do
    let src :: dag :: rows :: actual :: other :: _ := batches.drop (5*i)
      | throw (IO.userError "missing case")
    if (compareMethod src (dag ++ "\n") (rows ++ "\n") (actual ++ "\n") (other ++ "\n")).isNone then
      throw (IO.userError s!"case reduction disagreed in batch {i}")
  IO.println s!"Checked {batches.length / 5} ordinary case outputs and alternatives"
