import ProjectedOpen

/- A batch contains the original source, both graphs produced by Rust,
   the original event rows and a second well-formed candidate graph.
   The source proof suffices for typing. An optional second set of
   rows checks the result independently when it can be annotated. -/
open No

private def checkRows (source dag rows : String) : Option Unit := do
  let plan ← EventProof.planText dag source
  let record ← EventProof.valuesText rows dag source
  guard (EventProof.linkText dag source plan record)

private def compareMethod (observes : String → String → String → Bool)
    (source dag rows actual other : String) : Option Unit := do
  checkRows source dag rows
  guard (observes source dag actual)
  let _ ← EventText.readGraph (← EventText.header source) other
  guard (!observes source dag other)

-- The comparison also supplies the premises of the preservation theorem.
example {source dag rows actual other}
    (ok : compareMethod EventText.observes source dag rows actual other = some ()) :
    ∃ h g j r rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ EventText.readGraph h actual = some r ∧
      r.expand 256 r.root = some rhs ∧ EventText.TypedReduct g j rhs := by
  simp [compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,src,graph,built,_,_,output,exp,_,_,typed⟩ :=
    EventText.observed_reduct link seen
  exact ⟨_,_,_,_,_,src,graph,built,output,exp,typed⟩

-- Even a projected inline handler beneath lambdas can lose its
-- expected type. No event rows from the evaluator's result are needed.
example {source dag rows actual other}
    (ok : compareMethod EventText.observesUnder source dag rows actual other = some ()) :
    ∃ h g j r d rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ EventText.readGraph h actual = some r ∧
      r.expand 256 r.root = some rhs ∧ EventText.CaseUnder h g d rhs ∧
      EventText.TypedReduct g j rhs := by
  simp [compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen,_⟩ := ok
  exact EventText.observed_under link seen

example {source dag rows actual other}
    (ok : compareMethod EventText.observesProjected source dag rows actual other = some ()) :
    ∃ h g j r p rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ EventText.readGraph h actual = some r ∧
      r.expand 256 r.root = some rhs ∧ EventText.ProjectedUnder h g p rhs ∧
      EventText.TypedReduct g j rhs := by
  simp [compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen,_⟩ := ok
  exact EventText.observed_projected link seen

private def compareUnder (source dag rows actual other output : String) : Option Unit := do
  compareMethod EventText.observesUnder source dag rows actual other
  checkRows source actual output

example {source dag rows actual other output}
    (ok : compareUnder source dag rows actual other output = some ()) :
    ∃ h g j r k d rhs, EventText.header source = some h ∧
      EventText.readGraph h dag = some g ∧ EventProof.interpret h dag = some j ∧ j.valid ∧
      EventText.readGraph h actual = some r ∧ EventProof.interpret h actual = some k ∧ k.valid ∧
      r.expand 256 r.root = some rhs ∧ EventText.CaseUnder h g d rhs ∧
      EventText.TypedReduct g j rhs ∧ Usage.run k.flow = Usage.run j.flow := by
  simp [compareUnder,compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨_,_,_,_,link⟩,seen,_⟩,_,_,_,_,checked⟩ := ok
  exact EventText.compared_under link seen checked

def main : IO Unit := do
  let batches := (← (← IO.getStdin).readToEnd).trim.splitOn "\n\n"
  unless batches.length % 6 = 0 do throw (IO.userError "incomplete case comparison")
  for i in [:batches.length / 6] do
    let src :: dag :: rows :: actual :: other :: output :: _ := batches.drop (6*i)
      | throw (IO.userError "missing case")
    let dag := dag ++ "\n"
    let rows := rows ++ "\n"
    let actual := actual ++ "\n"
    let other := other ++ "\n"
    let comparison := if output = "root" then
        compareMethod EventText.observes src dag rows actual other
      else if output = "under" then
        compareMethod EventText.observesUnder src dag rows actual other
      else if output = "projected" then
        compareMethod EventText.observesProjected src dag rows actual other
      else compareUnder src dag rows actual other (output ++ "\n")
    if comparison.isNone then
      throw (IO.userError s!"case reduction disagreed in batch {i}")
  IO.println s!"Checked {batches.length / 6} case outputs and alternatives"
