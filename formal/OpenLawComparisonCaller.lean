import OpenLawComparison

/- A request for the first solution can fail without affecting replay.
   An explicit record or graph never calls the search procedure. -/
namespace No.OpenLaw.Related
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open LFProducer.IndexedCaller (render)
open OpenLawRoute (openRecord linkRecord writeRecord)

variable {snap : Snapshot} (v : Selected snap)

def Selected.header : EventText.Header :=
  {v.problem.request.layout.header with target := v.problem.frame.expanded}

def Selected.showSource : Except String String := do
  let caller ← match v.result with
    | .choices t => do
      let some raw := t.decode (← t.solve) | throw "invalid comparison assignment"
      pure raw
    | .direct body .. => pure (EventText.closeLams v.problem.frame.binders.length body)
    | .incompatible .. => throw inconsistent
  let some text := render v.header caller | throw "unsupported LF caller display"
  return text

def Selected.showRecord (record : String) : Option String := do
  let t ← v.target
  openRecord v.header t.tape t.decode record

def Selected.values (graph : Option String) : Except String String := do
  let some t := v.target | throw v.diagnostic
  let words ← match graph with
    | none => t.solve
    | some dag =>
      match t.project dag with
      | some ws => pure ws
      | none => throw "rejected linear application assignment"
  let some text := writeRecord t.tape words | throw "invalid comparison record"
  return text

def Selected.link (plan record : String) (graph : Option String) : Bool :=
  v.target.bind (fun t => linkRecord t.tape t.text t.project plan record graph) == some true

#print axioms Selected.values
#print axioms Selected.showSource
#print axioms Selected.link
end No.OpenLaw.Related
