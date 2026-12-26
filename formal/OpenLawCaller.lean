import OpenLawRoute
import CoreCallerText

/- Render the selected caller with the checked binder domains.
   The original declarations and graph remain authoritative when
   projecting an input or checking a link. -/
namespace No.OpenLawRoute
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open LFProducer.IndexedCaller (render)
variable {snap : Snapshot} (v : Selected snap)

def determined :=
  "no private choice remains for this plan. Use --spine-proof SOURCE to display the public caller."

-- Exposing the domain is needed to read projections on an alias.
-- Only the type of the goal changes. Keep all names in their slots.
def Selected.header : EventText.Header :=
  {v.laws.request.layout.header with target := v.laws.frame.expanded}

def Selected.showSource : Option String :=
  v.exampleCaller.bind (render v.header)

def Selected.showRecord (record : String) : Option String := do
  let t ← v.target
  let ws ← Boundary.record t.tape record
  render v.header (← t.decode ws)

def Selected.values (graph : Option String) : Option String := do
  let t ← v.target
  let words ← match graph with
    | none => some t.first
    | some dag => v.project dag
  let text := Compare.words words ++ "\n"
  guard (Boundary.record t.tape text = some words)
  return text

def Selected.link (plan record : String) (graph : Option String) : Bool :=
  let result : Option Bool := do
    let t ← v.target
    guard (plan = t.text)
    let ws ← Boundary.record t.tape record
    match graph with
    | none => return Record.check t.tape ws
    | some dag => return decide (v.project dag = some ws)
  result == some true

#print axioms Selected.values
#print axioms Selected.showRecord
#print axioms Selected.link
end No.OpenLawRoute
