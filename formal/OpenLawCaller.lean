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

-- Both formats of law comparison use the same checked text boundary.
def openRecord (h : EventText.Header) (tape : Record.Plan)
    (decode : List Nat → Option Explicit.Raw) (record : String) : Option String := do
  let ws ← Boundary.record tape record
  render h (← decode ws)

def writeRecord (tape : Record.Plan) (words : List Nat) : Option String := do
  let text := Compare.words words ++ "\n"
  guard (Boundary.record tape text = some words)
  return text

def linkRecord (tape : Record.Plan) (text : String) (project : String → Option (List Nat))
    (plan record : String) (graph : Option String) : Option Bool := do
  guard (plan = text)
  let ws ← Boundary.record tape record
  match graph with
  | none => return Record.check tape ws
  | some dag => return decide (project dag = some ws)

def Selected.showRecord (record : String) : Option String := do
  let t ← v.target
  openRecord v.header t.tape t.decode record

def Selected.values (graph : Option String) : Option String := do
  let t ← v.target
  let words ← match graph with
    | none => some t.first
    | some dag => v.project dag
  writeRecord t.tape words

def Selected.link (plan record : String) (graph : Option String) : Bool :=
  v.target.bind (fun t => linkRecord t.tape t.text v.project plan record graph) == some true

#print axioms Selected.values
#print axioms Selected.showRecord
#print axioms Selected.link
end No.OpenLawRoute
