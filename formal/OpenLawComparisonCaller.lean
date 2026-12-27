import OpenLawComparison

/- A request for the first solution can fail without affecting replay.
   An explicit record or graph never calls the search procedure. -/
namespace No.OpenLaw
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open LFProducer.IndexedCaller (render)
open OpenLawRoute (openRecord linkRecord writeRecord)

-- Defer search so displaying or linking a submitted proof never
-- consults a proposal, including on a failed graph projection.
structure Writer where
  tape : Record.Plan
  text : String
  decode : List Nat → Option Explicit.Raw
  project : String → Option (List Nat)
  solve : Unit → Except String (List Nat)

namespace Writer
variable (t : Writer)

def source (header : EventText.Header) (caller : Option Explicit.Raw)
    (diagnostic : String) (target : Option Writer) : Except String String := do
  let raw ← match target with
    | some w => do
      let some raw := w.decode (← w.solve ()) | throw "invalid comparison assignment"
      pure raw
    | none =>
      let some raw := caller | throw diagnostic
      pure raw
  let some text := render header raw | throw "unsupported LF caller display"
  return text

def showRecord (header : EventText.Header) (record : String) : Option String :=
  openRecord header t.tape t.decode record

def values (graph : Option String) : Except String String := do
  let words ← match graph with
    | none => t.solve ()
    | some dag =>
      match t.project dag with
      | some ws => pure ws
      | none => throw "rejected linear application assignment"
  let some text := writeRecord t.tape words | throw "invalid comparison record"
  return text

def link (plan record : String) (graph : Option String) : Option Bool :=
  linkRecord t.tape t.text t.project plan record graph

end Writer

namespace Related
variable {snap : Snapshot} (v : Selected snap)

def Selected.header : EventText.Header :=
  {v.problem.request.layout.header with target := v.problem.frame.expanded}

def Target.writer {src} {p : Problem src} (t : Target snap p) : Writer :=
  ⟨t.tape,t.text,t.decode,t.project,fun _ => t.solve⟩

def Selected.showSource : Except String String :=
  Writer.source v.header v.publicCaller v.diagnostic (v.target.map Target.writer)

def Selected.showRecord (record : String) : Option String :=
  v.target.bind fun t => t.writer.showRecord v.header record

def Selected.values (graph : Option String) : Except String String :=
  match v.target with
  | some t => t.writer.values graph
  | none => .error v.diagnostic

def Selected.link (plan record : String) (graph : Option String) : Bool :=
  v.target.bind (fun t => t.writer.link plan record graph) == some true

#print axioms Selected.values
#print axioms Selected.showSource
#print axioms Selected.link
end Related

namespace Template
variable {snap : Snapshot} (v : Selected snap)

def Selected.header : EventText.Header :=
  {v.problem.request.layout.header with target := v.problem.frame.expanded}

def Target.writer {src} {p : Problem src} (t : Target snap p) : Writer :=
  ⟨t.tape,t.text,t.decode,t.project,fun _ => t.solve⟩

def Selected.showSource : Except String String :=
  Writer.source v.header v.publicCaller v.diagnostic (v.target.map Target.writer)

def Selected.showRecord (record : String) : Option String :=
  v.target.bind fun t => t.writer.showRecord v.header record

def Selected.values (graph : Option String) : Except String String :=
  match v.target with
  | some t => t.writer.values graph
  | none => .error v.diagnostic

def Selected.link (plan record : String) (graph : Option String) : Bool :=
  v.target.bind (fun t => t.writer.link plan record graph) == some true

#print axioms Selected.values
#print axioms Selected.showSource
#print axioms Selected.link
end Template
end No.OpenLaw
