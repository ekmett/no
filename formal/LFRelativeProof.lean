import LFRelativeSearch
import LFRelativeReadback
import CoreCallerText

/- A supplied record fixes the caller to print. A failed decoding,
   check or display cannot request another caller from search. -/
namespace No.LFProducer.IndexedCaller
set_option autoImplicit false

def display {source path : String} (old : Applications.Target source path) (ws : List Nat) :=
  (recover old ws).bind (render old.header)

end No.LFProducer.IndexedCaller

namespace No.LFRelativeSearch.Target
set_option autoImplicit false
variable {source path : String}

def display : Target source path → List Nat → Option String
  | .relative t => t.display
  | .ground t => t.display
  | .bridge old p _ => fun ws =>
    -- Preserve the original reader and its visibility policy whenever
    -- it recovers a term. Both decoders use only the supplied words.
    match LFProducer.recover old p ws with
    | some e => LFRelative.Readback.render p.s e
    | none => LFProducer.IndexedCaller.display old ws
  | .indexed old _ _ => LFProducer.IndexedCaller.display old
  | .ordinary old _ _ => fun ws =>
    (LFProducer.CoreCaller.recover old ws).bind (LFProducer.CoreCaller.render old.header)

def render (t : Target source path) (words : List Nat) : Option String :=
  if Record.check t.tape words then t.display words else none

end No.LFRelativeSearch.Target

namespace No.LFRelativeProof
set_option autoImplicit false

inductive Failure where
  | source (reason : LFRelativeSearch.Failure)
  | unavailable
  | invalid
  | display

def Failure.message : Failure → String
  | .source .legacy => "LF proof search is unsupported for this application plan"
  | .unavailable => "LF proof readback is unsupported for this application plan"
  | .source .proposal => "search did not find a caller for this plan. Supply a checked record."
  | .source reason => reason.message
  | .invalid => "invalid relative LF application record"
  | .display => "checked LF caller cannot be displayed within the supported syntax or limits"

def showWords {source path : String} (t : LFRelativeSearch.Target source path)
    (words : List Nat) : Except Failure String :=
  (t.display words).elim (.error .display) .ok

def fromSource (path source : String) : Except Failure String :=
  match LFRelativeSearch.solve path source with
  | .error reason => .error (.source reason)
  | .ok s => showWords s.t s.words

-- Resolve the source before opening the record, preserving the old
-- refusal for an application plan that requires a graph.
def prepareAt {source path : String}
    (search : Except LFRelativeSearch.Failure (LFRelativeSearch.Target source path)) :
    Except Failure (String → Except Failure String) :=
  match search with
  | .error .legacy => .error .unavailable
  | .error reason => .error (.source reason)
  | .ok t => .ok fun record => do
    let some words := Boundary.record t.tape record | throw .invalid
    unless Record.check t.tape words do throw .invalid
    showWords t words

def prepare (path source : String) := prepareAt (LFRelativeSearch.lookup path source)

def fromRecord (path source record : String) : Except Failure String := do
  (← prepare path source) record

#print axioms fromSource
#print axioms fromRecord
end No.LFRelativeProof
