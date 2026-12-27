import ModuleFiles
import OpenLawComparison

namespace No.EventText.ModuleFiles
open ModuleSnapshot (Snapshot)
open System (FilePath)

-- A module header has at most one terminal %synth. Any directive
-- outside the sequence grammar keeps its existing route.
def otherDirective (t : String) : Bool :=
  t.startsWith "%" && t != "%synth" && t != "%query" && t != "%check"

-- Inspect the prior snapshot policy only at a potential overlap.
-- Even a decision whose chosen service declines has priority.
def needsSnapshot (ts : List String) (snap : Snapshot) : Bool :=
  if !ts.contains "=" then false
  else if ts.any otherDirective ||
      (!ts.contains "%query" && !ts.contains "%check" && ts.count "%synth" < 2) then true
  else (No.OpenLawRoute.decide snap).isSome

def spine {σ : Type} (path : FilePath) (entry : EStateM IO.Error σ String)
    (load : Loader σ) : EStateM IO.Error σ (String ⊕ Snapshot) := do
  match ← route path entry load with
  | .inr (snap,_,_) => return .inr snap
  | .inl (raw,code) =>
    if needsSnapshot (No.LFSyntax.tokens code) (snapshot path raw []) then
      return .inr (snapshot path raw [])
    return .inl raw

def readSpine (path : FilePath) : IO (String ⊕ Snapshot) :=
  spine path (bounded path ModuleSource.maxBytes) (collect path)

#print axioms readSpine

end No.EventText.ModuleFiles
