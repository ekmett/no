import ModuleFiles
import GoldSpineDispatch

/- Convert only after the public loader has classified the entry.
   The graph action is delayed until the selected route permits it. -/
namespace No.SpineAcquire
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open GoldSpineDispatch (Route Claim choose)
open GoldLFAdmission (Source)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (Job)

variable {σ : Type}

def input (limit : Nat) (read : BoundedRead.Pull IO.Error σ) :=
  BoundedRead.limited read limit (fun _ => IO.userError s!"input exceeds {limit} bytes")

def source (path : String) : String ⊕ Snapshot → Source
  | .inl raw => .file path raw.toUTF8
  | .inr snap => .modules snap

def select (path : String) (entry : EStateM IO.Error σ (String ⊕ Snapshot)) :
    EStateM IO.Error σ Route := do
  return choose (source path (← entry))

def readLimited (path : String) (limit : Nat) : IO ByteArray :=
  IO.FS.withFile path .read fun h => input limit h.read

def spineSource (source : String) :=
  select source (EventText.ModuleFiles.readSpine source)

abbrev Graph (σ : Type) := Unit → EStateM IO.Error σ ByteArray
abbrev Prepared := Except String (Option String × Job)

def writer (hash : Suite) (mode : Mode) (entry : EStateM IO.Error σ Route)
    (graph : Option (Graph σ)) : EStateM IO.Error σ Prepared := do
  let route ← entry
  let request ← match graph with
    | none => pure none
    | some get => do
      if let some reason := route.stop then return .error reason
      pure (some (← get ()))
  return (route.writer hash mode request).map (route.notice mode, ·)

def reader (hash : Suite) (mode : Mode) (report : Route → Claim → String)
    (entry : EStateM IO.Error σ Route) :
    EStateM IO.Error σ (Except String (String × GoldVerifierInput.Read)) := do
  let route ← entry
  return (route.prepare hash mode).map fun (claim,r) => (report route claim,r)

#print axioms writer
#print axioms reader
end No.SpineAcquire
