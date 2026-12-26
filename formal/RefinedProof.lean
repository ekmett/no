import RefinedSourceSolve
import RefinedReadback

/- A supplied record and a source-only search are separate inputs.
   Both print a caller from the exact words of the selected plan. -/
namespace No.RefinedProof
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open RefinedReadback (render)

inductive Failure where
  | source (reason : RefinedSourceSolve.Failure)
  | invalid
  | display

def Failure.message : Failure → String
  | .source .unsupported => "unsupported source for class-function proof readback"
  | .source .unreachable => RefinedSourceSolve.Failure.unreachable.message
  | .invalid => "invalid class-function refinement record"
  | .display => "cannot display the checked class-function proof"

def fromSource (snap : Snapshot) : Except Failure String :=
  match RefinedSourceSolve.solve snap with
  | .error reason => .error (.source reason)
  | .ok s => (render s.t s.r s.front s.words).elim (.error .display) .ok

def fromRecord (snap : Snapshot) (record : String) : Except Failure String :=
  match ModuleApplications.target snap with
  | some t =>
    match front : t.front with
    | .refined r =>
      ((Boundary.record t.tape record).bind (render t r front)).elim (.error .invalid) .ok
    | _ => .error (.source .unsupported)
  | none => .error (.source .unsupported)

#print axioms fromSource
#print axioms fromRecord
end No.RefinedProof
