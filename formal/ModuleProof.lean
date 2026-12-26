import ClassReadback
import ModuleSearch
import RefinedProof

/- The source alone fixes the plan and the display grammar. A supplied
   full or compact record bypasses the default assignment. -/
namespace No.ModuleProof
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target)

inductive Failure where
  | source (reason : RefinedSourceSolve.Failure)
  | invalid
  | display

def Failure.message : Failure → String
  | .source .unsupported => "unsupported source for class proof readback"
  | .source .unreachable => RefinedSourceSolve.Failure.unreachable.message
  | .invalid => "invalid class proof record"
  | .display => "class caller cannot be checked or displayed"

variable {snap : Snapshot}

def render (t : Target snap) (ws : List Nat) : Option String :=
  match front : t.front with
  | .refined r => RefinedReadback.render t r front ws
  | _ => ClassReadback.render t ws

def fromSolution (result : Except RefinedSourceSolve.Failure (ModuleSearch.Solution snap)) :
    Except Failure String :=
  match result with
  | .error why => .error (.source why)
  | .ok s => (render s.t s.words).elim (.error .display) .ok

def fromSource (snap : Snapshot) : Except Failure String :=
  fromSolution (ModuleSearch.solve snap)

def fromRecordAt (t : Target snap) (record : String) : Except Failure String :=
  match t.front with
  | .ordinary _ => .error (.source .unsupported)
  | _ =>
    match Boundary.record t.tape record with
    | none => .error .invalid
    | some ws => (render t ws).elim (.error .display) .ok

def fromRecord (snap : Snapshot) (record : String) : Except Failure String :=
  match target snap with
  | none => .error (.source .unsupported)
  | some t => fromRecordAt t record

theorem source_at {t : Target snap} (built : target snap = some t) :
    fromSource snap = fromSolution (ModuleSearch.solveAt t built) := by
  rw [fromSource,ModuleSearch.solve_at built]

theorem record_at {t : Target snap} (built : target snap = some t) (record : String) :
    fromRecord snap record = fromRecordAt t record := by
  rw [fromRecord,built]

#print axioms source_at
#print axioms record_at
#print axioms fromSource
#print axioms fromRecord
end No.ModuleProof
