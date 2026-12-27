import LFRelativeProof
import LFRelativeRefute

/- Only the two source-only readouts request this extra diagnosis.
   Reuse the selected target or, on failure, its validated preflight.
   Supplied evidence and proof writers keep the ordinary selector. -/
namespace No.LFRelativeDiagnostic
set_option autoImplicit false
open LFRelativeRoute (inspect select)
open LFRelativeSearch (Solution)

inductive Failure (ε : Type) where
  | refuted
  | original (reason : ε)

def Failure.message {ε : Type} (render : ε → String) : Failure ε → String
  | .refuted => "no inhabitant in the relative LF checker"
  | .original reason => render reason

variable {path source : String}

def solveAt (result : LFRelativeRoute.Inspection path source)
    (eq : inspect path source = result) :
    Except (Failure LFRelativeSearch.Failure) (Solution path source) :=
  match result with
  | .error pending =>
    if pending.any (fun p => LFRelative.Horn.refute p.s) then .error .refuted
    else .error (.original .unsupported)
  | .ok a => (LFRelativeSearch.solveAt (.ok a) eq).mapError .original

def solve (path source : String) := solveAt (inspect path source) rfl

theorem solveAt_eq (result : LFRelativeRoute.Inspection path source)
    (eq : inspect path source = result) : solveAt result eq = solve path source := by
  subst result
  rfl

def values (path source : String) : Except (Failure LFRelativeSearch.Failure) String :=
  (solve path source).map Solution.text

def render (result : Except (Failure LFRelativeSearch.Failure) (Solution path source)) :
    Except (Failure LFRelativeProof.Failure) String :=
  match result with
  | .error .refuted => .error .refuted
  | .error (.original why) => .error (.original (.source why))
  | .ok s => (LFRelativeProof.showWords s.t s.words).mapError .original

def proof (path source : String) := render (solve path source)

#print axioms solveAt_eq
#print axioms values
#print axioms proof
end No.LFRelativeDiagnostic
