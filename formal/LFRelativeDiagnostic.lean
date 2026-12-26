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

def solve (path source : String) :
    Except (Failure LFRelativeSearch.Failure) (Solution path source) :=
  match inspected : inspect path source with
  | .error pending =>
    if pending.any (fun p => LFRelative.Horn.refute p.s) then .error .refuted
    else .error (.original .unsupported)
  | .ok a =>
    match found : LFRelativeSearch.available a with
    | none => .error (.original .legacy)
    | some t =>
      have chosen : select path source = some t.selection := by
        rw [select,inspected,← LFRelativeSearch.available_iff.mp found]
        rfl
      (LFRelativeSearch.answer t chosen).mapError .original

def values (path source : String) : Except (Failure LFRelativeSearch.Failure) String :=
  (solve path source).map Solution.text

def proof (path source : String) : Except (Failure LFRelativeProof.Failure) String :=
  match solve path source with
  | .error .refuted => .error .refuted
  | .error (.original why) => .error (.original (.source why))
  | .ok s => (LFRelativeProof.showWords s.t s.words).mapError .original

#print axioms values
#print axioms proof
end No.LFRelativeDiagnostic
