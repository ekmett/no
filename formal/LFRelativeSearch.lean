import LFRelativeRoute
import LFRelativeSolve

/- Select exactly the single-file target used for public verification.
   An existing application plan keeps its original graph-only route. -/
namespace No.LFRelativeSearch
set_option autoImplicit false
open LFRelative (Target SolveFailure)
open LFRelativeRoute (select)

inductive Failure where
  | legacy
  | unsupported
  | search (reason : SolveFailure)

def Failure.message : Failure → String
  | .legacy => "this application plan requires a supplied LF graph"
  | .unsupported => "unsupported or oversized relative LF application source"
  | .search reason => reason.message

def lookup (path source : String) : Except Failure (Target source path) :=
  match select path source with
  | none => .error .unsupported
  | some (.legacy _) => .error .legacy
  | some (.relative t) => .ok t

variable {path source : String} {t : Target source path}

theorem lookup_iff : lookup path source = .ok t ↔ select path source = some (.relative t) := by
  unfold lookup
  rcases select path source with _|⟨_|_⟩ <;> simp

structure Solution (path source : String) where
  t : Target source path
  selected : select path source = some (.relative t)
  words : List Nat
  solved : t.solve = .ok words

def Solution.text (s : Solution path source) := Compare.words s.words ++ "\n"

def answer (target : Target source path)
    (selected : select path source = some (.relative target)) :
    Except Failure (Solution path source) :=
  match hit : target.solve with
  | .error reason => .error (.search reason)
  | .ok words => .ok ⟨target,selected,words,hit⟩

def solve (path source : String) :
    Except Failure (Solution path source) :=
  match selected : lookup path source with
  | .error reason => .error reason
  | .ok target => answer target (lookup_iff.mp selected)

#print axioms lookup_iff
#print axioms solve
end No.LFRelativeSearch
