import LFRelativeRoute
import LFRelativeSolve
import LFGroundLink

/- Select exactly the single-file target used for public verification.
   An existing application plan keeps its original graph-only route. -/
namespace No.LFRelativeSearch
set_option autoImplicit false
open LFRelative (SolveFailure)
open LFRelativeRoute (select)

inductive Failure where
  | legacy
  | unsupported
  | search (reason : SolveFailure)
  | bounded (height : Nat)

def Failure.message : Failure → String
  | .legacy => "this application plan requires a supplied LF graph"
  | .unsupported => "unsupported or oversized relative LF application source"
  | .search reason => reason.message
  | .bounded height =>
    s!"no permitted relative LF application through height {height} satisfies the linear usage constraints"

-- Only the two relative targets supply source-only assignments.
-- The stored selection also fixes the record and graph consumers.
inductive Target (source path : String) where
  | relative (t : LFRelative.Target source path)
  | ground (t : LFRelative.Ground.Target source path)

namespace Target
variable {source path : String}

def selection : Target source path → LFRelativeRoute.Selection path source
  | .relative t => .relative t
  | .ground t => .ground t

abbrev text (t : Target source path) := t.selection.text
abbrev tape (t : Target source path) := t.selection.tape
abbrev record (t : Target source path) := t.selection.record

def s : Target source path → LFRelative.Source
  | .relative t => t.s
  | .ground t => t.s

def code : Target source path → String
  | .relative t => t.code
  | .ground t => t.code

def read : Target source path → List Nat → Option Explicit.Raw
  | .relative t => t.read
  | .ground t => t.read

def solve : Target source path → Except SolveFailure (List Nat)
  | .relative t => t.solve
  | .ground t => t.solve

-- Closed trees always have a solution. For an open goal the public
-- forest may stop before a longer caller can consume every local.
def failure : Target source path → SolveFailure → Failure
  | .ground t,.absent => .bounded (LFRelative.Ground.height t.ss)
  | _,reason => .search reason

theorem decoded (t : Target source path) :
    TextRecord.decodePlan t.text = some t.tape := t.selection.decoded

theorem rendered (t : Target source path) :
    t.text = Compare.render t.tape := t.selection.rendered

end Target

def lookup (path source : String) : Except Failure (Target source path) :=
  match select path source with
  | none => .error .unsupported
  | some (.legacy _) => .error .legacy
  | some (.relative t) => .ok (.relative t)
  | some (.ground t) => .ok (.ground t)

variable {path source : String} {t : Target source path}

theorem lookup_iff : lookup path source = .ok t ↔ select path source = some t.selection := by
  unfold lookup
  cases t <;> rcases select path source with _|⟨_|_|_⟩ <;> simp [Target.selection]

structure Solution (path source : String) where
  t : Target source path
  selected : select path source = some t.selection
  words : List Nat
  solved : t.solve = .ok words

def Solution.text (s : Solution path source) := Compare.words s.words ++ "\n"

def answer (target : Target source path)
    (selected : select path source = some target.selection) :
    Except Failure (Solution path source) :=
  match hit : target.solve with
  | .error reason => .error (target.failure reason)
  | .ok words => .ok ⟨target,selected,words,hit⟩

def solve (path source : String) :
    Except Failure (Solution path source) :=
  match selected : lookup path source with
  | .error reason => .error reason
  | .ok target => answer target (lookup_iff.mp selected)

-- Once selected, even a failed search is final for this target.
theorem solve_at (selected : select path source = some t.selection) :
    solve path source = answer t selected := by
  have hit := lookup_iff.mpr selected
  unfold solve
  split
  · simp_all
  · next chosen =>
    cases Except.ok.inj (chosen.symm.trans hit)
    rfl

#print axioms solve_at
#print axioms Target.decoded
#print axioms Target.rendered
#print axioms lookup_iff
#print axioms solve
end No.LFRelativeSearch
