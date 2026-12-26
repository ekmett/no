import LFRelativeRoute
import LFRelativeSolve
import LFProducerBridge

/- Select exactly the single-file target used for public verification.
   A legacy plan keeps its own assignment format and graph projection. -/
namespace No.LFRelativeSearch
set_option autoImplicit false
open LFRelative (SolveFailure)
open LFRelativeRoute (Selection select)

inductive Failure where
  | legacy
  | proposal
  | unsupported
  | search (reason : SolveFailure)
  | bounded (height : Nat)

def Failure.message : Failure → String
  | .legacy => "this application plan requires a supplied LF graph"
  | .proposal => "search did not find a caller for this plan. Supply an LF graph."
  | .unsupported => "unsupported or oversized relative LF application source"
  | .search reason => reason.message
  | .bounded height =>
    s!"no permitted relative LF application through height {height} satisfies the linear usage constraints"

-- A bridge carries the validated source of the very same file.
-- The stored selection also fixes the record and graph consumers.
inductive Target (source path : String) where
  | relative (t : LFRelative.Target source path)
  | ground (t : LFRelative.Ground.Target source path)
  | bridge (old : Applications.Target source path) (p : LFRelative.Preflight source path)
      (ready : LFRelative.preflight source path = some p)

namespace Target
variable {source path : String}

def selection : Target source path → LFRelativeRoute.Selection path source
  | .relative t => .relative t
  | .ground t => .ground t
  | .bridge old _ _ => .legacy old

abbrev text (t : Target source path) := t.selection.text
abbrev tape (t : Target source path) := t.selection.tape
abbrev record (t : Target source path) := t.selection.record

def s : Target source path → LFRelative.Source
  | .relative t => t.s
  | .ground t => t.s
  | .bridge _ p _ => p.s

def code : Target source path → String
  | .relative t => t.code
  | .ground t => t.code
  | .bridge _ p _ => p.code

def read : Target source path → List Nat → Option Explicit.Raw
  | .relative t => t.read
  | .ground t => t.read
  | .bridge old p _ => LFProducer.recover old p

-- A missed proposal does not exclude other callers of the legacy
-- program. Only exact search on the selected layout reports absence.
def solve : Target source path → Except Failure (List Nat)
  | .relative t => t.solve.mapError .search
  | .ground t => t.solve.mapError fun
    | .absent => .bounded (LFRelative.Ground.height t.ss)
    | .exhausted => .search .exhausted
  | .bridge old p _ =>
    if LFProducer.eligible old p then (LFProducer.solve old p).elim (.error .proposal) .ok
    else .error .legacy

theorem decoded (t : Target source path) :
    TextRecord.decodePlan t.text = some t.tape := t.selection.decoded

theorem rendered (t : Target source path) :
    t.text = Compare.render t.tape := t.selection.rendered

end Target

variable {path source : String} {t : Target source path}

-- An explicit record requires only the validated preflight. No source
-- search or replacement public target is requested during readback.
def available : Selection path source → Option (Target source path)
  | .relative t => some (.relative t)
  | .ground t => some (.ground t)
  | .legacy old => do
    let ⟨p,ready⟩ ← (LFRelative.preflight source path).attach
    return .bridge old p ready

theorem available_iff {a : Selection path source} :
    available a = some t ↔ a = t.selection := by
  constructor
  · intro hit
    cases a with
    | relative u | ground u => cases hit; rfl
    | legacy old =>
      rw [available] at hit
      obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      cases hit
      rfl
  · rintro rfl
    cases t with
    | relative _ | ground _ => rfl
    | bridge old p ready =>
      rw [Target.selection,available,Option.attach_eq_some _ ⟨_,ready⟩]
      rfl

def lookup (path source : String) : Except Failure (Target source path) :=
  match select path source with
  | none => .error .unsupported
  | some a => (available a).elim (.error .legacy) .ok

theorem lookup_iff : lookup path source = .ok t ↔ select path source = some t.selection := by
  unfold lookup
  cases select path source with
  | none => simp
  | some a =>
    rw [Option.some.injEq,← available_iff]
    cases h : available a <;> simp [h]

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
  | .error reason => .error reason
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
#print axioms available_iff
#print axioms lookup_iff
#print axioms solve
end No.LFRelativeSearch
