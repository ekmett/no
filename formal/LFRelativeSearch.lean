import LFRelativeRoute
import LFRelativeSolve
import LFProducerBridge
import IndexedCaller

namespace No.LFProducer.CoreCaller
set_option autoImplicit false
variable {source path : String}

-- Only requests without a record use the stored rule. A projection miss
-- leaves every supplied assignment available for independent readback.
def propose (old : Applications.Target source path) : Option Core.Evidence :=
  match old.program with
  | .mixed _ => none
  | .core _ _ c => do
    let r ← c.route
    Routing.Proposal.propose r.val LFRelative.allowance

def solve (old : Applications.Target source path) : Option (List Nat) :=
  (propose old).bind (project old)

#print axioms solve
end No.LFProducer.CoreCaller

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
  | ordinary (old : Applications.Target source path)
      (prior : LFRelative.preflight source path = none)
      (supported : LFProducer.CoreCaller.supported old = true)
  | indexed (old : Applications.Target source path)
      (prior : LFRelative.preflight source path = none)
      (mixed : (LFProducer.IndexedCaller.decoder old.program).isSome = true)

namespace Target
variable {source path : String}

def selection : Target source path → LFRelativeRoute.Selection path source
  | .relative t => .relative t
  | .ground t => .ground t
  | .bridge old _ _ | .ordinary old _ _ | .indexed old _ _ => .legacy old

abbrev text (t : Target source path) := t.selection.text
abbrev tape (t : Target source path) := t.selection.tape
abbrev record (t : Target source path) := t.selection.record

def read : Target source path → List Nat → Option Explicit.Raw
  | .relative t => t.read
  | .ground t => t.read
  | .bridge old p _ => fun ws =>
    LFProducer.recover old p ws <|> LFProducer.IndexedCaller.recover old ws
  | .indexed old _ _ => LFProducer.IndexedCaller.recover old
  | .ordinary old _ _ => LFProducer.CoreCaller.recover old

-- Only source-only search forces this thunk. Core plans have no
-- retained assignment and keep the original diagnostic on a miss.
def first (old : Applications.Target source path) (miss : Failure) :
    Except Failure (List Nat) :=
  (old.first ()).elim (.error miss) .ok

-- A missed proposal does not exclude other callers of the legacy
-- program. Only exact search on the selected layout reports absence.
def solve : Target source path → Except Failure (List Nat)
  | .relative t => t.solve.mapError .search
  | .ground t => t.solve.mapError fun
    | .absent => .bounded (LFRelative.Ground.height t.ss)
    | .exhausted => .search .exhausted
  | .bridge old p _ =>
    if LFProducer.eligible old p then
      match LFProducer.solve old p with
      | some ws => .ok ws
      | none => first old .proposal
    else first old .legacy
  | .indexed old _ _ => first old .legacy
  | .ordinary old _ _ =>
    (LFProducer.CoreCaller.solve old).elim (.error .proposal) .ok

theorem decoded (t : Target source path) :
    TextRecord.decodePlan t.text = some t.tape := t.selection.decoded

theorem rendered (t : Target source path) :
    t.text = Compare.render t.tape := t.selection.rendered

end Target

variable {path source : String} {t : Target source path}

-- Preserve every relative preflight. Inspect the ordinary plan
-- only outside that grammar. Neither path runs search.
def available : Selection path source → Option (Target source path)
  | .relative t => some (.relative t)
  | .ground t => some (.ground t)
  | .legacy old =>
    match ready : LFRelative.preflight source path with
    | some p => some (.bridge old p ready)
    | none =>
      if ok : LFProducer.CoreCaller.supported old then some (.ordinary old ready ok)
      else if mixed : (LFProducer.IndexedCaller.decoder old.program).isSome then
        some (.indexed old ready mixed)
      else none

theorem available_iff {a : Selection path source} :
    available a = some t ↔ a = t.selection := by
  constructor
  · intro hit
    cases a with
    | relative u | ground u => cases hit; rfl
    | legacy old =>
      rw [available] at hit
      split at hit
      · cases hit; rfl
      · split at hit
        · cases hit; rfl
        · split at hit <;> cases hit; rfl
  · rintro rfl
    cases t with
    | relative _ | ground _ => rfl
    | bridge old p ready =>
      rw [Target.selection,available]
      split
      · rename_i _ eq; cases Option.some.inj (ready.symm.trans eq); rfl
      · rename_i eq; cases ready.symm.trans eq
    | ordinary old prior ok =>
      rw [Target.selection,available]
      split
      · rename_i _ eq; cases prior.symm.trans eq
      · rw [dif_pos ok]
    | indexed old prior mixed =>
      have off : LFProducer.CoreCaller.supported old ≠ true := by
        unfold LFProducer.CoreCaller.supported
        cases h : old.program <;> rw [h] at mixed <;> simp_all [LFProducer.CoreCaller.decoder,LFProducer.IndexedCaller.decoder]
      rw [Target.selection,available]
      split
      · rename_i _ eq; cases prior.symm.trans eq
      · rw [dif_neg off,dif_pos mixed]

def lookupAt (result : LFRelativeRoute.Inspection path source) :
    Except Failure (Target source path) :=
  match result.toOption with
  | none => .error .unsupported
  | some a => (available a).elim (.error .legacy) .ok

def lookup (path source : String) := lookupAt (LFRelativeRoute.inspect path source)

theorem lookup_eq : lookup path source =
    match select path source with
    | none => .error .unsupported
    | some a => (available a).elim (.error .legacy) .ok := rfl

theorem lookup_iff : lookup path source = .ok t ↔ select path source = some t.selection := by
  rw [lookup_eq]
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

def solveAt (result : LFRelativeRoute.Inspection path source)
    (eq : LFRelativeRoute.inspect path source = result) : Except Failure (Solution path source) :=
  match selected : lookupAt result with
  | .error reason => .error reason
  | .ok target => answer target (lookup_iff.mp (by rwa [lookup,eq]))

def solve (path source : String) := solveAt (LFRelativeRoute.inspect path source) rfl

theorem solveAt_eq (result : LFRelativeRoute.Inspection path source)
    (eq : LFRelativeRoute.inspect path source = result) :
    solveAt result eq = solve path source := by
  subst result
  rfl

theorem solve_eq : solve path source =
    match selected : lookup path source with
    | .error reason => .error reason
    | .ok target => answer target (lookup_iff.mp selected) := rfl

#print axioms solveAt_eq

-- Once selected, even a failed search is final for this target.
theorem solve_at (selected : select path source = some t.selection) :
    solve path source = answer t selected := by
  have hit := lookup_iff.mpr selected
  rw [solve_eq]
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
