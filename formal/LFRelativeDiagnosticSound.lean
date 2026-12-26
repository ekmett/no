import LFRelativeDiagnostic
import LFRelativeProofSound

/- The stronger refusal has a precise precondition. Erasing it to
   unsupported recovers every result of the original entry points. -/
namespace No.LFRelativeDiagnostic
set_option autoImplicit false
open LFRelativeRoute (inspect select)
variable {path source : String}

private theorem pending_iff {p : LFRelative.Preflight source path} :
    inspect path source = .error (some p) ↔
      Applications.target source path = none ∧
      LFRelative.preflight source path = some p ∧ p.finish = none ∧ p.construct = none := by
  unfold inspect
  cases Applications.target source path with
  | some => simp
  | none =>
    cases LFRelative.preflight source path with
    | none => simp
    | some v => cases ready : v.finish <;> cases built : v.construct <;> simp <;> grind

theorem refuted_iff :
    solve path source = .error .refuted ↔
      Applications.target source path = none ∧
      ∃ p, LFRelative.preflight source path = some p ∧ p.finish = none ∧ p.construct = none ∧
        LFRelative.Horn.refute p.s = true := by
  have iff : solve path source = .error .refuted ↔
      ∃ p, inspect path source = .error (some p) ∧ LFRelative.Horn.refute p.s = true := by
    unfold solve
    split
    · split <;> simp_all [Option.any_eq_true]
    · simp_all
    all_goals simp only [Except.mapError]; split <;> simp_all
  simp only [iff,pending_iff]
  grind

theorem values_iff :
    values path source = .error .refuted ↔ solve path source = .error .refuted := by
  cases h : solve path source <;> simp [values,h,Except.map]

theorem proof_iff :
    proof path source = .error .refuted ↔ solve path source = .error .refuted := by
  unfold proof
  split <;> simp_all [Except.mapError]
  split <;> simp

def Failure.erase {ε : Type} (unsupported : ε) : Failure ε → ε
  | .refuted => unsupported
  | .original why => why

theorem solve_eq :
    (solve path source).mapError (Failure.erase .unsupported) =
      LFRelativeSearch.solve path source := by
  unfold solve
  split
  · rename_i pending hit
    have old : LFRelativeSearch.lookup path source = .error .unsupported := by
      rw [LFRelativeSearch.lookup,select,hit]
      rfl
    unfold LFRelativeSearch.solve
    split <;> split <;> simp_all [Except.mapError,Failure.erase]
  · rename_i a hit
    have old : LFRelativeSearch.lookup path source = .error .legacy := by
      rw [LFRelativeSearch.lookup,select,hit]
      rfl
    unfold LFRelativeSearch.solve
    split <;> simp_all [Except.mapError,Failure.erase]
  · rename_i t hit
    have ok : select path source = some (LFRelativeSearch.Target.relative t).selection := by
      rw [select,hit]; rfl
    rw [← LFRelativeSearch.solve_at ok]
    cases LFRelativeSearch.solve path source <;> rfl
  · rename_i t hit
    have ok : select path source = some (LFRelativeSearch.Target.ground t).selection := by
      rw [select,hit]; rfl
    rw [← LFRelativeSearch.solve_at ok]
    cases LFRelativeSearch.solve path source <;> rfl

theorem values_eq :
    (values path source).mapError (Failure.erase .unsupported) =
      (LFRelativeSearch.solve path source).map LFRelativeSearch.Solution.text := by
  rw [values,← solve_eq]
  cases solve path source <;> rfl

theorem proof_eq :
    (proof path source).mapError (Failure.erase (.source .unsupported)) =
      LFRelativeProof.fromSource path source := by
  rw [proof,LFRelativeProof.fromSource,← solve_eq]
  cases solve path source with
  | error why => cases why <;> rfl
  | ok s => cases done : LFRelativeProof.showWords s.t s.words <;> simp [Except.mapError,done,Failure.erase]

-- Both source-only commands use the very same assignment. Rendering
-- can still report a display failure, just as for an explicit record.
theorem answers (s : LFRelativeSearch.Solution path source) :
    values path source = .ok s.text ∧
    proof path source = (LFRelativeProof.fromRecord path source s.text).mapError .original := by
  have found : solve path source = .ok s := by
    have ok := (solve_eq (path:=path) (source:=source)).trans s.chosen
    cases h : solve path source with
    | error why => rw [h] at ok; cases ok
    | ok v => rw [h] at ok; cases ok; rfl
  rw [values,proof,found,← LFRelativeProof.source_record s,LFRelativeProof.fromSource,s.chosen]
  exact ⟨rfl,rfl⟩

theorem ground {t : LFRelative.Ground.Target source path} (closed : t.closed)
    (selected : select path source = some (.ground t)) :
    ∃ s : LFRelativeSearch.Solution path source, s.t = .ground t ∧
      values path source = .ok s.text ∧
      proof path source = (LFRelativeProof.fromRecord path source s.text).mapError .original := by
  obtain ⟨words,hit⟩ := t.solved_some closed
  let s : LFRelativeSearch.Solution path source := ⟨.ground t,selected,words,hit⟩
  exact ⟨s,rfl,answers s⟩

-- Neither source-only command turns an assignment failure into an LF
-- refutation. They retain the exact distinction between absence and fuel.
theorem search_verdict (reason : LFRelativeSearch.Failure) (recognized : reason ≠ .unsupported) :
    (values path source = .error (.original reason) ↔
      LFRelativeSearch.solve path source = .error reason) ∧
    (proof path source = .error (.original (.source reason)) ↔
      LFRelativeSearch.solve path source = .error reason) := by
  rw [← solve_eq,values,proof]
  cases solve path source with
  | error why => cases why <;> simp [Except.map,Except.mapError,Failure.erase,Ne.symm recognized]
  | ok s =>
    cases showResult : s.t.display s.words <;>
      simp [LFRelativeProof.showWords,showResult,Except.mapError,Except.map]

-- Conditional on completion, the selected assignment problem exactly
-- determines whether the values command succeeds. Display is separate.
theorem decided {t : LFRelativeSearch.Target source path}
    (selected : select path source = some t.selection)
    (done : t.solve ≠ .error .exhausted) :
    (∃ text, values path source = .ok text) ↔ ∃ ws, Record.check t.tape ws = true := by
  cases hit : t.solve with
  | ok words =>
    let s : LFRelativeSearch.Solution path source := ⟨t,selected,words,hit⟩
    exact iff_of_true ⟨_,(answers s).1⟩ ⟨_,s.checked⟩
  | error reason =>
    cases reason with
    | exhausted => exact (done hit).elim
    | absent =>
      have supported : t.failure .absent ≠ .unsupported := by cases t <;> simp [LFRelativeSearch.Target.failure]
      have nonlegacy : t.failure .absent ≠ .legacy := by cases t <;> simp [LFRelativeSearch.Target.failure]
      have failed := (search_verdict (path:=path) (source:=source) _ supported).1.mpr
        ((LFRelativeSearch.failure_iff nonlegacy supported).mpr ⟨t,selected,_,hit,rfl⟩)
      exact iff_of_false (by simp [failed]) (t.absent hit).1

#print axioms search_verdict
#print axioms decided
#print axioms answers
#print axioms ground
#print axioms solve_eq
#print axioms values_eq
#print axioms proof_eq
#print axioms refuted_iff
#print axioms values_iff
#print axioms proof_iff
end No.LFRelativeDiagnostic
