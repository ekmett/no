import LFRelativeDiagnostic

/- The stronger refusal has a precise precondition. Erasing it to
   unsupported recovers every result of the original entry points. -/
namespace No.LFRelativeDiagnostic
set_option autoImplicit false
open LFRelativeRoute (inspect select)
variable {path source : String}

private theorem pending_iff {p : LFRelative.Preflight source path} :
    inspect path source = .error (some p) ↔
      Applications.target source path = none ∧
      LFRelative.preflight source path = some p ∧ p.finish = none := by
  unfold inspect
  cases Applications.target source path with
  | some => simp
  | none =>
    cases LFRelative.preflight source path with
    | none => simp
    | some v => cases ready : v.finish <;> simp <;> grind

theorem refuted_iff :
    solve path source = .error .refuted ↔
      Applications.target source path = none ∧
      ∃ p, LFRelative.preflight source path = some p ∧ p.finish = none ∧
        LFRelative.Horn.refute p.s = true := by
  have iff : solve path source = .error .refuted ↔
      ∃ p, inspect path source = .error (some p) ∧ LFRelative.Horn.refute p.s = true := by
    unfold solve
    split
    · split <;> simp_all [Option.any_eq_true]
    · simp_all
    · simp only [Except.mapError]
      split <;> simp_all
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
  unfold solve LFRelativeSearch.solve
  split
  · rename_i pending hit
    have old : LFRelativeSearch.lookup path source = .error .unsupported := by
      rw [LFRelativeSearch.lookup,select,hit]
      rfl
    split <;> split <;> simp_all [Except.mapError,Failure.erase]
  · rename_i a hit
    have old : LFRelativeSearch.lookup path source = .error .legacy := by
      rw [LFRelativeSearch.lookup,select,hit]
      rfl
    split <;> simp_all [Except.mapError,Failure.erase]
  · rename_i t hit
    have ok : select path source = some (.relative t) := by rw [select,hit]; rfl
    have old := LFRelativeSearch.lookup_iff.mpr ok
    split
    · simp_all
    · rename_i t' choice
      cases Except.ok.inj (choice.symm.trans old)
      cases LFRelativeSearch.answer t ok <;> rfl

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

#print axioms solve_eq
#print axioms values_eq
#print axioms proof_eq
#print axioms refuted_iff
#print axioms values_iff
#print axioms proof_iff
end No.LFRelativeDiagnostic
