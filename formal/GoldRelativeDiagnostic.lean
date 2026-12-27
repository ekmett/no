import LFRelativeDiagnosticSound
import GoldRelativeAbsence
import GoldLFSearch

/- The single-file source-only commands distinguish a certified absence
   of LF callers from failure to find a permitted linear assignment.
   The verdict uses the same declarations and public goal as replay. -/
namespace No.LFRelativeDiagnostic
set_option autoImplicit false
open LFRelative
variable {path source : String}

/-- The public preflight and the certificate suffice. There is no
    separate assumption that branch compilation has failed. -/
theorem criterion :
    solve path source = .error .refuted ↔
      Applications.target source path = none ∧
      ∃ p, preflight source path = some p ∧ Horn.refute p.s := by
  rw [refuted_iff]
  constructor
  · rintro ⟨old,p,ready,_,_,cert⟩
    exact ⟨old,p,ready,cert⟩
  · rintro ⟨old,p,ready,cert⟩
    obtain ⟨_,safe,bad⟩ := Horn.certified cert
    have gone := Absence.target_none p.loaded p.parsed safe bad
    rw [target,ready,Option.bind_some] at gone
    exact ⟨old,p,ready,gone,Absence.construct_none p safe bad,cert⟩

theorem same_verdict :
    values path source = .error .refuted ↔ proof path source = .error .refuted :=
  values_iff.trans proof_iff.symm

/-- The original file is well formed, but even before checking usage
    there is no term checking at its goal. This rules out every graph. -/
theorem sound (miss : solve path source = .error .refuted) :
    ∃ p, preflight source path = some p ∧ ValidSource p.s ∧
      (∀ t, p.s.signature.check p.s.goal t = none) ∧
      (∀ dag, (file path source dag).isOk = false) ∧
      target source path = none ∧ LFRelativeRoute.select path source = none := by
  obtain ⟨old,p,ready,cert⟩ := criterion.mp miss
  obtain ⟨_,safe,bad⟩ := Horn.certified cert
  have gone := Absence.target_none p.loaded p.parsed safe bad
  refine ⟨p,ready,validSource p.valid,?_,Absence.reject_file p.loaded p.parsed safe bad,
    gone,LFRelativeRoute.unsupported_iff.mpr ⟨old,gone,Absence.ground_none p.loaded p.parsed safe bad⟩⟩
  intro t
  cases hit : p.s.signature.check p.s.goal t with
  | none => rfl
  | some u => exact False.elim (Absence.reject_check safe bad hit)

/-- Both writer entry points fail for the same original bytes.
    The Gold reader has no plan to verify. -/
theorem gold {input : ByteArray} (raw : GoldSpine.Original input source)
    (miss : solve path source = .error .refuted) :
    let file := GoldLFAdmission.Source.file path input
    GoldLFAdmission.compile file = none ∧
    (∀ mode hash proof, GoldLFAdmission.read file mode hash proof = false) ∧
    (∀ hash mode graph tape, GoldLFAdmission.issue hash mode file graph tape = none) ∧
    ∀ hash mode tape, GoldLFSearch.issue hash mode file tape = none := by
  obtain ⟨old,p,_,cert⟩ := criterion.mp miss
  obtain ⟨_,safe,bad⟩ := Horn.certified cert
  obtain ⟨plan,noRead,noGraph⟩ :=
    GoldLFAdmission.relative_absence raw old p.loaded p.parsed safe bad
  obtain ⟨_,_,_,_,_,_,noneSelected⟩ := sound miss
  have noSearch : LFRelativeSearch.solve path source = .error .unsupported := by
    have noLookup : LFRelativeSearch.lookup path source = .error .unsupported := by
      rw [LFRelativeSearch.lookup_eq,noneSelected]
    rw [LFRelativeSearch.solve_eq]
    split
    · next h => cases Except.error.inj (h.symm.trans noLookup); rfl
    · next h => rw [noLookup] at h; cases h
  exact ⟨plan,noRead,noGraph,fun hash mode => (GoldLFSearch.relative_refused hash mode raw noSearch).2⟩

#print axioms criterion
#print axioms same_verdict
#print axioms sound
#print axioms gold
end No.LFRelativeDiagnostic
