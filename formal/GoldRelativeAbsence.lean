import GoldLFAdmission
import LFRelativeTapeSound
import LFGroundTapeSound
import LFRelativeAbsence

/- An empty-family certificate excludes even a typed caller whose linear
   usage would fail. Unlike a countermodel restricted to sorted openings,
   it rules out construction of a relative plan in the first place. -/
namespace No.LFRelative
open Explicit (Raw)
set_option autoImplicit false
variable {s : Source} {source path code : String}

-- Certification requires a first operand at every port, even before
-- requiring a set of choices satisfying the linear resource equations.
private theorem choices {b : Branch} {fuel rest : Nat}
    (cert : Call.certify s b fuel = some rest) :
    ∃ js xs, Select.selected b.ports js = some xs := by
  obtain ⟨⟨ls,goal,n⟩,opened,more⟩ := Option.bind_eq_some_iff.mp cert
  obtain ⟨ty,found,spine⟩ := Option.bind_eq_some_iff.mp more
  clear opened more found
  generalize b.ports = ps at spine ⊢
  generalize ([] : List Raw) = args at spine
  induction ps generalizing ty n args with
  | nil => exact ⟨[],[],rfl⟩
  | cons row ps ih =>
    cases row with
    | nil => cases ty <;> contradiction
    | cons x xs =>
      cases ty <;> try contradiction
      obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp spine
      obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨js,ys,chosen⟩ := ih _ _ _ tail
      exact ⟨0::js,x::ys,by simp [Select.selected,chosen]⟩

private theorem has_caller {bs : List Branch} {fuel rest : Nat}
    (nz : bs ≠ []) (cert : certifyAll s bs fuel = some rest) :
    ∃ e u, s.signature.check s.goal e = some u := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨k,ok,_⟩ := Option.bind_eq_some_iff.mp cert
    have hit : Call.certify s b fuel = some k := ok
    obtain ⟨_,_,selected⟩ := choices hit
    obtain ⟨_,checked,_⟩ := Call.accounting hit selected
    exact ⟨_,_,checked⟩

/-- Producing a plan already supplies a typed term. It need not
    satisfy the separate linear usage test. -/
theorem target_checked {t : Target source path} (built : target source path = some t) :
    ∃ e u, t.s.signature.check t.s.goal e = some u := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp t.certified
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp built
  exact has_caller (Preflight.finish_nonempty finish) ok

#print axioms target_checked

namespace Absence
variable {mark : Nat → Bool}

-- The Target structure alone does not require a nonempty catalog.
-- These exclusions hold even without the compiler's nonempty guard.
theorem no_opening (t : Target source path)
    (safe : ∀ d ∈ t.s.decls, safeType mark d.ty) (bad : forbidden mark t.s.goal) :
    (∀ e, ¬ Solution t e) ∧ (∀ ws, Record.check t.tape ws = false) ∧
      ∀ dag, t.record dag = none := by
  have no (e : Raw) (sol : Solution t e) : False := by
    obtain ⟨_,typed,_⟩ := sol.checked
    exact reject_check safe bad typed
  have fail (ws : List Nat) : Record.check t.tape ws = false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    obtain ⟨e,sol⟩ := t.sound pass
    exact no e sol
  refine ⟨no,fail,fun dag => ?_⟩
  cases hit : t.record dag with
  | none => rfl
  | some full =>
    obtain ⟨ws,_,inputs⟩ := t.record_iff.mp hit
    exact absurd (t.inputs_iff.mp inputs).1 (by rw [fail]; decide)

theorem target_none (loaded : Literate.source path source = .ok code)
    (parsed : parse code = some s)
    (safe : ∀ d ∈ s.decls, safeType mark d.ty) (bad : forbidden mark s.goal) :
    target source path = none := by
  cases built : target source path with
  | none => rfl
  | some t =>
    cases Except.ok.inj (t.loaded.symm.trans loaded)
    cases Option.some.inj (t.parsed.symm.trans parsed)
    obtain ⟨_,_,checked⟩ := target_checked built
    exact False.elim (reject_check safe bad checked)

theorem construct_none (p : Preflight source path)
    (safe : ∀ d ∈ p.s.decls, safeType mark d.ty) (bad : forbidden mark p.s.goal) :
    p.construct = none := by
  cases built : p.construct with
  | none => rfl
  | some t =>
    have code := Except.ok.inj (t.loaded.symm.trans p.loaded)
    have same := t.parsed
    rw [code,p.parsed] at same
    obtain ⟨_,_,checked⟩ := t.possible
    rw [← Option.some.inj same] at checked
    exact False.elim (reject_check safe bad checked)

theorem ground_none (loaded : Literate.source path source = .ok code)
    (parsed : parse code = some s)
    (safe : ∀ d ∈ s.decls, safeType mark d.ty) (bad : forbidden mark s.goal) :
    Ground.target source path = none := by
  unfold Ground.target
  cases preflight source path with
  | none => rfl
  | some p =>
    cases Except.ok.inj (p.loaded.symm.trans loaded)
    cases Option.some.inj (p.parsed.symm.trans parsed)
    exact construct_none p safe bad

#print axioms construct_none
#print axioms ground_none
#print axioms no_opening
#print axioms target_none
end Absence
end No.LFRelative

namespace No.GoldLFAdmission
set_option autoImplicit false
open LFRelative.Absence

-- A legacy plan takes precedence. If there is none, these sources fail
-- at plan selection, before the proof reader or writer runs in either mode.
theorem relative_absence {source path code : String} {s : LFRelative.Source}
    {input : ByteArray} {mark : Nat → Bool}
    (raw : GoldSpine.Original input source)
    (legacy : Applications.target source path = none)
    (loaded : Literate.source path source = .ok code)
    (parsed : LFRelative.parse code = some s)
    (safe : ∀ d ∈ s.decls, safeType mark d.ty) (bad : forbidden mark s.goal) :
    compile (.file path input) = none ∧
    (∀ mode hash proof, read (.file path input) mode hash proof = false) ∧
    ∀ hash mode graph tape, issue hash mode (.file path input) graph tape = none := by
  have missed := LFRelativeRoute.unsupported_iff.mpr
    ⟨legacy,target_none loaded parsed safe bad,ground_none loaded parsed safe bad⟩
  have failed : compile (.file path input) = none := by
    simp [compile,GoldRelative.plan,GoldSpine.decode_iff.mpr raw,LFRelativeRoute.planFile,missed]
  refine ⟨failed,fun mode hash proof => ?_,fun hash mode graph tape => ?_⟩
  · rw [read,prepare,failed]
  · apply project_none
    cases hit : project (.file path input) graph with
    | none => rfl
    | some pair =>
      obtain ⟨_,_⟩ := pair
      obtain ⟨_,ok⟩ := associated hit
      rw [failed] at ok
      cases ok

#print axioms relative_absence
end No.GoldLFAdmission

-- The same indexed declaration can transport a supplied proof, but
-- cannot furnish one with no input. Neither file needs legacy routing.
open No.LFRelative No.LFRelative.Absence in
#guard Id.run do
  let head := "p : int -> type\nblocked : {0 x : int} -> p x -o p x\n%synth go : (0 n : int) -> "
  let text := head ++ "p n"
  let some s := parse text | return false
  let mark := fun i => i == 0
  let plan := fun src : String => No.GoldLFAdmission.compile (.file "sample.no" src.toUTF8)
  return (sourceMeter s).isOk && s.decls.all (fun d => safeType mark d.ty) &&
    forbidden mark s.goal && (No.Applications.target text "sample.no").isNone &&
    (plan text).isNone && (plan (head ++ "p n -o p n")).isSome
