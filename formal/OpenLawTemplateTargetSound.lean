import OpenLawTemplateTarget
import OpenLawRouteSound
import PermutationSharedSound
import PermutationBudget

namespace No.OpenLaw.Template
set_option autoImplicit false
open EventText (closeLams)
open EventText.ModuleSnapshot (Snapshot)
open Record (values)
open LFRelative
open Explicit (Raw)
open PermutationRelation
variable {src : EventText.ModuleSource.Source} {p : Problem src} {snap : Snapshot}
    (t : Target snap p) {words cells : List Nat} {js : Orders} {caller body : Raw}

abbrev recoverSource := RecordIO.recover 11

theorem Target.source : recoverSource t.tape.slots = some snap := by
  rw [t.layout]
  exact RecordIO.source snap 11 t.block.plan

theorem Target.marker :
    ∃ j, t.tape.slots.getLast? = some (some j) ∧ (j = 11 ∨ j = 12) := by
  rw [t.layout]
  exact RecordIO.marker t.block.plan 11 (ModuleFrame.frame snap) snap.entry.path

theorem Target.separate :
    OpenLawRoute.OutsidePriorFrames t.tape.slots ∧
      OpenLaw.recoverSource t.tape.slots = none ∧ RecordIO.recover 9 t.tape.slots = none := by
  obtain ⟨j,tag,range⟩ := t.marker
  exact ⟨OpenLawRoute.separate_frames tag (by omega),
    by simp [OpenLaw.recoverSource, Tagged.foreign 7 tag (by omega)],
    by simp [RecordIO.recover, Tagged.foreign 9 tag (by omega)]⟩

-- Admission is relative to the chosen typed grid. The orders include
-- the pinned literal rows along with every source component.
def Problem.Admits (p : Problem src) (body : Raw) :=
  ∃ js, Valid p.rows p.tests js ∧ p.choices body = some js

theorem Problem.exists_iff :
    (∃ b, p.Admits b) ↔ ∃ js, Valid p.rows p.tests js := by
  constructor
  · rintro ⟨_,js,ok,_⟩; exact ⟨js,ok⟩
  · rintro ⟨js,ok⟩
    obtain ⟨b,_,picked,_⟩ := realized ok
    exact ⟨b,js,ok,picked⟩

theorem Public.direct (f : Public p) (ready : Record.prepare f.block.plan [] = some cells)
    (ok : Record.check f.block.plan [] = true)
    (made : p.construct (f.block.decode (values cells)) = some body) :
    Certified p body ∧ ∀ b, p.Admits b ↔ b = body := by
  have valid := (Shared.sound f.built ready ok).1
  have chosen := (Problem.inverse valid).mp made
  refine ⟨Problem.certified chosen valid,fun b => ⟨?_,?_⟩⟩
  · rintro ⟨js,h,picked⟩
    have built := (Problem.inverse h).mpr picked
    rw [Shared.public_unique f.built f.fixed h valid] at built
    exact Option.some.inj (built.symm.trans made)
  · rintro rfl; exact ⟨_,valid,chosen⟩

theorem Public.incompatible (f : Public p) (conflict : Record.check f.block.plan [] ≠ true) :
    ¬∃ b, p.Admits b := by
  rw [Problem.exists_iff,← Shared.public_iff f.built f.fixed]
  exact conflict

theorem Target.readback (ready : Record.prepare t.tape words = some cells)
    (ok : Record.check t.tape words = true) :
    Valid p.rows p.tests (t.block.decode (values cells)) ∧
      t.block.encode (t.block.decode (values cells)) = some words := by
  rw [t.layout] at ready ok
  exact Shared.framed_sound t.built ready ok

theorem Target.binding :
    t.block.encode js = some words ↔ ∃ xs,
      Record.prepare t.tape words = some xs ∧ Record.check t.tape words = true ∧
        t.block.decode (values xs) = js := by
  rw [t.layout]
  exact Shared.framed_exact_iff t.built (Tagged.frame_bound 11 (by decide) t.size _)

theorem Target.decode_checked (ok : t.decode words = some caller) :
    Record.check t.tape words = true :=
  RecordIO.checked ok

theorem Target.sound (ok : Record.check t.tape words = true) :
    ∃ body, p.Admits body ∧ t.decode words = some (closeLams p.frame.binders.length body) ∧
      t.encode (closeLams p.frame.binders.length body) = some words ∧ Certified p body := by
  obtain ⟨cells,bound,range,_⟩ := Record.check_iff.mp ok
  have ready := Record.prepare_iff.mpr ⟨bound,range⟩
  obtain ⟨valid,written⟩ := t.readback ready ok
  obtain ⟨b,made,chosen,checked⟩ := Problem.realized valid
  refine ⟨b,⟨_,valid,chosen⟩,RecordIO.decoded ready ok made,?_,checked⟩
  simp [encode,EventText.Subject.Replay.strip_lams,chosen,written]

theorem Target.inverse : t.encode caller = some words ↔ t.decode words = some caller := by
  constructor
  · intro ok
    obtain ⟨x,read,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨js,picked,hit⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨xs,ready,checked,same⟩ := t.binding.mp hit
    have valid := (t.readback ready checked).1
    rw [EventText.strip_exact read]
    exact RecordIO.decoded ready checked ((Problem.inverse valid).mpr (same.symm ▸ picked))
  · intro ok
    obtain ⟨_,_,same,written,_⟩ := t.sound (t.decode_checked ok)
    cases Option.some.inj (same.symm.trans ok)
    exact written

theorem Target.complete (admitted : p.Admits body) :
    ∃ words, t.encode (closeLams p.frame.binders.length body) = some words ∧
      Record.check t.tape words = true ∧
      t.decode words = some (closeLams p.frame.binders.length body) := by
  obtain ⟨js,valid,picked⟩ := admitted
  obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp ((Shared.encode_iff t.built).mpr valid)
  have eq : t.encode (closeLams p.frame.binders.length body) = some ws := by
    simp [encode,EventText.Subject.Replay.strip_lams,picked,hit]
  exact ⟨ws,eq,t.decode_checked (t.inverse.mp eq),t.inverse.mp eq⟩

theorem Target.encodable :
    (t.encode caller).isSome ↔ ∃ body, caller = closeLams p.frame.binders.length body ∧
      p.Admits body := by
  constructor
  · intro ok
    obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp ok
    have decoded := t.inverse.mp hit
    obtain ⟨b,h,same,_⟩ := t.sound (t.decode_checked decoded)
    exact ⟨b,Option.some.inj (decoded.symm.trans same),h⟩
  · rintro ⟨b,rfl,h⟩
    obtain ⟨_,enc,_⟩ := t.complete h
    exact Option.isSome_iff_exists.mpr ⟨_,enc⟩

theorem Target.exists_iff :
    (∃ ws, Record.check t.tape ws = true) ↔ ∃ b, p.Admits b := by
  rw [Problem.exists_iff,t.layout]
  exact Shared.framed_exists_iff t.built (Tagged.frame_bound 11 (by decide) t.size _)

theorem Target.project_iff {dag : String} : t.project dag = some words ↔
    ∃ r : Reading p.request dag, OpenLaw.read p.request dag = some r ∧
      t.decode words = some r.raw.term :=
  RecordIO.project_iff t.inverse

theorem Target.projected {dag : String} (ok : t.project dag = some words) :
    ∃ (r : Reading p.request dag) (b : Raw), OpenLaw.read p.request dag = some r ∧
      r.raw.term = closeLams p.frame.binders.length b ∧ t.decode words = some r.raw.term ∧
      Record.check t.tape words = true ∧ Certified p b := by
  obtain ⟨r,read,same⟩ := t.project_iff.mp ok
  have checked := t.decode_checked same
  obtain ⟨b,_,found,_,proof⟩ := t.sound checked
  exact ⟨r,b,read,Option.some.inj (same.symm.trans found),same,checked,proof⟩
theorem Target.proposed (ok : t.propose = .ok words) : Record.check t.tape words = true := by
  unfold propose at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i _ hit
  cases ok
  exact (t.binding.mp hit).choose_spec.2.1

theorem Target.solved (ok : t.solve = .ok words) : Record.check t.tape words = true := by
  unfold solve at ok
  cases h : t.propose <;> rw [h] at ok <;> cases ok
  exact t.proposed h

theorem Target.impossible (miss : t.propose = .error .inconsistent) :
    ¬∃ ws, Record.check t.tape ws = true := by
  rw [t.exists_iff,Problem.exists_iff]
  rintro ⟨js,ok⟩
  unfold propose at miss
  split at miss
  · split at miss <;> cases miss
  · rename_i no _
    exact no js ok
  all_goals cases miss

-- Any valid order witnesses the solver's shape premises. Its budget
-- follows from preflight, independently of the proposed assignment.
theorem Target.propose_iff :
    (∃ ws, t.propose = .ok ws) ↔ ∃ ws, Record.check t.tape ws = true := by
  refine ⟨fun ⟨ws,h⟩ => ⟨ws,t.proposed h⟩,fun h => ?_⟩
  obtain ⟨js,valid⟩ := Problem.exists_iff.mp (t.exists_iff.mp h)
  have pre := Shared.preflight_of_build t.built
  obtain ⟨ks,ok,found⟩ := (solve_iff (admissible_of_valid pre valid)).mpr ⟨js,valid⟩
  obtain ⟨ws,enc⟩ := Option.isSome_iff_exists.mp ((Shared.encode_iff t.built).mpr ok)
  exact ⟨ws,by simp [propose,found,enc]⟩

include t in
theorem Target.admissible : Admissible p.rows p.tests 50000000 := by
  have pre := Shared.preflight_of_build t.built
  cases compact : Shared.compact p.rows p.tests with
  | some b =>
    obtain ⟨_,valid⟩ := Shared.compact_exists compact
    exact admissible_of_valid pre valid
  | none =>
    have built : PermutationRelation.build p.rows p.tests = some t.block := by
      simpa [Shared.build,compact] using t.built
    have rows := (build_iff.mp (Option.isSome_iff_exists.mpr ⟨_,built⟩)).2.1
    apply admissible_of_preflight pre
    intro r mem
    have fit := (rows r mem).2
    cases pin : r.pin with
    | none =>
      simp only [pin] at fit
      exact ⟨fit.length_eq,by simp⟩
    | some js =>
      simp only [pin] at fit
      have len : js.length = r.supply.length := by simpa using fit.1.2.length_eq
      refine ⟨fit.1.1.length_eq.symm.trans len,?_⟩
      intro xs eq
      cases eq; exact len

theorem Target.total :
    (∃ ws, t.propose = .ok ws) ∨ t.propose = .error .inconsistent := by
  rcases solve_total t.admissible with ⟨_,valid,_⟩ | ⟨no,impossible⟩
  · exact .inl (t.propose_iff.mpr (t.exists_iff.mpr (Problem.exists_iff.mpr ⟨_,valid⟩)))
  · exact .inr (by simp [propose,impossible])

#print axioms Target.source
#print axioms Target.marker
#print axioms Target.separate
#print axioms Public.direct
#print axioms Public.incompatible
#print axioms Target.sound
#print axioms Target.inverse
#print axioms Target.complete
#print axioms Target.encodable
#print axioms Target.exists_iff
#print axioms Target.projected
#print axioms Target.solved
#print axioms Target.impossible
#print axioms Target.propose_iff
#print axioms Target.admissible
#print axioms Target.total
end No.OpenLaw.Template
