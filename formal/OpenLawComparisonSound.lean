import OpenLawComparison
import OpenLawRouteSound

namespace No.OpenLaw.Related
set_option autoImplicit false
open EventText (closeLams)
open EventText.ModuleSnapshot (Snapshot)
open Record (values)
open LFRelative
open Explicit (Raw)
open ChoiceRelation (Valid)
variable {src : EventText.ModuleSource.Source} {p : Problem src} {snap : Snapshot}
    (t : Target snap p) {words cells js : List Nat} {caller body : Raw}

def recoverSource (slots : Record.Slots) : Option Snapshot := do
  let (text,lit) ← Tagged.recover 9 slots
  let snap ← ModuleFrame.decode text
  guard (snap.entry.path.endsWith ".lno" = lit)
  return snap

theorem Target.source : recoverSource t.tape.slots = some snap := by
  rw [t.layout]
  change recoverSource (t.block.plan.slots ++ Tagged.frame 9 (ModuleFrame.frame snap) snap.entry.path) = _
  simp [recoverSource,Tagged.roundtrip,ModuleFrame.roundtrip,guard]

theorem Target.marker :
    ∃ j, t.tape.slots.getLast? = some (some j) ∧ (j = 9 ∨ j = 10) := by
  rw [t.layout]
  exact Tagged.marker 9 (Tagged.roundtrip 9 t.block.plan.slots _ _)

theorem Target.separate :
    OpenLawRoute.OutsidePriorFrames t.tape.slots ∧
      OpenLaw.recoverSource t.tape.slots = none := by
  obtain ⟨j,tag,values⟩ := t.marker
  refine ⟨OpenLawRoute.separate_frames tag (by omega),?_⟩
  simp [OpenLaw.recoverSource, Tagged.foreign 7 tag (by omega)]

-- The same rendered plan cannot name a different source, supplier
-- order or decoding function, even under a different proposed filename.
theorem Selected.same (v : Selected snap) {t : Target snap v.problem} {other : Snapshot} (w : Selected other)
    {u : Target other w.problem} (left : v.target = some t) (right : w.target = some u)
    (identical : t.text = u.text) :
    snap = other ∧ HEq v w ∧ HEq t u := by
  cases OpenLawRoute.source_of_text recoverSource t.decoded u.decoded t.source u.source identical
  cases v.unique w
  cases Option.some.inj (left.symm.trans right)
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

#print axioms Selected.same
#print axioms Target.separate

theorem Target.readback (ready : Record.prepare t.tape words = some cells)
    (ok : Record.check t.tape words = true) :
    Valid p.menu.widths p.tests (t.block.decode (values cells)) ∧
      t.block.encode (t.block.decode (values cells)) = some words := by
  rw [t.layout] at ready ok
  exact ChoiceRelation.framed_sound t.built ready ok

theorem Target.binding :
    t.block.encode js = some words ↔ ∃ xs,
      Record.prepare t.tape words = some xs ∧ Record.check t.tape words = true ∧
        t.block.decode (values xs) = js := by
  rw [t.layout]
  exact ChoiceRelation.framed_exact_iff t.built (Tagged.frame_bound 9 (by decide) t.size _)

theorem Target.decode_checked (ok : t.decode words = some caller) :
    Record.check t.tape words = true := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,valid,_⟩ := Record.checkedValues_iff.mp read
  exact valid

private theorem Target.decodedAt (ready : Record.prepare t.tape words = some cells)
    (ok : Record.check t.tape words = true)
    (found : p.menu.construct (t.block.decode (values cells)) = some body) :
    t.decode words = some (closeLams p.frame.binders.length body) := by
  have read := Record.checkedValues_iff.mpr ⟨_,ready,ok,rfl⟩
  simp [decode,read,values] at found ⊢
  rw [found]
  rfl

theorem Target.sound (ok : Record.check t.tape words = true) :
    ∃ body, p.menu.Allows body ∧
      t.decode words = some (closeLams p.frame.binders.length body) ∧
      t.encode (closeLams p.frame.binders.length body) = some words ∧ Certified p body := by
  obtain ⟨cells,bound,range,_⟩ := Record.check_iff.mp ok
  have ready := Record.prepare_iff.mpr ⟨bound,range⟩
  obtain ⟨valid,written⟩ := t.readback ready ok
  obtain ⟨b,made,chosen,checked⟩ := Problem.realized valid
  refine ⟨b,checked.allowed,t.decodedAt ready ok made,?_,checked⟩
  simp [encode,EventText.Subject.Replay.strip_lams,chosen,written]

theorem Target.inverse : t.encode caller = some words ↔ t.decode words = some caller := by
  constructor
  · intro ok
    obtain ⟨x,read,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨js,picked,hit⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨xs,ready,checked,same⟩ := t.binding.mp hit
    have valid := (t.readback ready checked).1
    rw [EventText.strip_exact read]
    exact t.decodedAt ready checked ((Menu.construct_iff valid.1).mpr (same.symm ▸ picked))
  · intro ok
    obtain ⟨_,_,same,written,_⟩ := t.sound (t.decode_checked ok)
    cases Option.some.inj (same.symm.trans ok)
    exact written

theorem Target.complete (picked : p.menu.choices body = some js)
    (meets : ∀ e ∈ p.batch.reversed, e.2.Agrees body) :
    ∃ words, t.encode (closeLams p.frame.binders.length body) = some words ∧
      Record.check t.tape words = true ∧
      t.decode words = some (closeLams p.frame.binders.length body) := by
  have valid := (Problem.valid_iff picked).mpr meets
  obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp ((ChoiceRelation.encode_iff t.built).mpr valid)
  have eq : t.encode (closeLams p.frame.binders.length body) = some ws := by
    simp [encode,EventText.Subject.Replay.strip_lams,picked,hit]
  exact ⟨ws,eq,t.decode_checked (t.inverse.mp eq),t.inverse.mp eq⟩

theorem Target.project_iff {dag : String} : t.project dag = some words ↔
    ∃ r : Reading p.request dag, OpenLaw.read p.request dag = some r ∧
      t.decode words = some r.raw.term := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,t.inverse]

theorem Target.projected {dag : String} (ok : t.project dag = some words) :
    ∃ r : Reading p.request dag, OpenLaw.read p.request dag = some r ∧
      t.decode words = some r.raw.term ∧ Record.check t.tape words = true := by
  obtain ⟨r,read,same⟩ := t.project_iff.mp ok
  exact ⟨r,read,same,t.decode_checked same⟩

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

#print axioms Target.source
#print axioms Target.marker
#print axioms Target.sound
#print axioms Target.complete
#print axioms Target.inverse
#print axioms Target.projected
#print axioms Target.solved

-- Only terms in this particular typed, bounded menu are classified.
def Problem.Admits (p : Problem src) (body : Raw) :=
  p.menu.Allows body ∧ ∀ e ∈ p.batch.reversed, e.2.Agrees body

theorem Problem.admits_iff :
    p.Admits body ↔ ∃ js, Valid p.menu.widths p.tests js ∧ p.menu.construct js = some body := by
  constructor
  · rintro ⟨allowed,meets⟩
    obtain ⟨js,read⟩ := Option.isSome_iff_exists.mp (Menu.choices_iff.mpr allowed)
    have valid := (valid_iff read).mpr meets
    exact ⟨js,valid,(Menu.construct_iff valid.1).mpr read⟩
  · rintro ⟨js,valid,hit⟩
    have read := (Menu.construct_iff valid.1).mp hit
    exact ⟨(Menu.chosen read).1,(valid_iff read).mp valid⟩

private theorem only_zeros {ns : List Nat} (picked : ChoiceTape.Within ns js)
    (fixed : ∀ n ∈ ns, n = 1) : js = List.replicate ns.length 0 := by
  induction picked with
  | nil => rfl
  | @cons j n ns js first _ ih =>
    have h := fixed n (by simp)
    have eq : j = 0 := by omega
    rw [eq,List.length_cons,List.replicate_succ,ih (fun k mem => fixed k (List.mem_cons_of_mem _ mem))]

theorem Problem.direct (fixed : ∀ n ∈ p.menu.widths, n = 1)
    (valid : Valid p.menu.widths p.tests (zeroes p))
    (made : p.menu.construct (zeroes p) = some body) :
    Certified p body ∧ ∀ b, p.Admits b ↔ b = body := by
  refine ⟨certified ((Menu.construct_iff valid.1).mp made) valid,fun b => ?_⟩
  rw [admits_iff]
  constructor
  · rintro ⟨js,h,built⟩
    have eq : js = zeroes p := only_zeros h.1 fixed
    rw [eq] at built
    exact Option.some.inj (built.symm.trans made)
  · rintro rfl
    exact ⟨_,valid,made⟩

theorem Problem.incompatible (fixed : ∀ n ∈ p.menu.widths, n = 1)
    (conflict : ¬Valid p.menu.widths p.tests (zeroes p)) :
    ¬∃ body, p.Admits body := by
  rintro ⟨body,h⟩
  obtain ⟨js,h,_⟩ := Problem.admits_iff.mp h
  exact conflict ((show js = zeroes p from only_zeros h.1 fixed) ▸ h)

theorem Target.encodable :
    (t.encode caller).isSome ↔ ∃ body, caller = closeLams p.frame.binders.length body ∧
      p.Admits body := by
  constructor
  · intro ok
    obtain ⟨ws,ok⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨x,read,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨js,picked,hit⟩ := Option.bind_eq_some_iff.mp rest
    have valid := (ChoiceRelation.encode_iff t.built).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
    exact ⟨x,EventText.strip_exact read,(Menu.chosen picked).1,(Problem.valid_iff picked).mp valid⟩
  · rintro ⟨b,rfl,allowed,meets⟩
    obtain ⟨js,read⟩ := Option.isSome_iff_exists.mp (Menu.choices_iff.mpr allowed)
    obtain ⟨_,hit,_⟩ := t.complete read meets
    exact Option.isSome_iff_exists.mpr ⟨_,hit⟩

theorem Target.exists_iff :
    (∃ ws, Record.check t.tape ws = true) ↔ ∃ b, p.Admits b := by
  constructor
  · rintro ⟨ws,ok⟩
    obtain ⟨_,_,_,enc,_⟩ := t.sound ok
    obtain ⟨_,_,h⟩ := t.encodable.mp (Option.isSome_iff_exists.mpr ⟨_,enc⟩)
    exact ⟨_,h⟩
  · rintro ⟨b,h⟩
    obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp (t.encodable.mpr ⟨b,rfl,h⟩)
    exact ⟨ws,t.decode_checked (t.inverse.mp hit)⟩

theorem Target.impossible (miss : t.propose = .error .inconsistent) :
    ¬∃ ws, Record.check t.tape ws = true := by
  rw [t.exists_iff]
  rintro ⟨body,h⟩
  obtain ⟨js,ok,_⟩ := Problem.admits_iff.mp h
  unfold propose at miss
  split at miss
  · split at miss <;> cases miss
  · rename_i no _
    exact no js ok
  all_goals cases miss

#print axioms Problem.direct
#print axioms Problem.incompatible
#print axioms Target.exists_iff
#print axioms Target.impossible
end No.OpenLaw.Related
