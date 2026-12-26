import OpenLawRoute
import OpenLawTapeSound
import OpenLawSound
import LimbSuffix

/- Selection depends on the original file alone. The public frame
   recovers its exact bytes, file name and choice of source syntax. -/
namespace No.OpenLawRoute
set_option autoImplicit false
open OpenLaw
open EventText.ModuleSnapshot (Snapshot)
open EventText (closeLams)

variable {snap : Snapshot} (v : Selected snap)

theorem Selected.unique (w : Selected snap) : v = w :=
  Option.some.inj (v.chosen.symm.trans w.chosen)

-- Even a nontrivial product of catalogs is constructive at compile
-- time. The first caller witnesses existence, independently of what
-- any user may choose to encode.
theorem Selected.constructive :
    ∃ body, v.exampleCaller = some (closeLams v.laws.frame.binders.length body) ∧
      v.recipe.menu.Allows body ∧ Certified v.laws body := by
  unfold exampleCaller
  cases v.result with
  | direct x forced found =>
    obtain ⟨proof,only⟩ := Recipe.direct forced found
    exact ⟨x,rfl,(only _).mpr rfl,proof⟩
  | choices t =>
    obtain ⟨_,allowed,hit,_,checked⟩ := t.sound t.first_checked
    exact ⟨_,hit,allowed,checked⟩

variable {t : Target snap v.recipe}

theorem Selected.bound (_ : v.target = some t) :
    recoverSource t.tape.slots = some snap ∧
    EventText.ModuleSource.read none snap.entry.path snap.entry.text = .ok v.src.entry :=
  ⟨t.source,(EventText.ModuleSnapshot.resolved v.resolved).entry⟩

theorem source_of_text (read : Record.Slots → Option Snapshot) {other : Snapshot}
    {a b : Record.Plan} {x y : String} (left : TextRecord.decodePlan x = some a)
    (right : TextRecord.decodePlan y = some b) (first : read a.slots = some snap)
    (second : read b.slots = some other) (same : x = y) : snap = other := by
  cases same
  cases Option.some.inj (left.symm.trans right)
  exact Option.some.inj (first.symm.trans second)

-- The same rendered plan cannot name a different source, supplier
-- order or decoding function, even under a different proposed filename.
theorem Selected.same {other : Snapshot} (w : Selected other)
    {u : Target other w.recipe} (left : v.target = some t) (right : w.target = some u)
    (identical : t.text = u.text) :
    snap = other ∧ HEq v w ∧ HEq t u := by
  cases source_of_text recoverSource t.decoded u.decoded t.source u.source identical
  cases v.unique w
  cases Option.some.inj (left.symm.trans right)
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

theorem Selected.project_iff {dag words} (issued : v.target = some t) :
    v.project dag = some words ↔
      ∃ r : Reading v.laws.request dag, OpenLaw.read v.laws.request dag = some r ∧
        t.decode words = some r.raw.term := by
  simp only [project,issued,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    t.inverse]

-- Authenticate all declarations and the original typed graph in
-- addition to requiring the exact body assigned by the arithmetic plan.
theorem Selected.projected {dag words} (issued : v.target = some t)
    (hit : v.project dag = some words) :
    ∃ (r : Reading v.laws.request dag) (body : Explicit.Raw),
      OpenLaw.read v.laws.request dag = some r ∧
      r.raw.term = closeLams v.laws.frame.binders.length body ∧
      t.decode words = some r.raw.term ∧ Record.check t.tape words = true ∧
      Certified v.laws body := by
  obtain ⟨r,checked,decoded⟩ := (v.project_iff issued).mp hit
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_,_,ok,_⟩ := Record.checkedValues_iff.mp read
  obtain ⟨x,_,back,_,proof⟩ := t.sound ok
  exact ⟨r,x,checked,Option.some.inj (decoded.symm.trans back),decoded,ok,proof⟩

abbrev OutsidePriorFrames (slots : Record.Slots) : Prop :=
    ModuleFrame.recover slots = none ∧
    LimbSuffix.recover slots = none ∧
    LFRelative.SourceFrame.recover slots = none ∧
    LFRelative.Ground.SourceFrame.recover slots = none ∧
    ∀ {text path} (old : Applications.Target text path), slots ≠ old.program.tape.slots

theorem separate_frames {slots : Record.Slots} {j : Nat}
    (tag : slots.getLast? = some (some j)) (range : 6 < j ∧ j < 256) :
    OutsidePriorFrames slots := by
  refine ⟨?_,?_,LFRelative.SourceFrame.foreign tag (by omega),
    LFRelative.Ground.SourceFrame.foreign tag (by omega),?_⟩
  · cases found : ModuleFrame.recover slots with
    | none => rfl
    | some snapshot =>
      obtain ⟨front,ending⟩ := ModuleFrame.recover_iff.mp found
      rw [ending] at tag
      simp [List.getLast?_append] at tag
      omega
  · cases found : LimbSuffix.recover slots with
    | none => rfl
    | some text =>
      obtain ⟨_,front,ending⟩ := LimbSuffix.recover_iff.mp found
      rw [ending] at tag
      simp [List.getLast?_append,LimbSuffix.slots,LimbSuffix.words] at tag
      omega
  · intro text path old eq
    obtain ⟨x,last,bound⟩ := ModuleTag.target_last old
    rw [eq,last] at tag
    cases Option.some.inj (Option.some.inj tag)
    omega

theorem Selected.separate (_ : v.target = some t) :
    ModuleFrame.recover t.tape.slots = none ∧
    LimbSuffix.recover t.tape.slots = none ∧
    LFRelative.SourceFrame.recover t.tape.slots = none ∧
    LFRelative.Ground.SourceFrame.recover t.tape.slots = none ∧
    ∀ {text path} (old : Applications.Target text path), t.tape.slots ≠ old.program.tape.slots := by
  obtain ⟨j,tag,values⟩ := t.marker
  exact separate_frames tag (by omega)

#print axioms Selected.unique
#print axioms Selected.constructive
#print axioms Selected.same
#print axioms Selected.projected
#print axioms Selected.separate
end No.OpenLawRoute
