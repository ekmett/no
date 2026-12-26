import OpenLawTape
import OpenLawPlanSound

namespace No.OpenLaw
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open EventText (closeLams strip)
open Explicit (Raw)
open ChoiceTape (Within)
open LFRelative
open Record (values)

variable {src : EventText.ModuleSource.Source} {c : Constraints src} {p : Recipe c}
    {snap : Snapshot} (t : Target snap p) {words cells js : List Nat} {body caller : Raw}

theorem Target.source : recoverSource t.tape.slots = some snap := by
  simp [recoverSource,t.layout,trailer,Tagged.roundtrip,ModuleFrame.roundtrip,guard]

theorem Target.marker :
    ∃ j, t.tape.slots.getLast? = some (some j) ∧ (j = 7 ∨ j = 8) := by
  rw [t.layout]
  exact Tagged.marker 7 (Tagged.roundtrip 7 t.block.slots _ _)

-- Reading the full record fixes all ordinals, including their order
-- across different components of the result tree.
theorem Target.readback (ready : Record.prepare t.tape words = some cells)
    (ok : Record.check t.tape words = true) :
    Within p.menu.bases (t.block.choices (values cells)) ∧
      t.block.inputs (t.block.choices (values cells)) = some words := by
  have bind := (Record.prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := Record.check_iff.mp ok
  cases also.unique bind
  rw [t.layout] at bind pass
  have pinned : ∀ j k, t.block.slots[j]? = some (some k) → values cells (0+j) = k := by
    intro j k hit
    rw [Nat.zero_add]
    apply Scalar.constant bind
    change (t.block.slots ++ trailer snap)[j]? = some (some k)
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]
  have exactWords := PermutationTape.bound_words (v:=values cells) (start:=0) bind
    (fun j x hit => by simp [values,hit])
  simp only [PermutationTape.payload_append,trailer,Tagged.frame,PermutationTape.public_payload,
    List.append_nil] at exactWords
  exact ⟨ChoiceTape.sound t.built pinned pass,
    (ChoiceTape.canonical t.built pinned pass).trans (congrArg some exactWords)⟩

-- Conversely every legal tuple produces the same ordinals after
-- appending the source frame and checking all physical slots and gates.
theorem Target.realize (picked : Within p.menu.bases js) :
    ∃ ws xs, t.block.inputs js = some ws ∧ Record.prepare t.tape ws = some xs ∧
      Record.check t.tape ws = true ∧ t.block.choices (values xs) = js := by
  obtain ⟨ws,xs,enc,binding,limits,accept⟩ := ChoiceTape.complete t.built picked
  let ds := Tagged.frameData 7 (ModuleFrame.frame snap) snap.entry.path
  have bound : Record.Binds t.tape.slots ws (xs ++ ds) := by
    rw [t.layout]
    simpa only [List.append_nil] using
      PermutationTape.bind_append binding (PermutationTape.public_bind ds)
  have range : Record.InRange t.tape (xs ++ ds) := by
    rw [t.layout]
    refine ⟨List.forall_mem_append.mpr ⟨limits,Tagged.frame_bound 7 (by decide) t.size _⟩,?_⟩
    intro g mem j read
    have := (ChoiceTape.local_addresses t.built g mem j read).2
    rw [List.length_append,binding.width]
    omega
  obtain ⟨ok,same⟩ := accept _ (PermutationTape.stored [] xs ds)
  refine ⟨ws,_,enc,Record.prepare_iff.mpr ⟨bound,range⟩,
    Record.check_iff.mpr ⟨_,bound,range,?_⟩,same⟩
  rw [t.layout]
  exact ok

#print axioms Target.marker
#print axioms Target.realize
#print axioms Target.readback

private theorem Target.decodedAt (ready : Record.prepare t.tape words = some cells)
    (ok : Record.check t.tape words = true)
    (atBody : p.menu.positions body = some (t.block.choices (values cells))) :
    t.decode words = some (closeLams c.frame.binders.length body) := by
  have found := (Menu.inverse (t.readback ready ok).1).mpr atBody
  have read := Record.checkedValues_iff.mpr ⟨_,ready,ok,rfl⟩
  simp [decode,read,values] at found ⊢
  rw [found]
  rfl

theorem Target.sound (ok : Record.check t.tape words = true) :
    ∃ body, p.menu.Allows body ∧
      t.decode words = some (closeLams c.frame.binders.length body) ∧
      t.encode (closeLams c.frame.binders.length body) = some words ∧ Certified c body := by
  obtain ⟨cells,bound,range,_⟩ := Record.check_iff.mp ok
  have ready := Record.prepare_iff.mpr ⟨bound,range⟩
  obtain ⟨picked,canonical⟩ := t.readback ready ok
  obtain ⟨x,hit⟩ := Menu.offered picked
  have allowed := (Menu.located hit).1
  refine ⟨x,allowed,t.decodedAt ready ok hit,?_,p.certified allowed⟩
  simp [encode,EventText.Subject.Replay.strip_lams,hit,canonical]

theorem Target.complete (allowed : p.menu.Allows body) :
    ∃ words, t.encode (closeLams c.frame.binders.length body) = some words ∧
      Record.check t.tape words = true ∧
      t.decode words = some (closeLams c.frame.binders.length body) := by
  obtain ⟨js,hit⟩ := Menu.ranked allowed
  obtain ⟨ws,xs,enc,ready,ok,same⟩ := t.realize (Menu.located hit).2.1
  refine ⟨ws,?_,ok,t.decodedAt ready ok (hit.trans (congrArg some same.symm))⟩
  simp [encode,EventText.Subject.Replay.strip_lams,hit,enc]

theorem Target.encode_iff :
    (t.encode caller).isSome ↔
      ∃ body, caller = closeLams c.frame.binders.length body ∧ p.menu.Allows body := by
  constructor
  · intro found
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨body,read,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,located,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨body,EventText.strip_exact read,(Menu.located located).1⟩
  · rintro ⟨x,rfl,allowed⟩
    obtain ⟨ws,hit,_⟩ := t.complete allowed
    exact Option.isSome_iff_exists.mpr ⟨ws,hit⟩

theorem Target.inverse : t.encode caller = some words ↔ t.decode words = some caller := by
  constructor
  · intro written
    obtain ⟨x,rfl,allowed⟩ := t.encode_iff.mp (Option.isSome_iff_exists.mpr ⟨words,written⟩)
    obtain ⟨ws,hit,_,same⟩ := t.complete allowed
    cases Option.some.inj (hit.symm.trans written)
    exact same
  · intro decoded
    obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨_,_,ok,_⟩ := Record.checkedValues_iff.mp read
    obtain ⟨_,_,hit,written,_⟩ := t.sound ok
    cases Option.some.inj (hit.symm.trans decoded)
    exact written

theorem Target.first_checked : Record.check t.tape t.first = true := by
  obtain ⟨picks,encoded⟩ := ChoiceTape.first_ok t.built
  obtain ⟨_,_,hit,_,ok,_⟩ := t.realize picks
  cases Option.some.inj (hit.symm.trans encoded)
  exact ok

#print axioms Target.sound
#print axioms Target.complete
#print axioms Target.inverse
#print axioms Target.first_checked

theorem Menu.at_least_two {m : Menu} : ∀ k ∈ m.bases, 2 ≤ k := by
  induction m with
  | fixed => simp [bases]
  | row _ varying _ => simpa [bases] using varying
  | both l r hl hr => exact List.forall_mem_append.mpr ⟨hl,hr⟩

-- Every emitted tape represents at least two different callers.
-- This is a property of the source family, independent of any record.
theorem Target.alternatives :
    ∃ x y ws us, x ≠ y ∧ ws ≠ us ∧
      t.encode x = some ws ∧ t.encode y = some us ∧
      Record.check t.tape ws = true ∧ Record.check t.tape us = true := by
  have choices : ∃ is ks, Within p.menu.bases is ∧ Within p.menu.bases ks ∧ is ≠ ks := by
    have live := t.active
    have initial := (ChoiceTape.first_ok t.built).1
    have large := Menu.at_least_two (m:=p.menu)
    cases bs : p.menu.bases with
    | nil => exact (live bs).elim
    | cons n ns =>
      rw [bs] at initial large
      have two := large _ List.mem_cons_self
      cases initial with
      | cons _ rest =>
        exact ⟨_,_,.cons (show 0 < n by omega) rest,.cons (show 1 < n by omega) rest,by simp⟩
  obtain ⟨is,ks,il,kl,diff⟩ := choices
  obtain ⟨x,a⟩ := Menu.offered il
  obtain ⟨y,b⟩ := Menu.offered kl
  obtain ⟨ws,encX,okX,backX⟩ := t.complete (Menu.located a).1
  obtain ⟨us,encY,okY,backY⟩ := t.complete (Menu.located b).1
  have distinct : closeLams c.frame.binders.length x ≠ closeLams c.frame.binders.length y := by
    intro same
    have clean := congrArg (strip c.frame.binders.length) same
    simp only [EventText.Subject.Replay.strip_lams,Option.some.injEq] at clean
    subst y
    exact diff (Option.some.inj (a.symm.trans b))
  refine ⟨_,_,_,_,distinct,?_,encX,encY,okX,okY⟩
  rintro rfl
  exact distinct (Option.some.inj (backX.symm.trans backY))

theorem Recipe.direct {p : Recipe c} (forced : p.menu.bases = [])
    (selected : p.menu.consume [] = some (body,[])) :
    Certified c body ∧ ∀ other, p.menu.Allows other ↔ other = body := by
  have valid : Within p.menu.bases [] := by rw [forced]; exact .nil
  have offered := (Menu.located ((Menu.inverse valid).mp selected)).1
  refine ⟨p.certified offered,fun other => ⟨?_,?_⟩⟩
  · intro allowed
    obtain ⟨js,hit⟩ := Menu.ranked allowed
    have picks := (Menu.located hit).2.1
    rw [forced] at picks
    cases picks
    have same := (Menu.inverse valid).mpr hit
    exact (Prod.mk.inj (Option.some.inj (same.symm.trans selected))).1
  · rintro rfl; exact offered

#print axioms Target.alternatives
#print axioms Recipe.direct
end No.OpenLaw
