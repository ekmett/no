import LFGroundTape
import LFGroundRulesSound
import LFGroundForestSound
import LFGroundComplete
import LFRelativeTapeSound
import LFRelativeLimits

/- The selector encodes exactly the ground trees of least height.
   Every physical word is fixed by the decoded tree, including
   deactivated sites and the addition scratch space. -/
namespace No.LFRelative.Ground.Target
set_option autoImplicit false
open Explicit (Raw)
open Select (Pick)
variable {source path : String} (t : Target source path) {ws : List Nat}
    {p : Pick} {e : Raw}

theorem validSource : ValidSource t.s := LFRelative.validSource t.valid

theorem rank : Ranks t.rs t.level := levels_ok t.ranked

theorem good : Good t.rs t.level t.g t.ss := forest_ok t.planted

theorem possible : ∃ term u, t.s.signature.check t.s.goal term = some u := by
  obtain ⟨term,tree⟩ := (t.rank t.g (t.level t.g)).mpr ⟨t.good.positive,Nat.le_refl _⟩
  obtain ⟨u,checked,_⟩ := typed t.extracted tree
  exact ⟨term,u,checked⟩

theorem checked : Record.check t.tape ws = true ↔ Record.check t.block.plan ws = true :=
  Framed.checked (base:=5) (path:=path)
    ⟨t.tape,t.text,t.slots,t.gates,t.width,t.rendered,t.decoded⟩ t.built (by decide) t.size

theorem limits : t.tape.slots.length ≤ 4096 ∧ t.tape.gates.length ≤ 16384 ∧
    ∀ g ∈ t.tape.gates, ∀ i ∈ g.reads, i < t.block.plan.slots.length := by
  obtain ⟨_,_,_,_,slots,gates⟩ := TextRecord.decoded_layout t.decoded
  exact ⟨slots,gates,t.gates.symm ▸ (Select.limits t.built).2.2⟩

theorem admission : Compare.supported t.tape = true ∧ ProtectedSetup.Limits t.tape ∧
    GoldTrial.cap t.tape = 0 :=
  Select.admission t.built t.slots t.gates t.width (t.rendered ▸ t.decoded)

theorem decoded_pick (ok : Record.check t.tape ws = true) (term : t.read ws = some e) :
    ∃ p, Select.Valid t.ss.length (layout t.ss) p ∧ t.instantiate p = some e ∧
      t.block.encode p = some ws := by
  obtain ⟨cells,ready,chosen⟩ := Option.bind_eq_some_iff.mp term
  obtain ⟨valid,words⟩ := Select.sound t.built ready (t.checked.mp ok)
  exact ⟨_,valid,chosen,words⟩

theorem complete (solution : Solution t e) :
    ∃ words, Record.check t.tape words = true ∧ t.read words = some e := by
  obtain ⟨p,valid,term⟩ := solution.picked
  obtain ⟨ws,_,_,ready,checked,same⟩ := Select.complete t.built valid
  exact ⟨ws,t.checked.mpr checked,by simp [read,ready,same,instantiate,term]⟩

theorem solution_iff : Solution t e ↔ Derives t.rs t.g (t.level t.g) e := by
  refine ⟨Solution.derived,fun tree => ?_⟩
  exact ⟨complete_pick t.good t.rank tree,tree,typed t.extracted tree⟩

theorem inhabited : ∃ ws, Record.check t.tape ws = true := by
  obtain ⟨_,tree⟩ := (t.rank t.g (t.level t.g)).mpr ⟨t.good.positive,Nat.le_refl _⟩
  obtain ⟨ws,accepted,_⟩ := t.complete (t.solution_iff.mpr tree)
  exact ⟨ws,accepted⟩

theorem derivation (solution : Solution t e) :
    ∃ u, LFRelative.Derives t.s.signature e t.s.goal u ∧ Usage.run u [] = some [] := by
  obtain ⟨u,checked,usage⟩ := solution.checked
  exact ⟨u,derive checked,usage⟩

theorem realize (valid : Select.Valid t.ss.length (layout t.ss) p) :
    ∃ term, t.instantiate p = some term ∧ Solution t term := by
  obtain ⟨term,built,tree⟩ := realized t.good ((valid_iff t.good).mp valid)
  exact ⟨term,built.decode t.good,⟨p,valid,built.decode t.good⟩,tree,typed t.extracted tree⟩

theorem extract (ok : Record.check t.tape ws = true) :
    ∃ term, t.read ws = some term ∧ Solution t term := by
  have before := t.checked.mp ok
  obtain ⟨_,bind,fit,_⟩ := Record.check_iff.mp before
  have ready := Record.prepare_iff.mpr (And.intro bind fit)
  obtain ⟨valid,_⟩ := Select.sound t.built ready before
  obtain ⟨e,picked,typed⟩ := t.realize valid
  exact ⟨e,by simp [read,ready,picked],typed⟩

theorem sound (ok : Record.check t.tape ws = true) : ∃ term, Solution t term := by
  obtain ⟨e,_,solution⟩ := t.extract ok
  exact ⟨e,solution⟩

theorem represented :
    (∃ ws, Record.check t.tape ws = true ∧ t.read ws = some e) ↔
      Derives t.rs t.g (t.level t.g) e := by
  constructor
  · rintro ⟨ws,ok,pick⟩
    obtain ⟨_,same,sol⟩ := t.extract ok
    cases Option.some.inj (pick.symm.trans same)
    exact sol.derived
  · exact fun tree => t.complete (t.solution_iff.mpr tree)

theorem canonical (ok : Record.check t.tape ws = true) (term : t.read ws = some e) :
    (encode t.ss e).bind t.block.encode = some ws := by
  obtain ⟨p,allowed,shown,words⟩ := t.decoded_pick ok term
  obtain ⟨_,pick,encoded,_⟩ := Ground.valid t.good allowed
  cases Option.some.inj (shown.symm.trans pick)
  rw [encoded,Option.bind_some,words]

theorem unique_words {other : List Nat}
    (ok : Record.check t.tape ws = true) (term : t.read ws = some e)
    (ok' : Record.check t.tape other = true) (term' : t.read other = some e) :
    ws = other :=
  Option.some.inj ((t.canonical ok term).symm.trans (t.canonical ok' term'))

theorem exact_words :
    Record.check t.tape ws = true ∧ t.read ws = some e ↔
      Derives t.rs t.g (t.level t.g) e ∧ (encode t.ss e).bind t.block.encode = some ws := by
  constructor
  · rintro ⟨ok,read⟩
    exact ⟨t.represented.mp ⟨ws,ok,read⟩,t.canonical ok read⟩
  · rintro ⟨tree,words⟩
    obtain ⟨_,ok,read⟩ := t.represented.mpr tree
    cases Option.some.inj (words.symm.trans (t.canonical ok read))
    exact ⟨ok,read⟩

#print axioms validSource
#print axioms rank
#print axioms good
#print axioms possible
#print axioms checked
#print axioms limits
#print axioms admission
#print axioms decoded_pick
#print axioms complete
#print axioms solution_iff
#print axioms inhabited
#print axioms derivation
#print axioms realize
#print axioms extract
#print axioms sound
#print axioms represented
#print axioms canonical
#print axioms unique_words
#print axioms exact_words
end No.LFRelative.Ground.Target
