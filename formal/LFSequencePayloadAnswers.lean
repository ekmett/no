import LFSequencePayloadScope
import LFSequencePayloadConditionSound
import LFSequencePayloadReadSound

/- Open only the selected ordinal of each proof menu. Every use of
   a payload cell is linked back to the term installed at that source
   position, including earlier aliases of the same numerical value. -/
namespace No.LFSequencePlan.Payload.Layout
set_option autoImplicit false
open Explicit (Raw)
open LFRelative.Sequence (Schedule)
open ChoiceRelation.Payload (Assignment Arg Test Valid)

variable {s : Schedule} (p : Layout s) {a : Assignment} {gs ts : List Raw}

private theorem digit {sizes js : List Nat} {i n : Nat} (w : ChoiceTape.Within sizes js)
    (slot : sizes[i]? = some n) : ∃ j, js[i]? = some j ∧ j < n := by
  induction w generalizing i with
  | nil => contradiction
  | cons bound _ ih =>
    cases i with
    | zero => cases slot; exact ⟨_,rfl,bound⟩
    | succ i => exact ih slot

private theorem tested {i : Nat} {row : List (List Test)}
    (valid : Valid p.spec a) (slot : p.spec.menus[i]? = some row) :
    ∃ j tests, a.choices[i]? = some j ∧ row[j]? = some tests ∧
      ∀ t ∈ tests, Test.Holds a.values t := by
  have pos : (p.spec.menus.map List.length)[i]? = some row.length := by
    rw [List.getElem?_map,slot]; rfl
  obtain ⟨j,d,h⟩ := digit valid.2.2.1 pos
  have r := List.getElem?_eq_getElem h
  exact ⟨_,_,d,r,valid.2.2.2 _ _ _ _ slot d r⟩

theorem selected (valid : Valid p.spec a) (got : p.opening a = some (gs,ts)) :
    Selected s.decls.toArray p.start s.targets.length ts a.values := by
  refine ⟨valid.1,valid.2.1,by rw [(p.opening_size got).2]; omega,?_,?_⟩
  · intro i before
    obtain ⟨d,pos,ty⟩ := p.bindingNat i before
    simp [pos,ty]
  intro i before
  obtain ⟨_,j,n,choice,value,body⟩ := p.opening_binding got before
  rcases body with ⟨_,term⟩ | ⟨k,rfl,lt,term⟩
  · exact ⟨_,term,.inl (by simp [Arg.eval,value])⟩
  have menu : p.spec.menus[i]? = some (arms i) := by
    simp only [spec]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simpa),
      List.getElem?_map,List.getElem?_range before]; rfl
  have arm : (arms i)[k+1]? = some [Test.eq (.cell i) (.cell k)] := by
    simp [arms,lt]
  have same := valid.2.2.2 _ _ _ _ menu choice arm _ List.mem_cons_self
  exact ⟨_,term,.inr ⟨k,lt,by congr 1; omega,same⟩⟩

theorem cleared (valid : Valid p.spec a) (chosen : Selected s.decls.toArray p.start
    s.targets.length ts a.values) : Fixed.Cleared s p.start ts := by
  intro c mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨before,after,formed,tests,slot,got⟩ := p.assertions_ok i c hit
  have menu : p.spec.menus[s.targets.length+s.queries.length+i]? = some [tests] := by
    simp only [spec]
    rw [List.getElem?_append_right (by simp [p.tests_size])]
    simp [p.tests_size,slot]
  obtain ⟨j,used,_,pos,sat⟩ := p.tested valid menu
  have same : used = tests := List.mem_singleton.mp (List.mem_of_getElem? pos)
  subst used
  exact ⟨before,after,chosen.fixed s.definitions (Nat.le_of_lt before) formed got sat⟩

theorem answers (valid : Valid p.spec a) (got : p.opening a = some (gs,ts)) :
    Answers s p.start ts gs := by
  have chosen := p.selected valid got
  refine ⟨p.order,p.bound,(p.opening_size got).2,.inl p.noDefinitions,p.assumed,?_,?_,p.cleared valid chosen,?_⟩
  · intro i t before term
    obtain ⟨d,pos,ty⟩ := p.bindingNat i before
    refine ⟨d,pos,?_,?_⟩
    · rw [ty]; exact (p.opening_binding got before).1
    · rw [ty]; exact chosen.binding before term
  · intro j d le slot
    exact p.trailing j d le slot _ (history_size s.definitions chosen.size le)
  · intro i q hit
    obtain ⟨closed,formed,row,tests,atRow,atTests,check⟩ := p.queries_ok i q hit
    obtain ⟨goal,body,j,t,elected,idx,pos,term⟩ := p.opening_query got hit
    cases Option.some.inj (elected.symm.trans atRow)
    have inside := (List.getElem?_eq_some_iff.mp atTests).choose
    have menu : p.spec.menus[s.targets.length+i]? = some tests := by
      simp only [spec]
      rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by simp)]
      simpa using atTests
    obtain ⟨k,used,sel,seen,sat⟩ := p.tested valid menu
    cases Option.some.inj (sel.symm.trans idx)
    obtain ⟨_,same,ok⟩ := check _ _ seen
    cases Option.some.inj (same.symm.trans pos)
    exact ⟨_,_,goal,term,(LFRelative.Sequence.Realizes.ordinary closed (ordinary ok)).mpr rfl,
      chosen.query p.bound formed ok sat⟩

#print axioms selected
#print axioms cleared
#print axioms answers
end No.LFSequencePlan.Payload.Layout
