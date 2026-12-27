import LFSequenceRowsSound
import LFSequencePortTypingSound
import LFSequenceTableSound

/- Selecting the first name for every independent operand recovers
   exactly the original candidate and goal at each selected site. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open ChoiceRelation
open LFRelative.Sequence (Schedule)

theorem Problem.confirmed_anchor {s : Schedule} (p : Problem s)
    {row : Row} (member : row ∈ p.rows) {c : Candidate} (present : c ∈ row) :
    c.form.anchor = some c.term := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
  have checked := List.all_eq_true.mp p.templateCheck (row,i)
    (List.mem_zipIdx_iff_getElem?.mpr hit)
  have good := List.all_eq_true.mp checked c present
  cases eq : c.template with
  | none => simp [Candidate.form,eq,Template.fixed,Template.anchor,Template.render,
      Template.select,Template.plug]
  | some t =>
    simp [Candidate.confirm,eq,Option.any_eq_true] at good
    obtain ⟨_,a,⟨_,valid⟩,same,_⟩ := good
    simpa [Candidate.form,eq,same] using validTemplate_zero valid

private theorem draw_fixed {rows : List Row} {js : List Nat}
    (anchors : ∀ r ∈ rows, ∀ c ∈ r, c.form.anchor = some c.term)
    (within : ChoiceTape.Within (rows.map List.length) js) :
    ∃ digits gs ts, Template.draw (table rows) js digits = some (gs,ts) ∧
      choose rows js = some ts ∧ goals rows js = some gs := by
  induction rows generalizing js with
  | nil => cases within; exact ⟨[],[],[],rfl,rfl,rfl⟩
  | cons row rows ih =>
    obtain ⟨here,more⟩ := List.forall_mem_cons.mp anchors
    cases within with
    | @cons j _ _ js lt rest =>
      obtain ⟨ds,gs,ts,draw,terms,actual⟩ := ih more rest
      have hit := List.getElem?_eq_getElem lt
      have base := here _ (List.mem_of_getElem? hit)
      rw [Template.anchor_eq] at base
      refine ⟨List.replicate row[j].form.args.length 0 :: ds,
        row[j].actual :: gs,row[j].term :: ts,?_,?_,?_⟩
      · rw [show table (row::rows) = row.map (fun c => (c.actual,c.form)) :: table rows from rfl]
        simp [Template.draw,hit,base,draw]
      · simp [choose,hit,terms]
      · simp [goals,hit,actual]

theorem Problem.draw_anchor {s : Schedule} (p : Problem s) {js : List Nat}
    (valid : Resolved.Valid (Label.base p.start) (factors p.rows) js) :
    ∃ digits gs ts, Template.draw (table p.rows) js digits = some (gs,ts) ∧
      choose p.rows js = some ts ∧ goals p.rows js = some gs := by
  apply draw_fixed (fun _ row _ candidate => p.confirmed_anchor row candidate)
  obtain ⟨_,selected⟩ := valid
  simpa [Resolved.widths,factors,Function.comp_def] using selected.within

#print axioms Problem.confirmed_anchor
#print axioms Problem.draw_anchor
end No.LFSequencePlan
