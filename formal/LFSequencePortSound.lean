import LFSequencePortAnswers
import LFSequencePortAnchor
import LFSequencePort
import LFSequenceRowsSound
import LFSequenceTableSound
import ChoiceRelationSound
import ChoicePortSound
import ChoicePortLayoutSound

namespace No.LFSequencePlan.Problem
set_option autoImplicit false
open ChoiceRelation
open LFRelative.Sequence (Schedule)
open Explicit (Raw)

variable {s : Schedule} (p : Problem s) {js full : List Nat}
    {ds : List (List Nat)} {gs ts : List Raw}

private theorem checkedShape :
    WellFormed p.reduced.sizes p.reduced.tests ∧
    Template.clear (table p.rows) ∧
    p.rows.map List.length = p.reduced.sizes.take p.rows.length := by
  have h := p.shape
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(preflight_iff.mp h.1.1.1.1).1,h.2,h.1.1.1.2⟩

private theorem widths :
    (dimensions p.rows).map List.length = p.rows.map List.length := by
  simp [dimensions,Template.tableShape,table,Function.comp_def]

private theorem fits :
    Port.Fits (p.rows.map List.length) (ports p.rows) := by
  apply Port.layout_fits
  rw [p.widths,show (dimensions p.rows).length = p.rows.length by
    simp [dimensions,Template.tableShape,table]]
  rw [List.take_of_length_le (by simp)]

private theorem within (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js) :
    ChoiceTape.Within (p.rows.map List.length) js := by
  simpa [Resolved.widths,factors,Function.comp_def] using (Tier.valid valid).choose_spec.within

private theorem prefixBound : p.rows.length ≤ p.reduced.sizes.length := by
  have hit := congrArg List.length p.checkedShape.2.2
  simp only [List.length_map,List.length_take] at hit
  omega

-- Separate the original lowered vector from the appended operand rows.
-- Recovering and packing the latter fixes every padding entry as well.
private theorem decompose (valid : Valid p.sizes p.tests full) :
    let js := full.take p.rows.length
    p.tier.Valid (Label.base p.start) (factors p.rows) js ∧
      ∃ ds, Port.Rows (dimensions p.rows) js ds ∧ p.combine js ds = full := by
  obtain ⟨front,back,rfl,base,_⟩ := ChoiceTape.Within.append_iff.mp valid.1
  have len := base.length_eq
  have ⟨main,extra⟩ := (Port.paired p.checkedShape.1 len).mp valid
  have ⟨chosen,lift⟩ := (Tier.lower_exact p.lowered).mp main
  simp only [factors,List.length_map] at chosen lift
  have within := p.within chosen
  have first : front.take (front.take p.rows.length).length = front.take p.rows.length := by
    simp [Nat.min_assoc]
  rw [←len] at extra
  have ⟨good,round⟩ := (Port.suffix_iff p.fits within first).mp extra
  have ⟨read,backwards⟩ := Port.unpack_ok (by rw [p.widths]; exact within) good
  dsimp only
  rw [List.take_append_of_le_length (by rw [len]; exact p.prefixBound)]
  exact ⟨chosen,_,read,by rw [combine,backwards,round,lift]⟩

theorem selected (valid : Valid p.sizes p.tests full) :
    p.tier.Valid (Label.base p.start) (factors p.rows) (full.take p.rows.length) :=
  (p.decompose valid).1

private theorem reverse (rendered : Template.draw (table p.rows) js ds = some (gs,ts))
    (len : (p.reduced.lift js).length = p.reduced.sizes.length) :
    p.opening (p.combine js ds) = some (gs,ts) := by
  have digits := Template.draw_valid rendered
  have count : js.length = (factors p.rows).length := by
    simpa [Template.tableShape,table,factors] using digits.selectors.length_eq
  have prefixOk := Tier.lower_prefix p.lowered count
  rw [factors,List.length_map] at prefixOk
  have compact := Port.pack_ok digits
  have inv := Port.decode_encode compact.1
  rw [opening,combine,List.take_append_of_le_length (by rw [len];exact p.prefixBound),prefixOk,
    ← len,List.drop_left]
  unfold ports dimensions
  rw [inv,compact.2]
  exact rendered

theorem index_ok (hit : p.index gs ts = some full) (_ : Valid p.sizes p.tests full) :
    p.opening full = some (gs,ts) := by
  simp [index,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨js,ds,located,len,rfl⟩ := hit
  exact p.reverse ((Template.find_iff p.checkedShape.2.1).mp located) len

private theorem complete (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js)
    (digits : Port.Rows (dimensions p.rows) js ds) :
    Valid p.sizes p.tests (p.combine js ds) := by
  obtain ⟨main,first⟩ := Tier.lower_complete p.lowered valid
  have len := main.1.length_eq
  apply (Port.paired p.checkedShape.1 len).mpr
  refine ⟨main,?_⟩
  rw [←len]
  have within := p.within valid
  have start : (p.reduced.lift js).take js.length = js := by
    simpa [within.length_eq,factors] using first
  apply (Port.suffix_iff p.fits within start).mpr
  have ok := (Port.pack_ok digits).1
  unfold ports
  rw [Port.decode_encode ok]
  exact ⟨ok,rfl⟩

-- Every selected operand vector has its own checked completion.
theorem complete_draw (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js)
    (rendered : Template.draw (table p.rows) js ds = some (gs,ts)) :
    Valid p.sizes p.tests (p.combine js ds) ∧
      p.opening (p.combine js ds) = some (gs,ts) ∧ p.index gs ts = some (p.combine js ds) := by
  have len := (Tier.lower_complete p.lowered valid).1.1.length_eq
  have located := (Template.find_iff p.checkedShape.2.1).mpr rendered
  exact ⟨p.complete valid (Template.draw_valid rendered),p.reverse rendered len,
    by simp [index,located,len,combine,guard]⟩

theorem decoded (valid : Valid p.sizes p.tests full) :
    ∃ gs ts, p.opening full = some (gs,ts) ∧ p.index gs ts = some full ∧
      Answers s p.start ts gs := by
  obtain ⟨base,ds,digits,eq⟩ := p.decompose valid
  obtain ⟨gs,ts,rendered⟩ := Template.draw_exists digits
  obtain ⟨_,hit,inv⟩ := p.complete_draw base rendered
  rw [eq] at hit inv
  exact ⟨_,_,hit,inv,p.draw_answers (Tier.valid base) rendered⟩

theorem anchor (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js) :
    ∃ full gs ts, Valid p.sizes p.tests full ∧ p.opening full = some (gs,ts) ∧
      choose p.rows js = some ts ∧ goals p.rows js = some gs := by
  obtain ⟨ds,gs,ts,rendered,chosen,goals⟩ := p.draw_anchor (Tier.valid valid)
  obtain ⟨ok,hit,_⟩ := p.complete_draw valid rendered
  exact ⟨_,_,_,ok,hit,chosen,goals⟩

#print axioms selected
#print axioms index_ok
#print axioms complete_draw
#print axioms decoded
#print axioms anchor

end No.LFSequencePlan.Problem
