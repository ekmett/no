import ChoiceResolvedPair
import ChoiceResolvedGuardSound
import ChoiceCompareSound

namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open ChoiceTape (Within)
open Partial (Reduction)

variable {base i : Nat} {rows : List Data} {js full : List Nat}
    {p q : Reduction} {cs : List GuardCheck} {ps : List PairCheck}

private theorem read_prefix {head : List Nat} (before : full.take head.length = head)
    (lt : i < head.length) : full[i]? = head[i]? := by
  have h := congrArg (fun l : List Nat => l[i]?) before
  simpa [List.getElem?_take,lt] using h

private def directAt (base : Nat) (rows : List Data) (i : Nat) :=
  (endpoints base rows).toArray[i]?.getD ⟨i,[]⟩

private theorem direct_lookup (earlier : Earlier base rows) (wc : Within (widths rows) js)
    (before : full.take js.length = js) (lt : i < rows.length)
    (terminal : (rows.map fun r => r.values.all (fun v => decide (v < base))).toArray[i]?.getD false = true) :
    (directAt base rows i).lookup full = (computed base rows js)[i]? := by
  have len : js.length = rows.length := by simpa [widths] using wc.length_eq
  obtain ⟨r,j,v,hit,digit,label⟩ := selected wc lt
  have key := (computes earlier wc).2 i r j v hit digit label
  simp only [List.getElem?_toArray,List.getElem?_map,hit,Option.map_some,Option.getD_some] at terminal
  have small := of_decide_eq_true (List.all_eq_true.mp terminal v (List.mem_of_getElem? label))
  have original := read_prefix before (i:=i) (by omega)
  simp [directAt,endpoints,List.getElem?_zipIdx,hit,Endpoint.lookup,original,digit,label,
    key,result,Resolved.key,small]

private def codedAt (base : Nat) (rows : List Data) (i : Nat) : Endpoint :=
  ⟨rows.length+i,vocabulary base rows⟩

private theorem coded_lookup (earlier : Earlier base rows) (wc : Within (widths rows) js)
    (before : full.take (numbered base rows js).length = numbered base rows js) (lt : i < rows.length) :
    (codedAt base rows i).lookup full = (computed base rows js)[i]? := by
  have len : js.length = rows.length := by simpa [widths] using wc.length_eq
  obtain ⟨bounded,recovered⟩ := encode earlier wc (computes earlier wc)
  have bound : i < (rank base rows (computed base rows js)).length := by
    simpa [bounded.length_eq,slots] using lt
  have digit := List.getElem?_eq_getElem bound
  obtain ⟨k,inList,entry⟩ := lookup bounded digit
  rw [recovered] at entry
  have h := read_prefix before (i:=rows.length+i) (by simp [numbered,len,bound])
  rw [numbered,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,digit] at h
  simp [codedAt,Endpoint.lookup,h,inList,entry]

private theorem labels_iff (t : PairTest) (a b : Option Nat) :
    (∃ x y, a = some x ∧ b = some y ∧ Ordered.numeric x ∧ Ordered.numeric y ∧
      (if decide (t = .lt) then x < y else x ≠ y)) ↔
    (∃ m n, a = some (m+1) ∧ b = some (n+1) ∧ m < 2^256 ∧ n < 2^256 ∧ t.accept m n) := by
  rcases a with _|(_|x) <;> rcases b with _|(_|y) <;> cases t <;>
    simp [Ordered.numeric,PairTest.accept] <;> omega

private theorem observation (atRow : Nat → Endpoint) (fits : pairFits rows ps)
    (len : js.length = rows.length) (before : full.take js.length = js)
    (values : ∀ c ∈ ps, ∀ i, (i = c.guard.x ∨ i = c.guard.y) →
      i < rows.length → (atRow i).lookup full = (computed base rows js)[i]?) :
    (∀ r ∈ ps.map (fun c => c.rule atRow), r.Holds full) ↔
      PairHolds ps js (computed base rows js) := by
  simp only [List.forall_mem_map,PairHolds]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro mem
  obtain ⟨a,b,earlier,_⟩ := of_decide_eq_true (List.all_eq_true.mp fits c mem)
  simp only [PairCheck.rule,Ordered.Rule.Holds,read_prefix before (i:=c.site) (by omega),
    values c mem _ (.inl rfl) (by omega),values c mem _ (.inr rfl) (by omega),labels_iff]

private abbrev Primary (base : Nat) (rows : List Data) (cs : List GuardCheck) (js : List Nat) :=
  Valid base rows js ∧ Holds cs js (computed base rows js)

private structure Stage (base : Nat) (rows : List Data) (cs : List GuardCheck) (ps : List PairCheck)
    (p : Reduction) : Prop where
  ordered : Earlier base rows
  unchanged : ∀ js : List Nat, js.length = rows.length → (p.lift js).take rows.length = js
  complete : ∀ js, Primary base rows cs js → ChoiceRelation.Valid p.sizes p.tests (p.lift js)
  exact : ∀ full, ChoiceRelation.Valid p.sizes p.tests full →
    Primary base rows cs (full.take rows.length) ∧ p.lift (full.take rows.length) = full
  endpoints : ∀ js, Valid base rows js →
    ((∀ r ∈ pairRules base rows ps (pairDirect base rows ps), r.Holds (p.lift js)) ↔
      PairHolds ps js (computed base rows js))

private theorem pairRoutes (hit : pairLower base rows cs ps = some q) :
    (ps = [] ∧ guardedLower base rows cs = some q) ∨
    ∃ p, Stage base rows cs ps p ∧
      Ordered.lower p (pairRules base rows ps (pairDirect base rows ps)) = some q := by
  unfold pairLower at hit
  split at hit
  · exact .inl ⟨List.isEmpty_iff.mp (by assumption),hit⟩
  simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,_,_,_,step,run⟩ := hit
  simp at step
  obtain ⟨valid,unary,fits⟩ := step
  right
  split at run <;> obtain ⟨p,prior,done⟩ := Option.bind_eq_some_iff.mp run <;> refine ⟨p,?_,done⟩
  · rename_i direct
    have ordered := guardedLower_earlier prior
    refine ⟨ordered,fun _ => guardedLower_prefix prior,
      fun _ ok => (guardedLower_complete prior ok).1,
      fun _ => (guardedLower_exact prior).mp,?_⟩
    rintro js ⟨_,ok⟩
    have len : js.length = rows.length := by simpa [widths] using ok.within.length_eq
    have left := guardedLower_prefix prior len
    rw [←len] at left
    rw [pairRules,if_pos direct]
    refine observation (directAt base rows) fits len left ?_
    intro c mem i pos lt
    have seen := Bool.and_eq_true_iff.mp (List.all_eq_true.mp direct c mem)
    apply direct_lookup ordered ok.within left lt
    rcases pos with rfl|rfl
    · exact seen.1
    · exact seen.2
  · rename_i aliases
    have ordered := guardedCoupled_earlier valid unary prior
    refine ⟨ordered,fun _ => guardedCoupled_prefix valid unary prior,
      fun _ ok => (guardedCoupled_complete valid unary prior ok).1,
      fun _ => (guardedCoupled_exact valid unary prior).mp,?_⟩
    rintro js ⟨_,ok⟩
    have len : js.length = rows.length := by simpa [widths] using ok.within.length_eq
    have left := guardedCoupled_prefix valid unary prior len
    rw [←len] at left
    rw [pairRules,if_neg aliases]
    exact observation (codedAt base rows) fits len left fun _ _ _ _ lt =>
      coded_lookup ordered ok.within (guardedCoupled_numbered prior js) lt

theorem pairLower_earlier (hit : pairLower base rows cs ps = some q) :
    Earlier base rows := by
  rcases pairRoutes hit with ⟨_,plain⟩ | ⟨_,first,_⟩
  · exact guardedLower_earlier plain
  · exact first.ordered

theorem pairLower_prefix (hit : pairLower base rows cs ps = some q)
    (len : js.length = rows.length) : (q.lift js).take rows.length = js := by
  rcases pairRoutes hit with ⟨_,plain⟩ | ⟨p,first,more⟩
  · exact guardedLower_prefix plain len
  have same := first.unchanged js len
  have room : rows.length ≤ (p.lift js).length := by
    have := congrArg List.length same
    rw [List.length_take] at this
    omega
  rw [Ordered.lower_lift more,Ordered.extend,Ordered.finish,List.take_append_of_le_length room,same]

theorem pairLower_complete (hit : pairLower base rows cs ps = some q)
    (ok : Valid base rows js ∧ Holds cs js (computed base rows js) ∧
      PairHolds ps js (computed base rows js)) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take rows.length = js := by
  have len : js.length = rows.length := by simpa [widths] using ok.1.choose_spec.within.length_eq
  refine ⟨?_,pairLower_prefix hit len⟩
  rcases pairRoutes hit with ⟨_,plain⟩ | ⟨p,first,more⟩
  · exact (guardedLower_complete plain ⟨ok.1,ok.2.1⟩).1
  · exact (Ordered.lower_complete more (first.complete js ⟨ok.1,ok.2.1⟩)
      ((first.endpoints js ok.1).mpr ok.2.2)).1

theorem pairLower_exact (hit : pairLower base rows cs ps = some q) :
    ChoiceRelation.Valid q.sizes q.tests full ↔
      (Valid base rows (full.take rows.length) ∧
       Holds cs (full.take rows.length) (computed base rows (full.take rows.length)) ∧
       PairHolds ps (full.take rows.length) (computed base rows (full.take rows.length))) ∧
       q.lift (full.take rows.length) = full := by
  constructor
  · intro valid
    rcases pairRoutes hit with ⟨rfl,plain⟩ | ⟨p,first,more⟩
    · obtain ⟨⟨baseOK,met⟩,same⟩ := (guardedLower_exact plain).mp valid
      exact ⟨⟨baseOK,met,by simp [PairHolds]⟩,same⟩
    obtain ⟨earlier,checks,combined⟩ := (Ordered.lower_exact more).mp valid
    obtain ⟨⟨baseOK,unary⟩,saved⟩ := first.exact _ earlier
    have size : ((full.take p.sizes.length).take rows.length).length = rows.length := by
      simpa [widths] using baseOK.choose_spec.within.length_eq
    have room : rows.length ≤ p.sizes.length := by
      simp only [List.length_take] at size
      omega
    have firstRows : (full.take p.sizes.length).take rows.length = full.take rows.length := by
      rw [List.take_take,Nat.min_eq_left room]
    rw [firstRows] at baseOK unary saved
    rw [← saved] at checks
    exact ⟨⟨baseOK,unary,(first.endpoints _ baseOK).mp checks⟩,
      by rw [Ordered.lower_lift more,saved]; exact combined⟩
  rintro ⟨valid,same⟩
  rw [←same]
  exact (pairLower_complete hit valid).1

#print axioms pairLower_earlier
#print axioms pairLower_prefix
#print axioms pairLower_complete
#print axioms pairLower_exact

end No.ChoiceRelation.Resolved
