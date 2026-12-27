import ChoicePort
import ChoiceSwitchSound

namespace No.ChoiceRelation.Port
set_option autoImplicit false
open ChoiceTape (Within)

variable {ns js ds ws : List Nat} {ts : List Observation} {ps : List Slot}
    {p : Slot} {i j n w : Nat}

private theorem tags_cons (i n : Nat) (ns : List Nat) :
    tags i (n::ns) = List.replicate n i ++ tags (i+1) ns := by
  simp [tags,List.zipIdx_cons]

private theorem below (i : Nat) (ns : List Nat) (w : Nat)
    (hit : (tags i ns)[w]? = some j) : i ≤ j := by
  have mem := List.mem_of_getElem? hit
  obtain ⟨⟨_,k⟩,bound,read⟩ := List.mem_flatMap.mp mem
  have lo := (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp bound).1
  have h := (List.mem_replicate.mp read).2
  omega

-- Each occurrence remains indexed by its position within the chosen branch.
private theorem interval (here : ns[j]? = some n) (i w : Nat) :
    (tags i ns)[w]? = some (i+j) ↔
      (ns.take j).sum ≤ w ∧ w < (ns.take j).sum + n := by
  induction ns generalizing i j w with
  | nil => contradiction
  | cons m ns ih =>
    rw [tags_cons]
    by_cases before : w < m
    · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate,if_pos before]
      cases j with
      | zero => cases here; simp [before]
      | succ j => simp; omega
    rw [List.getElem?_append_right (by simp;omega),List.length_replicate]
    cases j with
    | zero =>
      cases here
      exact iff_of_false (fun h => by have := below _ _ _ h; omega) (by simp [before])
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega,ih here]
      simp
      omega

private theorem labels (i : Nat) (ns : List Nat) : (tags i ns).length = ns.sum := by
  induction ns generalizing i with
  | nil => simp [tags]
  | cons n ns ih => simp [tags_cons,ih]

private theorem local_iff (within : Within ns js)
    (fit : ns[p.row]? = some p.widths.length) (old tail : List Nat) :
    (w < p.widths.sum ∧ (p.test (js ++ old).length).Agrees ((js ++ old) ++ w :: tail)) ↔
      ∃ j n, js[p.row]? = some j ∧ p.widths[j]? = some n ∧
        p.offset js.toArray ≤ w ∧ w < p.offset js.toArray + n := by
  obtain ⟨j,read,lt⟩ := Switch.chosen within fit
  have chosen := Switch.older (Switch.older read old) (w :: tail)
  have endCell : ((js ++ old) ++ w :: tail)[(js ++ old).length]? = some w := by simp
  have same := interval (List.getElem?_eq_getElem lt) 0 w
  rw [Nat.zero_add] at same
  simp only [Slot.test, Observation.Agrees, Endpoint.lookup, chosen, endCell]
  simp [List.getElem?_range lt,read,Slot.offset,List.getElem?_eq_getElem lt]
  constructor
  · exact fun h => same.mp h.2
  · intro h
    have yes := same.mpr h
    have := (List.getElem?_eq_some_iff.mp yes).choose
    rw [labels] at this
    exact ⟨this,yes⟩

private theorem suffix (fits : Fits ns ps) (within : Within ns js)
    (old : List Nat) :
    (Within (sizes ps) ws ∧ ∀ t ∈ tests (js++old).length ps, t.Agrees ((js++old) ++ ws)) ↔
      Valid ps js (decode ps js ws) ∧ encode ps js (decode ps js ws) = ws := by
  induction ps generalizing old ws with
  | nil =>
    cases ws with
    | nil => simp [Valid,sizes,tests,Within.nil,decode,encode]
    | cons => exact iff_of_false (fun h => by cases h.1) (fun h => by cases h.2)
  | cons p ps ih =>
    obtain ⟨fit,rest⟩ := List.forall_mem_cons.mp fits
    cases ws with
    | nil => exact iff_of_false (fun h => by cases h.1) (fun h => by cases h.1)
    | cons w ws =>
      have step := ih (ws:=ws) rest (old++[w])
      rw [show js++(old++[w]) = (js++old)++[w] by simp,List.length_append,
          List.length_singleton,List.append_assoc,List.singleton_append] at step
      have here := local_iff (w:=w) within fit old ws
      have joined : tests (js++old).length (p::ps) = p.test (js++old).length ::
          tests ((js++old).length+1) ps := by simp [tests,List.zipIdx_cons]
      rw [joined,List.forall_mem_cons]
      change (Within (p.widths.sum :: sizes ps) (w::ws) ∧ _) ↔ _
      let o := p.offset js.toArray
      have enc : decode (p::ps) js (w::ws) = (w-o) :: decode ps js ws := rfl
      rw [enc, Valid]
      change _ ↔ _ ∧ (o+(w-o)) :: encode ps js (decode ps js ws) = w::ws
      constructor
      · rintro ⟨small,test,others⟩
        cases small with
        | cons lt tails =>
          obtain ⟨j,n,read,slot,lo,hi⟩ := here.mp ⟨lt,test⟩
          obtain ⟨ok,inv⟩ := step.mp ⟨tails,others⟩
          exact ⟨⟨⟨j,n,read,slot,by unfold o; omega⟩,ok⟩,by rw [Nat.add_sub_of_le lo,inv]⟩
      · rintro ⟨⟨⟨j,n,read,slot,small⟩,ok⟩,eq⟩
        obtain ⟨same,inv⟩ := List.cons.inj eq
        have ⟨lt,test⟩ := here.mpr ⟨j,n,read,slot,by unfold o at *; omega⟩
        obtain ⟨tail,others⟩ := step.mpr ⟨ok,inv⟩
        exact ⟨.cons lt tail,test,others⟩

private theorem old {t : Observation} (within : Within ns js)
    (a : t.left.Fits ns) (b : t.right.Fits ns) :
    t.Agrees (js++ws) ↔ t.Agrees js := by
  obtain ⟨_,i,_⟩ := Switch.chosen within a
  obtain ⟨_,j,_⟩ := Switch.chosen within b
  simp [Observation.Agrees,Endpoint.lookup,Switch.older i ws,Switch.older j ws,i,j]

-- New tests read the original selectors. The older equations cannot
-- read the newly appended cells, because their endpoints fit already.
theorem paired (ok : WellFormed ns ts) (len : js.length = ns.length) :
    ChoiceRelation.Valid (ns ++ sizes ps) (ts ++ tests ns.length ps) (js++ws) ↔
      ChoiceRelation.Valid ns ts js ∧
      Within (sizes ps) ws ∧ ∀ t ∈ tests ns.length ps, t.Agrees (js++ws) := by
  rw [ChoiceRelation.Valid,List.forall_mem_append]
  constructor
  · rintro ⟨chosen,before,extra⟩
    obtain ⟨as,bs,e,left,right⟩ := Within.append_iff.mp chosen
    have same := congrArg (List.take ns.length) e
    rw [←len,List.take_left,len,← left.length_eq,List.take_left] at same
    subst as
    have tail := List.append_cancel_left e
    subst bs
    exact ⟨⟨left,fun t h => (old left (ok.2 t h).1 (ok.2 t h).2).mp (before t h)⟩,right,extra⟩
  · rintro ⟨⟨chosen,before⟩,right,extra⟩
    exact ⟨chosen.append right,
      fun t h => (old chosen (ok.2 t h).1 (ok.2 t h).2).mpr (before t h),extra⟩

theorem decode_encode (ok : Valid ps js ds) : decode ps js (encode ps js ds) = ds := by
  induction ps generalizing ds with
  | nil => cases ds <;> first | rfl | contradiction
  | cons p ps ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      change _ :: decode ps js (encode ps js ds) = _
      rw [ih ok.2]
      simp

theorem suffix_iff {head : List Nat} (fits : Fits ns ps) (within : Within ns js)
    (first : head.take js.length = js) :
    (Within (sizes ps) ws ∧ ∀ t ∈ tests head.length ps, t.Agrees (head ++ ws)) ↔
      Valid ps js (decode ps js ws) ∧ encode ps js (decode ps js ws) = ws := by
  have h := suffix (ws:=ws) fits within (head.drop js.length)
  have rep := List.take_append_drop js.length head
  rw [first] at rep
  rwa [rep] at h

#print axioms paired
#print axioms suffix_iff
#print axioms decode_encode

end No.ChoiceRelation.Port
