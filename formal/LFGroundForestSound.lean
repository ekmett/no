import LFGroundForest

/- Certify the entire source-determined site table, not merely the
   particular arms a caller happens to use. -/
namespace No.LFRelative.Ground
set_option autoImplicit false
open Forest

open Std.HashSet in
private theorem distinct_ok {xs : List Nat} (ok : distinct xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have eq : (ofList (x::xs)).size = ((ofList xs).insert x).size :=
      Equiv.size_eq (Equiv.of_forall_mem_iff (by
        intro y
        simp only [mem_ofList,mem_insert,List.contains_iff_mem,List.mem_cons,beq_iff_eq,eq_comm (a:=y) (b:=x)]))
    simp only [distinct,beq_iff_eq,eq,size_insert,mem_ofList,List.contains_iff_mem,
      List.length_cons] at ok
    have bound : (ofList xs).size ≤ xs.length := size_ofList_le
    split at ok
    · omega
    · exact List.nodup_cons.mpr ⟨by assumption,ih (by simp [distinct,Nat.succ.inj ok])⟩

private theorem lookup (rs : List Rule) (k : Nat) :
    ((index rs).getD k {}).rules = rs.filter (fun r => decide (r.out = k)) := by
  induction rs with
  | nil => simp [index]
  | cons r rs ih =>
    simp only [index,List.foldr_cons,Std.HashMap.getD_insert,List.filter_cons,
      beq_iff_eq,decide_eq_true_eq]
    by_cases same : r.out = k
    · subst k
      simp only [↓reduceIte]
      exact congrArg (r :: ·) ih
    · simp only [same,↓reduceIte]
      exact ih

variable {rs : List Rule} {level : Heights} {g i h binders : Nat} {ss : Table} {s : Site}

private theorem site_ok (valid : validate (index rs) level g h ss) (hit : ss[i]? = some s) :
    let rules := options rs level s.goal s.height
    s.arms ≠ [] ∧ (s.arms.map Arm.head).Nodup ∧ s.arms.length = rules.length ∧
    (∀ x ∈ s.arms.zip rules, Fits ss x.1 x.2) ∧
    ∀ arm ∈ s.arms, arm.kids.Nodup ∧ ∀ j ∈ arm.kids,
      ∃ v, ss[j]? = some v ∧ i < j ∧ v.parent = i ∧ v.height + 1 = s.height := by
  simp only [validate,Bool.and_eq_true] at valid
  have checked := List.all_eq_true.mp valid.2 (s,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  change validSite _ _ _ _ _ = true at checked
  have indexed : ((index rs).getD s.goal {}).rules.filter (viable level s.height) =
      options rs level s.goal s.height := by
    simp only [lookup,List.filter_filter,options,Bool.and_comm]
  simp only [validSite,indexed,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff,Option.any_eq_true,
    List.getElem?_toArray,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨nz,distinct⟩,length⟩,pairs⟩,children⟩ := checked
  exact ⟨nz,distinct_ok distinct,length,fun x h => by
    simpa only [matchesRule,Bool.and_eq_true,beq_iff_eq,List.getElem?_toArray,Fits]
      using pairs x h,fun a h => ⟨distinct_ok (children a h).1,(children a h).2⟩⟩

private theorem validated (ok : forestAt rs level g h binders = some ss) :
    validate (index rs) level g h ss := by
  simp [forestAt,guard,Option.bind_eq_some_iff] at ok
  exact ok.2

theorem forestAt_ok (ok : forestAt rs level g h binders = some ss) : Good rs level g ss := by
  have check := validated ok
  have row := fun {i : Nat} {s : Site} (hit : ss[i]? = some s) => site_ok check hit
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,List.head?_eq_getElem?,
    Option.any_eq_true,beq_iff_eq] at check
  obtain ⟨s,first,goal,_⟩ := check.1.2
  refine ⟨check.1.1,⟨s,first,goal,by simp [height,first]⟩,fun hit => (row hit).1,fun hit => (row hit).2.1,
    ?_,?_,fun hit mem => ((row hit).2.2.2.2 _ mem).1,
    fun hit mem => ((row hit).2.2.2.2 _ mem).2 _⟩
  · intro i s a hit mem
    obtain ⟨_,_,len,all,_⟩ := row hit
    obtain ⟨x,pair,rfl⟩ := List.mem_map.mp ((List.map_fst_zip (Nat.le_of_eq len)).symm ▸ mem :
      a ∈ (s.arms.zip (options rs level s.goal s.height)).map Prod.fst)
    exact ⟨x.2,List.of_mem_zip pair |>.2,all x pair⟩
  · intro i s r hit mem
    obtain ⟨_,_,len,all,_⟩ := row hit
    obtain ⟨x,pair,rfl⟩ := List.mem_map.mp ((List.map_snd_zip (Nat.le_of_eq len.symm)).symm ▸ mem :
      r ∈ (s.arms.zip (options rs level s.goal s.height)).map Prod.snd)
    exact ⟨x.1,List.of_mem_zip pair |>.1,all x pair⟩

-- Hashing cannot reorder alternatives or change the first caller.
theorem forestAt_order (ok : forestAt rs level g h binders = some ss) (hit : ss[i]? = some s) :
    s.arms.map Arm.head = (options rs level s.goal s.height).map Rule.head := by
  obtain ⟨_,_,len,pairs,_⟩ := site_ok (validated ok) hit
  let rows := s.arms.zip (options rs level s.goal s.height)
  have same : rows.map (fun x => x.1.head) = rows.map (fun x => x.2.head) :=
    List.map_congr_left fun x mem => (pairs x mem).1
  conv => lhs; rw [← List.map_fst_zip (Nat.le_of_eq len)]
  conv => rhs; rw [← List.map_snd_zip (Nat.le_of_eq len.symm)]
  simpa only [List.map_map,Function.comp_def] using same

theorem forestAt_height (ok : forestAt rs level g h binders = some ss) : height ss = h := by
  have check := validated ok
  simp only [validate,Bool.and_eq_true,List.head?_eq_getElem?,Option.any_eq_true,
    beq_iff_eq] at check
  obtain ⟨s,first,_,eq⟩ := check.1.2
  simp [height,first,eq]

theorem forestAt_range (ok : forestAt rs level g h binders = some ss) :
    0 < level g ∧ level g ≤ height ss ∧ binders + height ss ≤ 256 := by
  rw [forestAt_height ok]
  obtain ⟨_,step,_⟩ := Option.bind_eq_some_iff.mp ok
  unfold propose at step
  obtain ⟨_,check,_⟩ := Option.bind_eq_some_iff.mp step
  unfold guard at check
  split at check <;> first | assumption | contradiction

theorem forest_ok (ok : forest rs level g = some ss) : Good rs level g ss :=
  forestAt_ok ok

theorem forest_order (ok : forest rs level g = some ss) (hit : ss[i]? = some s) :
    s.arms.map Arm.head = (options rs level s.goal s.height).map Rule.head :=
  forestAt_order ok hit

theorem forest_height (ok : forest rs level g = some ss) : height ss = level g :=
  forestAt_height ok

#print axioms forestAt_ok
#print axioms forestAt_order
#print axioms forestAt_range
#print axioms forest_height
#print axioms forest_order
#print axioms forest_ok
end No.LFRelative.Ground
