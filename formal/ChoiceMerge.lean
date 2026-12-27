import ChoiceWalk

/- A completed component can overwrite an older choice. Its reverse
   edges prevent a dependency from crossing the boundary of the update.
   Later roots require only that previously occupied rows stay occupied. -/
namespace No.ChoiceRelation.Propagation
set_option autoImplicit false
open Std (TreeMap)

variable {ns : List Nat} {ts : List Observation} {g : Graph ns ts}
  {P : List Nat → Prop} {done : Picks} {i : Nat}

private def occupied (p : Picks) (i : Nat) := ∃ j, p[i]? = some j

-- All writes at i agree with the desired lookup. In the absence of a
-- write the old value is already correct.
private theorem writes (xs : List (Nat × Fact P)) (v : Option Nat)
    (same : ∀ x, (i,x) ∈ xs → v = some x.digit)
    (miss : (∀ x, (i,x) ∉ xs) → v = done[i]?) :
    (xs.foldl (fun acc p => acc.insert p.1 p.2.digit) done)[i]? = v := by
  induction xs generalizing done with
  | nil => exact (miss (by simp)).symm
  | cons h xs ih =>
    obtain ⟨k,x⟩ := h
    rw [List.foldl_cons]
    apply ih (fun y hit => same y (List.mem_cons_of_mem _ hit))
    intro absent
    by_cases eq : k = i
    · subst k
      rw [TreeMap.getElem?_insert_self]
      exact same x List.mem_cons_self
    simp only [TreeMap.getElem?_insert,Std.compare_eq_iff_eq,if_neg eq]
    apply miss
    intro y
    simp [Ne.symm eq,absent y]

private def merge (done : Picks) (seen : Seen P) : Picks :=
  seen.toList.foldl (fun acc p => acc.insert p.1 p.2.digit) done

private theorem lookup (seen : Seen P) :
    (merge done seen)[i]? = (digits seen i).or done[i]? := by
  apply writes
  · intro x hit
    simp [digits,TreeMap.mem_toList_iff_getElem?_eq_some.mp hit]
  · intro absent
    cases h : seen[i]? with
    | none => simp [digits,h]
    | some x => exact False.elim (absent x (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))

private theorem bounded_merge {seen : Seen P}
    (prior : Bounded ns (fun i => done[i]?)) (newer : Bounded ns (digits seen)) :
    Bounded ns (fun i => (merge done seen)[i]?) := by
  intro i j hit
  simp only [lookup] at hit
  cases h : digits seen i with
  | none => exact prior i j (by simpa [h] using hit)
  | some k =>
    have eq : k = j := by simpa [h] using hit
    exact newer i j (eq ▸ h)

private theorem closed_merge (ok : GraphOK g) {seen : Seen P}
    (prior : Closed g (fun i => done[i]?)) (newer : Closed g (digits seen)) :
    Closed g (fun i => (merge done seen)[i]?) := by
  intro i j hit e edge
  simp only [lookup] at hit
  cases h : digits seen i with
  | some k =>
    have eq : k = j := by simpa [h] using hit
    obtain ⟨l,step,dst⟩ := newer i j (eq ▸ h) e edge
    exact ⟨l,step,by simp [lookup,dst]⟩
  | none =>
    obtain ⟨l,step,dst⟩ := prior i j (by simpa [h] using hit) e edge
    have absent : digits seen e.dst = none := by
      cases found : digits seen e.dst with
      | none => rfl
      | some x =>
        obtain ⟨d,rev,back⟩ := ok.reverse i e edge
        obtain ⟨_,_,bad⟩ := newer e.dst x found d rev
        rw [back,h] at bad
        contradiction
    exact ⟨l,step,by simp [lookup,absent,dst]⟩

private theorem extends_merge (seen : Seen P) (prior : occupied done i) :
    occupied (merge done seen) i := by
  obtain ⟨j,hit⟩ := prior
  exact ⟨_,by rw [lookup,hit,Option.or_some]⟩

-- An exhausted trial has no assignment to certify. A reported
-- conflict carries its own refutation in the type of Stop.
private def Reached (g : Graph ns ts) (want : Nat → Prop) :
    Except (Stop (Valid ns ts)) (Picks × Nat) → Prop
  | .ok (out,_) => Bounded ns (fun i => out[i]?) ∧ Closed g (fun i => out[i]?) ∧
      ∀ i, want i → occupied out i
  | .error .failed => False
  | _ => True

private theorem Reached.weaken {want need : Nat → Prop}
    {res : Except (Stop (Valid ns ts)) (Picks × Nat)}
    (ok : Reached g want res) (take : ∀ i, need i → want i) : Reached g need res := by
  cases res with
  | error e => cases e <;> exact ok
  | ok result =>
    obtain ⟨out,left⟩ := result
    exact ⟨ok.1,ok.2.1,fun i h => ok.2.2 i (take i h)⟩

private theorem component_ok (ok : GraphOK g)
    (prior : Bounded ns (fun i => done[i]?)) (closed : Closed g (fun i => done[i]?))
    {row fuel n : Nat} (atRow : ns[row]? = some n) {xs : List Nat}
    (small : ∀ j ∈ xs, j < n)
    (cover : ∀ js, Valid ns ts js → ∃ j ∈ xs, js[row]? = some j) :
    Reached g (fun i => i = row ∨ occupied done i) (component g done row fuel xs cover) := by
  induction xs generalizing fuel with
  | nil => rw [component]; trivial
  | cons j xs ih =>
    let valid : ∀ js, Valid ns ts js ∧ js[row]? = some j → Valid ns ts js := fun _ h => h.1
    let x : Fact (fun js => Valid ns ts js ∧ js[row]? = some j) := ⟨row,j,fun _ h => h.2⟩
    have result := walk_ok (fuel:=fuel) (n:=n) ok valid x atRow (small j List.mem_cons_self)
    rw [component]
    cases run : walk g valid ∅ [.assign x] fuel with
    | error stop =>
      rw [run] at result
      cases stop with
      | exhausted => trivial
      | failed => exact result
      | conflict left no => exact ih (fun k hit => small k (List.mem_cons_of_mem _ hit)) _
    | ok output =>
      obtain ⟨seen,left⟩ := output
      rw [run] at result
      obtain ⟨bounded,complete,root⟩ := result
      refine ⟨bounded_merge prior bounded,closed_merge ok closed complete,?_⟩
      intro i wanted
      rcases wanted with rfl | old
      · change occupied (merge done seen) _
        exact ⟨j,by rw [lookup]; simp [show digits seen i = some j from root]⟩
      · exact extends_merge seen old

-- The fold proof needs membership alone. The order used to choose
-- narrow seeds and the fuel returned by each trial are unrestricted.
private theorem fold_ok {α : Type} (index : α → Nat)
    (step : Picks × Nat → α → Except (Stop (Valid ns ts)) (Picks × Nat))
    (push : ∀ d f x, Bounded ns (fun i => d[i]?) → Closed g (fun i => d[i]?) →
      Reached g (fun i => i = index x ∨ occupied d i) (step (d,f) x))
    (roots : List α) {fuel : Nat} (prior : Bounded ns (fun i => done[i]?))
    (closed : Closed g (fun i => done[i]?)) :
    Reached g (fun i => occupied done i ∨ ∃ x ∈ roots, index x = i)
      (roots.foldlM step (done,fuel)) := by
  induction roots generalizing done fuel with
  | nil =>
    rw [List.foldlM_nil]
    exact ⟨prior,closed,fun i h => by simpa using h⟩
  | cons x xs ih =>
    have first := push done fuel x prior closed
    rw [List.foldlM_cons]
    cases hit : step (done,fuel) x with
    | error stop => rw [hit] at first; cases stop <;> exact first
    | ok after =>
      obtain ⟨next,left⟩ := after
      rw [hit] at first
      apply (ih (fuel:=left) first.1 first.2.1).weaken
      intro i need
      rcases need with old | ⟨y,mem,rfl⟩
      · exact .inl (first.2.2 i (.inr old))
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (first.2.2 _ (.inl rfl))
      · exact .inr ⟨y,mem,rfl⟩

theorem search_ok (ok : GraphOK g) (fuel : Nat) :
    match search g fuel with
    | .ok (done,_) => Bounded ns (fun i => done[i]?) ∧ Closed g (fun i => done[i]?) ∧
        (∀ i, i < ns.length → ∃ j, done[i]? = some j)
    | .error .failed => False
    | _ => True := by
  change Reached g (fun i => i < ns.length) (search g fuel)
  let roots := ns.zipIdx.attach.mergeSort (fun x y => x.val.1 ≤ y.val.1)
  unfold search
  apply Reached.weaken (want := fun i => occupied ∅ i ∨ ∃ x ∈ roots, x.val.2 = i)
  · apply fold_ok (fun (x : {p // p ∈ ns.zipIdx}) => x.val.2)
    · intro d f x before closed
      have slot := List.mem_zipIdx_iff_getElem?.mp x.property
      dsimp only
      split
      · rename_i used
        rw [TreeMap.contains_eq_isSome_getElem?] at used
        refine ⟨before,closed,?_⟩
        intro i h
        rcases h with rfl | old
        · exact Option.isSome_iff_exists.mp used
        · exact old
      · exact component_ok ok before closed slot (fun _ h => List.mem_range.mp h) _
    · simp [Bounded]
    · simp [Closed]
  · intro i hi
    have mem : (ns[i],i) ∈ ns.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    exact .inr ⟨⟨(ns[i],i),mem⟩,List.mem_mergeSort.mpr (List.mem_attach ..),rfl⟩

#print axioms search_ok
end No.ChoiceRelation.Propagation
