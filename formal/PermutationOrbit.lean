import Permutation

/- Each demand chooses an original rank. Equal labels may exchange ranks
   even if their occurrences are separated by other labels. Only the
   number of choices is computed. The lists below exist in proofs. -/
namespace No.Permutation
set_option autoImplicit false

variable {α : Type} {supply demand : List α} {js : List Nat}

def orbit (supply : List α) [DecidableEq α] : Nat :=
  match supply with
  | [] => 1
  | a :: rest => (1 + rest.count a) * orbit rest

variable [DecidableEq α]

theorem orbit_perm (p : supply.Perm demand) : orbit supply = orbit demand := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [orbit,p.count_eq a,ih]
  | swap a b xs =>
    by_cases e : a = b
    · subst b; rfl
    · simp [orbit,e,Ne.symm e,Nat.mul_left_comm]
  | trans _ _ left right => exact left.trans right

private theorem count_some (a : α) (xs : List α) :
    @List.count (Option α) instBEqOfDecidableEq (some a) (xs.map some) = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.count_cons,ih]

private theorem orbit_some (xs : List α) : orbit (xs.map some) = orbit xs := by
  induction xs <;> simp_all [orbit,count_some]

-- Each available first rank contributes one disjoint block of tails.
private theorem blocks {P : Nat → List Nat → Prop} {n : Nat} {heads : List Nat}
    (nd : heads.Nodup)
    (part : ∀ j ∈ heads, ∃ ys : List (List Nat), ys.Nodup ∧ ys.length = n ∧
      ∀ y, y ∈ ys ↔ P j y) :
    ∃ rows : List (List Nat), rows.Nodup ∧ rows.length = heads.length * n ∧
      ∀ row, row ∈ rows ↔ ∃ j ∈ heads, ∃ y, row = j :: y ∧ P j y := by
  induction heads with
  | nil => exact ⟨[],by simp⟩
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ys,ny,ly,hy⟩ := part i List.mem_cons_self
    obtain ⟨zs,nz,lz,hz⟩ := ih tail (fun j mem => part j (List.mem_cons_of_mem _ mem))
    refine ⟨ys.map (List.cons i) ++ zs, List.nodup_append.mpr ⟨?_,nz,?_⟩,?_,?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) ny)
    · intro a ha b hb eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,m,z,rfl,_⟩ := (hz b).mp hb
      exact fresh ((List.cons.inj eq).1.symm ▸ m)
    · simp [ly,lz,Nat.succ_mul,Nat.add_comm]
    · intro row
      simp only [List.mem_append,List.mem_map,hy,hz,List.mem_cons]
      constructor
      · rintro (⟨y,h,rfl⟩ | ⟨j,m,y,h⟩)
        · exact ⟨i,.inl rfl,y,rfl,h⟩
        · exact ⟨j,.inr m,y,h⟩
      · rintro ⟨j,rfl|m,y,rfl,h⟩
        · exact .inl ⟨y,h,rfl⟩
        · exact .inr ⟨j,m,y,rfl,h⟩

-- Removing the chosen rank leaves the same original numbering for
-- every other position. No ordering assumption on the labels is needed.
private theorem orders_for (label : Nat → α) (free : List Nat) (nd : free.Nodup)
    (labels : (free.map label).Perm demand) :
    ∃ rows : List (List Nat), rows.Nodup ∧ rows.length = orbit demand ∧
      ∀ row, row ∈ rows ↔ row.map label = demand ∧ row.Perm free := by
  induction demand generalizing free with
  | nil =>
    have e : free = [] := by simpa using labels
    subst free
    exact ⟨[[]],by simp [orbit]⟩
  | cons a xs ih =>
    let heads := free.filter (fun i => label i == a)
    have size : heads.length = 1 + xs.count a := by
      have h := labels.count_eq a
      rw [List.count_cons_self,Nat.add_comm,List.count_eq_length_filter,List.filter_map,
        List.length_map] at h
      exact h
    have part : ∀ j ∈ heads, ∃ ys : List (List Nat), ys.Nodup ∧ ys.length = orbit xs ∧
        ∀ y, y ∈ ys ↔ y.map label = xs ∧ y.Perm (free.erase j) := by
      intro j mem
      obtain ⟨hit,eq⟩ := List.mem_filter.mp mem
      apply ih _ (nd.erase j)
      have p := ((List.perm_cons_erase hit).map label).symm.trans labels
      rw [List.map_cons,beq_iff_eq.mp eq] at p
      exact p.cons_inv
    have distinct : heads.Nodup := List.Pairwise.filter _ nd
    obtain ⟨rows,unique,len,cover⟩ := blocks distinct part
    refine ⟨rows,unique,by rw [len,size,orbit],?_⟩
    intro row
    rw [cover]
    constructor
    · rintro ⟨j,mem,ys,rfl,eq,p⟩
      obtain ⟨hit,good⟩ := List.mem_filter.mp mem
      exact ⟨by rw [List.map_cons,beq_iff_eq.mp good,eq],
        (p.cons j).trans (List.perm_cons_erase hit).symm⟩
    · rintro ⟨eq,p⟩
      cases row with
      | nil => contradiction
      | cons j ys =>
        obtain ⟨good,rest⟩ := List.cons.inj eq
        have hit := p.mem_iff.mp List.mem_cons_self
        exact ⟨j,List.mem_filter.mpr ⟨hit,beq_iff_eq.mpr good⟩,ys,rfl,rest,
          (p.trans (List.perm_cons_erase hit)).cons_inv⟩

theorem Assigned.orbit_complete (h : Assigned supply demand js) :
    ∃ orders : List (List Nat), orders.Nodup ∧ orders.length = orbit supply ∧
      ∀ order, order ∈ orders ↔ Assigned supply demand order := by
  let label := fun j : Nat => supply[j]?
  have restore : (List.range supply.length).map label = supply.map some := by
    apply List.ext_getElem (by simp)
    intro i _ inside
    have lt : i < supply.length := by simpa using inside
    simp [label,List.getElem?_eq_getElem lt]
  have labels := (h.2.map label).symm
  have hit : js.map label = demand.map some := matches_iff.mp h.1
  rw [hit] at labels
  obtain ⟨rows,nd,len,cover⟩ := orders_for label _ List.nodup_range labels
  rw [restore] at labels
  rw [← orbit_perm labels,orbit_some] at len
  exact ⟨rows,nd,len,fun order => by rw [cover,Assigned,matches_iff]⟩

theorem Assigned.orbit_witnesses (h : Assigned supply demand js) :
    ∃ orders : List (List Nat), orders.Nodup ∧ orders.length = orbit supply ∧
      ∀ order ∈ orders, Assigned supply demand order := by
  obtain ⟨orders,nd,len,cover⟩ := h.orbit_complete
  exact ⟨orders,nd,len,fun order => (cover order).mp⟩

example : ∃ orders : List (List Nat), orders.Nodup ∧ orders.length = 4 ∧
    ∀ order, order ∈ orders ↔ Assigned [7,4,7,4] [4,7,7,4] order := by
  have h : Assigned [7,4,7,4] [4,7,7,4] [1,0,2,3] := by rw [assigned_iff]; decide
  exact h.orbit_complete

#print axioms Assigned.orbit_complete
#print axioms Assigned.orbit_witnesses
#print axioms orbit_perm

end No.Permutation
