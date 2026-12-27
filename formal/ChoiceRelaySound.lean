import ChoiceRelay

namespace No.ChoiceRelation.Relay
set_option autoImplicit false
open Partial (Link)

variable {ins : List Input} {t : Input} {row slot j key : Nat} {full : List Nat}

private theorem support_nodup (t : Input) : (support t).Nodup := by
  cases t with
  | inl => simp [support]
  | inr => exact Std.TreeSet.distinct_toList.imp fun h eq => h (by rw [eq]; simp)

theorem cells_nodup (ins : List Input) : (cells ins).Nodup := by
  rw [cells,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · rintro ⟨t,i⟩ _
    rw [List.pairwise_map]
    exact (support_nodup t).imp fun ne eq => ne (Prod.mk.inj eq).2
  rw [List.pairwise_iff_getElem]
  intro i j a b lt
  simp only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add,List.forall_mem_map]
  intro _ _ _ _ eq
  exact Nat.ne_of_lt lt (Prod.mk.inj eq).1

-- A local table never exceeds the sum of its input widths.
-- Different aliases do not generate a Cartesian product.
theorem cells_bound (ins : List Input) :
    (cells ins).length ≤ (ins.map fun t =>
      match t with | .inl _ => 1 | .inr e => e.labels.length).sum := by
  have size : (cells ins).length = (ins.map fun t => (support t).length).sum := by
    simp only [cells,List.length_flatMap,List.length_map]
    conv => rhs; rw [←List.zipIdx_map_fst 0 ins,List.map_map]
    rfl
  rw [size]
  clear size
  induction ins with
  | nil => exact Nat.le_refl _
  | cons t ins ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    cases t with
    | inl => exact Nat.le_refl _
    | inr => rw [support,Std.TreeSet.length_toList]; exact Std.TreeSet.size_ofList_le

theorem mem_cells {i k : Nat} :
    (i,k) ∈ cells ins ↔ ∃ t, ins[i]? = some t ∧ k ∈ support t := by
  simp [cells,List.mk_mem_zipIdx_iff_getElem?]

private theorem supported (origin : value t full = some key) : key ∈ support t := by
  cases t with
  | inl k => cases origin; simp [support]
  | inr e =>
    obtain ⟨i,_,read⟩ := Option.bind_eq_some_iff.mp origin
    simp [support,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.mem_of_getElem? read]

private theorem pick_read {cs : List (Nat × Nat)} {p : Nat × Nat} (mem : p ∈ cs) :
    cs[cs.idxOf p]? = some p := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem)]
  exact congrArg some (eq_of_beq (List.findIdx_getElem (p:=(· == p))
    (w:=List.idxOf_lt_length_of_mem mem)))

private theorem read_links {i k z : Nat}
    (hit : ins[j]? = some t) (origin : value t full = some key) (site : full[row]? = some j)
    (loc : full[slot]? = some z) (read : (cells ins)[z]? = some (i,k)) :
    (∀ l ∈ links row slot ins (cells ins), l.Agrees full) ↔ (i,k) = (j,key) := by
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [links,List.forall_mem_cons]
  have first : Link.Agrees ⟨slot,(cells ins).map (some ∘ Prod.fst),⟨row,List.range ins.length⟩⟩
      full ↔ j = i := by
    simp [Link.Agrees,loc,read,Endpoint.lookup,site,List.getElem?_range bound]
  rw [first]
  constructor
  · rintro ⟨rfl,remaining⟩
    cases t with
    | inl x =>
      obtain ⟨a,p,mem⟩ := mem_cells.mp (List.mem_of_getElem? read)
      cases Option.some.inj (p.symm.trans hit)
      cases origin
      simp [support] at mem
      rw [mem]
    | inr e =>
      have agree := remaining _ (List.mem_filterMap.mpr
        ⟨(.inr e,j),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩)
      change e.lookup full = some key at origin
      simp [Link.Agrees,loc,read,origin,-Option.map_eq_some_iff] at agree
      rw [agree]
  · rintro eq
    cases eq
    refine ⟨rfl,?_⟩
    intro l h
    obtain ⟨⟨x,i⟩,m,eq⟩ := List.mem_filterMap.mp h
    cases x with
    | inl => contradiction
    | inr e =>
      cases eq
      by_cases active : i = j
      · subst i
        cases Option.some.inj (hit.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp m))
        change e.lookup full = some key at origin
        simp [Link.Agrees,loc,read,origin,-Option.map_eq_some_iff]
      · simp [Link.Agrees,loc,read,active,-Option.map_eq_some_iff]

-- Once the original choice and its actual key are known, the cell
-- is forced in both directions. No unselected input needs a lookup.
theorem cell_exact (hit : ins[j]? = some t) (origin : value t full = some key)
    (site : full[row]? = some j) :
    let cs := cells ins
    let pick := cs.idxOf (j,key)
    cs[pick]? = some (j,key) ∧ ∀ z, full[slot]? = some z → z < cs.length →
      ((∀ l ∈ links row slot ins cs, l.Agrees full) ↔ z = pick) := by
  have picked := pick_read (mem_cells.mpr ⟨t,hit,supported origin⟩)
  refine ⟨picked,?_⟩
  intro z loc bound
  obtain ⟨⟨i,k⟩,read⟩ : ∃ p, (cells ins)[z]? = some p :=
    ⟨_,List.getElem?_eq_getElem bound⟩
  rw [read_links hit origin site loc read]
  constructor
  · intro eq
    rw [eq] at read
    have nd := cells_nodup ins
    exact Option.some.inj ((ChoiceTape.rank nd read).symm.trans (ChoiceTape.rank nd picked))
  · rintro rfl
    exact Option.some.inj (read.symm.trans picked)

-- Equal keys in different source alternatives retain different cells.
#guard cells [.inl 7,.inr ⟨0,[7,7,6]⟩,.inr ⟨1,[7,9]⟩,.inl 7] ==
  [(0,7),(1,6),(1,7),(2,7),(2,9),(3,7)]

#print axioms cells_nodup
#print axioms cells_bound
#print axioms mem_cells
#print axioms cell_exact
end No.ChoiceRelation.Relay
