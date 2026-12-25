import Std

/- The proposal reserves 65535 for an absent wire. The first change
   allocates the slot map. Edits may arrive in any order, including
   omitted definitions encountered after all supplied words. -/
namespace No.TapeRevision

structure Index (α : Type) where
  slots : Array UInt16
  entries : Array α

namespace Index

private def absent : UInt16 := 65535

def slot (p : Index α) (i : Nat) := (p.slots[i]?.getD absent).toNat

def read (p : Index α) (i : Nat) := p.entries[p.slot i]?

def put (p : Index α) (width i : Nat) (x : α) : Index α :=
  let slots := if p.slots.isEmpty then Array.replicate width absent else p.slots
  ⟨slots.setIfInBounds i p.entries.size.toUInt16,p.entries.push x⟩

-- Newest edit first, so each recursive step is a push after its tail.
def build (width : Nat) : List (Nat × α) → Index α
  | [] => ⟨#[],#[]⟩
  | (i,x)::xs => (build width xs).put width i x

private theorem set_slot {p : Index α} {width i} (x : α)
    (shape : p.slots.isEmpty ∨ p.slots.size = width)
    (inside : i < width) (room : p.entries.size < 65535) :
    (p.put width i x).slots.size = width ∧
    ∀ j, (p.put width i x).slot j = if j = i then p.entries.size else p.slot j := by
  let a := if p.slots.isEmpty then Array.replicate width absent else p.slots
  have size : a.size = width := by
    unfold a
    split
    · simp
    · exact shape.resolve_left (by assumption)
  have old (j : Nat) : (a[j]?.getD absent).toNat = p.slot j := by
    unfold a slot
    split
    · rename_i h
      have empty : p.slots = #[] := by simpa using h
      simp [empty,Array.getElem?_replicate]
      split <;> rfl
    · rfl
  refine ⟨by simpa only [put,Array.size_setIfInBounds] using size,?_⟩
  intro j
  change (((a.setIfInBounds i p.entries.size.toUInt16)[j]?).getD absent).toNat = _
  have live : i < a.size := by omega
  by_cases same : j = i
  · subst j
    simp [live,Nat.toUInt16,Nat.mod_eq_of_lt
      (show p.entries.size < 65536 by omega)]
  · simp [same,Ne.symm same,old]

-- The listed wire IDs and the untouched IDs partition the plan.
theorem partition {width : Nat} {ids : List Nat} (inside : ∀ i ∈ ids, i < width)
    (unique : ids.Nodup) :
    (ids ++ (List.range width).filter fun i => !ids.contains i).Perm (List.range width) := by
  have nd : (List.range width).Nodup := List.nodup_range
  have rest : ((List.range width).filter fun i => !ids.contains i).Nodup := nd.filter (fun i => !ids.contains i)
  apply List.perm_iff_count.mpr
  intro i
  simp only [List.count_append,unique.count,rest.count,nd.count]
  by_cases h : i ∈ ids
  · simp [h,inside i h]
  · simp [h]

-- No valid slot can be confused with the sentinel or a later append.
private theorem layout {width : Nat} {xs : List (Nat × α)} (fits : width < 65535)
    (inside : ∀ i ∈ xs.map Prod.fst, i < width) (fresh : (xs.map Prod.fst).Nodup) :
    let p := build width xs
    (p.slots.isEmpty ∨ p.slots.size = width) ∧ p.entries.size = xs.length ∧
    (∀ i, (p.slot i = 65535 ∨ p.slot i < xs.length) ∧ p.read i = xs.lookup i) ∧
    ∀ k < p.entries.size, ∃ i, p.slot i = k := by
  induction xs with
  | nil => simp [build,slot,read,absent]
  | cons pair xs ih =>
    obtain ⟨i,x⟩ := pair
    have count : xs.length + 1 ≤ width := by
      have total := (partition inside fresh).length_eq
      simp only [List.length_append,List.length_map,List.length_cons,List.length_range] at total
      omega
    rw [List.map_cons,List.forall_mem_cons] at inside
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp fresh
    obtain ⟨shape,len,prior,dense⟩ := ih inside.2 tail
    let p := build width xs
    have hlen : p.entries.size = xs.length := len
    obtain ⟨size,atIx⟩ := set_slot (p:=p) x shape inside.1 (by omega)
    change (_ ∨ (p.put width i x).slots.size = _) ∧ (p.put width i x).entries.size = _ ∧ _
    have covers : ∀ k < (p.put width i x).entries.size, ∃ j, (p.put width i x).slot j = k := by
      intro k live
      change k < (p.entries.push x).size at live
      rw [Array.size_push] at live
      by_cases last : k = p.entries.size
      · exact ⟨i,by rw [atIx,if_pos rfl,last]⟩
      obtain ⟨j,addr⟩ := dense k (show k < p.entries.size by omega)
      have missing : xs.lookup i = none := by
        apply List.lookup_eq_none_iff.mpr
        intro e mem
        exact bne_iff_ne.mpr (fun eq => unused (List.mem_map.mpr ⟨e,mem,eq.symm⟩))
      have off : p.entries[p.slot i]? = none := (prior i).2.trans missing
      rw [Array.getElem?_eq_none_iff] at off
      have away : j ≠ i := by
        intro same
        subst j
        change p.slot i = k at addr
        omega
      exact ⟨j,by rw [atIx,if_neg away]; exact addr⟩
    refine ⟨.inr size,by simp [put,hlen],?_,covers⟩
    intro j
    change ((p.put width i x).slot j = _ ∨ (p.put width i x).slot j < _) ∧
      (p.put width i x).read j = _
    have old : (p.slot j = 65535 ∨ p.slot j < xs.length) ∧ p.read j = xs.lookup j := prior j
    rw [read,atIx,List.length_cons,List.lookup_cons]
    by_cases same : j = i
    · subst j
      simp [put]; omega
    · rw [if_neg same,beq_eq_false_iff_ne.mpr same]
      have prev : p.entries[p.slot j]? = xs.lookup j := old.2
      have ne : p.slot j ≠ p.entries.size := by omega
      simpa [put,Array.getElem?_push,ne] using And.intro
        (show p.slot j = 65535 ∨ p.slot j < xs.length + 1 by omega) prev

theorem read_build {width : Nat} {xs : List (Nat × α)} (fits : width < 65535)
    (inside : ∀ i ∈ xs.map Prod.fst, i < width) (fresh : (xs.map Prod.fst).Nodup)
    (i : Nat) : (build width xs).read i = xs.lookup i :=
  ((layout fits inside fresh).2.2.1 i).2

theorem absent_iff {width : Nat} {xs : List (Nat × α)} (fits : width < 65535)
    (inside : ∀ i ∈ xs.map Prod.fst, i < width) (fresh : (xs.map Prod.fst).Nodup)
    (i : Nat) :
    (build width xs).slot i = 65535 ↔ (build width xs).read i = none := by
  have cap := (partition inside fresh).length_eq
  simp only [List.length_append,List.length_map,List.length_range] at cap
  obtain ⟨_,len,h,_⟩ := layout fits inside fresh
  have bound := (h i).1
  rw [read,Array.getElem?_eq_none_iff]
  omega

-- Every physical entry of a well-formed index has a source address.
theorem dense {width : Nat} {xs : List (Nat × α)} (fits : width < 65535)
    (inside : ∀ i ∈ xs.map Prod.fst, i < width) (fresh : (xs.map Prod.fst).Nodup)
    {k : Nat} (live : k < (build width xs).entries.size) :
    ∃ i w, (build width xs).read i = some w ∧ (build width xs).slot i = k := by
  obtain ⟨i,addr⟩ := (layout fits inside fresh).2.2.2 k live
  exact ⟨i,_,by rw [read,addr]; exact Array.getElem?_eq_getElem live,addr⟩

-- Replacing the contents of existing entries leaves all prior addresses
-- unchanged. No relation between two independent slot orders is needed.
theorem remap {width : Nat} (xs : List (Nat × α)) (f : Nat → α → β) :
    let changed := xs.map fun (i,w) => (i,f i w)
    (build width changed).slots = (build width xs).slots ∧
    (build width changed).entries.size = (build width xs).entries.size := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons pair xs ih =>
    obtain ⟨i,a⟩ := pair
    simp only [List.map_cons,build,put,ih.1,ih.2]
    simp [ih.2]

#print axioms absent_iff
#print axioms remap
#print axioms read_build
end Index
end No.TapeRevision
