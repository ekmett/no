import PermutationCoordinates

/- Exact inverse on the original caller orders. The decoder checks
   no particular proposal. Equalities depend only on the transported
   addresses and the one root order used by both sides. -/
namespace No.PermutationRelation.Shared
set_option autoImplicit false
open Permutation

variable {α : Type} {rs : List (Row α)} {ts : List Observation}
  {parts : List (Part α)} {part : Part α} {i k : Nat} {c : Aligned α}
  {js xs : List (List Nat)}

private theorem allowed_rows : Allowed rs js ↔ js.length = rs.length ∧
    ∀ (i : Nat) (r : Row α), rs[i]? = some r → ∃ x, js[i]? = some x ∧ r.Allows x := by
  constructor
  · intro a
    induction a with
    | nil => simp
    | cons first _ ih =>
      refine ⟨congrArg Nat.succ ih.1,?_⟩
      intro i r atI
      cases i with
      | zero => cases atI; exact ⟨_,rfl,first⟩
      | succ i => exact ih.2 i r atI
  · induction rs generalizing js with
    | nil =>
      rintro ⟨len,_⟩
      cases List.length_eq_zero_iff.mp len
      exact .nil
    | cons r rs ih =>
      rintro ⟨len,each⟩
      cases js with
      | nil => contradiction
      | cons x js =>
        obtain ⟨_,first,valid⟩ := each 0 r rfl
        cases first
        exact .cons valid (ih ⟨Nat.succ.inj len,fun i _ h => each (i+1) _ h⟩)

namespace Coordinates

variable (h : Coordinates rs ts parts)
include h

private theorem entry {r : Row α} (atRow : rs[i]? = some r) :
    ∃ k c, (table parts)[i]? = some (k,c) ∧ c.row = r := by
  have inside : i < (table parts).length := by
    rw [h.length]; exact (List.getElem?_eq_some_iff.mp atRow).choose
  obtain ⟨⟨k,c⟩,hit⟩ := Option.isSome_iff_exists.mp (show ((table parts)[i]?).isSome by simp [inside])
  exact ⟨k,c,hit,Option.some.inj ((h.known hit).symm.trans atRow)⟩

-- Every feasible tuple has a unique shared order on each component.
private theorem component (ok : Valid rs ts js) (mem : part ∈ parts) :
    (columns part).Allows (recover js.toArray part) ∧
    ∀ m ∈ part, js[m.1]? = some (m.2.inputs (recover js.toArray part)) := by
  obtain ⟨xs,perm,reads⟩ := h.coherent js ok part mem
  obtain ⟨ne,typed⟩ := h.supported part mem
  have each (m) (inPart : m ∈ part) : m.2.row.Allows (m.2.inputs xs) := by
    obtain ⟨_,hit,legal⟩ := (allowed_rows.mp ok.1).2 _ _ (typed m inPart).1
    cases Option.some.inj (hit.symm.trans (reads m inPart))
    exact legal
  have head : xs.length = width part ∧ recover js.toArray part = xs := by
    cases part with
    | nil => contradiction
    | cons m rest =>
      have len := (each m List.mem_cons_self).1.1.length_eq
      have fit := (typed m List.mem_cons_self).2
      have same : xs.length = width (m::rest) := by
        simpa [Aligned.inputs] using len.trans fit.2.2.1
      refine ⟨same,?_⟩
      simp only [recover,List.getElem?_toArray,reads m List.mem_cons_self,Option.getD_some]
      exact Aligned.root_inputs fit (by rwa [← same])
  rw [head.2]
  refine ⟨(Aligned.joint_iff (h.fit mem)).mpr ⟨by rwa [← head.1],?_⟩,reads⟩
  intro c inPart
  obtain ⟨m,here,rfl⟩ := List.mem_map.mp inPart
  exact each m here

theorem packed (ok : Valid rs ts js) :
    Valid (parts.map columns) [] (pack parts js) ∧
    expand (table parts) (pack parts js) = js := by
  refine ⟨⟨allowed_rows.mpr ⟨by simp [pack],?_⟩,by simp⟩,?_⟩
  · intro k r hit
    rw [List.getElem?_map] at hit
    obtain ⟨part,atPart,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨_,by simp [pack,atPart],(h.component ok (List.mem_of_getElem? atPart)).1⟩
  · apply List.ext_getElem?; intro i
    cases row : (table parts)[i]? with
    | none =>
      have off : js.length ≤ i := by
        rwa [(allowed_rows.mp ok.1).1,← h.length,← List.getElem?_eq_none_iff]
      simp [expand,row,off]
    | some pair =>
      obtain ⟨k,c⟩ := pair
      obtain ⟨part,atPart,mem⟩ := h.index.mp row
      have eq := (h.component ok (List.mem_of_getElem? atPart)).2 _ mem
      simpa [expand,pack,row,atPart] using eq.symm

private theorem coordinate (ok : Valid (parts.map columns) [] xs)
    (atPart : parts[k]? = some part) :
    ∃ x, xs[k]? = some x ∧ Aligned.Solution (width part) (part.map Prod.snd) x := by
  obtain ⟨x,read,allowed⟩ := (allowed_rows.mp ok.1).2 k (columns part) (by simp [atPart])
  exact ⟨x,read,(Aligned.joint_iff (h.fit (List.mem_of_getElem? atPart))).mp allowed⟩

private theorem expanded (ok : Valid (parts.map columns) [] xs)
    (row : (table parts)[i]? = some (k,c)) :
    c.row.Allows (c.inputs (xs[k]?.getD [])) ∧
      (expand (table parts) xs)[i]? = some (c.inputs (xs[k]?.getD [])) := by
  obtain ⟨part,atPart,mem⟩ := h.index.mp row
  obtain ⟨x,read,sol⟩ := h.coordinate ok atPart
  simp only [expand,List.getElem?_map,row,Option.map_some,List.getElem?_toArray,read,Option.getD_some]
  exact ⟨sol.2 c (List.mem_map.mpr ⟨_,mem,rfl⟩),trivial⟩

private theorem endpoint (ok : Valid (parts.map columns) [] xs)
    {e : Endpoint} (fit : e.Fits rs) :
    ∃ js k, ∃ labels : List (Option Nat), (expand (table parts) xs)[e.row]? = some js ∧
      atRoot (table parts).toArray e = some (k,labels) ∧
      Permutation.addresses e.labels js = (xs[k]?.getD []).map (fun j => (labels[j]?).join) := by
  obtain ⟨_,hit,_⟩ := fit
  obtain ⟨k,c,row,_⟩ := h.entry hit
  obtain ⟨part,atPart,mem⟩ := h.index.mp row
  obtain ⟨x,read,sol⟩ := h.coordinate ok atPart
  refine ⟨_,k,Permutation.addresses e.labels c.slots,(h.expanded ok row).2,by simp [atRoot,row],?_⟩
  simp only [read,Option.getD_some,Permutation.addresses,Aligned.inputs,List.map_map,
    Function.comp_def,List.getElem?_toArray]
  refine List.map_congr_left fun j hj => ?_
  have inside : j < c.slots.length := by
    have same := ((h.supported part (List.mem_of_getElem? atPart)).2 _ mem).2.1.length_eq
    change c.slots.length = (List.range (width part)).length at same
    rw [same,List.length_range]
    exact List.mem_range.mp (sol.1.subset hj)
  simp [List.getElem?_eq_getElem inside]

theorem unpacked (ok : Valid (parts.map columns) [] xs) :
    Valid rs ts (expand (table parts) xs) ∧ pack parts (expand (table parts) xs) = xs := by
  refine ⟨⟨allowed_rows.mpr ⟨by simp [expand,h.length],?_⟩,?_⟩,?_⟩
  · intro i r atRow
    obtain ⟨k,c,entry,rfl⟩ := h.entry atRow
    exact ⟨_,(h.expanded ok entry).2,(h.expanded ok entry).1⟩
  · intro t mem
    obtain ⟨x,i,l,atX,rootX,xs⟩ := h.endpoint ok (h.fits t mem).1
    obtain ⟨y,j,r,atY,rootY,ys⟩ := h.endpoint ok (h.fits t mem).2
    have same := beq_iff_eq.mp (List.all_eq_true.mp h.agrees t mem)
    rw [rootX,rootY] at same
    cases same
    exact ⟨x,y,atX,atY,xs.trans ys.symm⟩
  · apply List.ext_getElem?; intro k
    cases loc : parts[k]? with
    | none =>
      have off : xs.length ≤ k := by
        rw [(allowed_rows.mp ok.1).1,List.length_map,← List.getElem?_eq_none_iff]
        exact loc
      simp [pack,loc,off]
    | some part =>
      have supported := h.supported part (List.mem_of_getElem? loc)
      obtain ⟨x,read,sol⟩ := h.coordinate ok loc
      cases part with
      | nil => exact False.elim (supported.1 rfl)
      | cons m rest =>
        have idx := h.index.mpr ⟨_,loc,show (m.1,m.2) ∈ m::rest from List.mem_cons_self⟩
        have readRow := (h.expanded ok idx).2
        simp only [pack,List.getElem?_map,loc,Option.map_some,recover,List.getElem?_toArray,
          readRow,read,Option.getD_some,Aligned.root_inputs (supported.2 m List.mem_cons_self).2 sol.1]

#print axioms packed
#print axioms unpacked
end Coordinates
end No.PermutationRelation.Shared
