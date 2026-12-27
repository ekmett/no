import PermutationShared
import PermutationExact

/- Validate the component map in both directions. Every original row
   occurs at its own index exactly once, and every comparison has equal
   endpoint labels in the common coordinate system. -/
namespace No.PermutationRelation.Shared
set_option autoImplicit false

variable {α : Type} {rs : List (Row α)} {ts : List Observation}
  {parts : List (Part α)} {part : Part α} {i k : Nat} {c : Aligned α}

structure Coordinates (rs : List (Row α)) (ts : List Observation)
    (parts : List (Part α)) : Prop where
  fits : Fits rs ts
  supported : ∀ part ∈ parts, part ≠ [] ∧ ∀ m ∈ part,
    rs[m.1]? = some m.2.row ∧ m.2.Fits (width part)
  addresses : (entries parts).map Prod.fst = List.range rs.length
  agrees : aligned (table parts) ts
  coherent : ∀ js, Valid rs ts js → ∀ part ∈ parts, ∃ xs : List Nat,
    xs.Perm (List.range xs.length) ∧ ∀ m ∈ part, js[m.1]? = some (m.2.inputs xs)

theorem compacted [DecidableEq α] {t : Tape} (hit : compact rs ts = some t) :
    ∃ parts p, Coordinates rs ts parts ∧
      Ordinal.build (parts.map columns) = some p ∧
      t = adapter rs ts parts (table parts) p := by
  simp [compact,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨pre,a,_,_,_,support,_,addresses,agrees,p,built,rfl⟩ := hit
  refine ⟨a.parts,p,⟨(preflight_iff.mp pre).2.2.2.2.2,?_,addresses,agrees,a.coherent⟩,built,rfl⟩
  intro part mem
  have ok := support part mem
  simp [supported,member,List.all_eq_true] at ok
  refine ⟨ok.1.1,?_⟩
  intro m present
  obtain ⟨⟨⟨⟨same,len⟩,count⟩,pin⟩,perm⟩ := ok.2 m.1 m.2 present
  exact ⟨same,perm,len,count,by cases h : m.2.row.pin <;> simp [h] at pin ⊢; exact pin⟩

theorem Coordinates.length (h : Coordinates rs ts parts) :
    (table parts).length = rs.length := by
  have len := congrArg List.length h.addresses
  simpa [table] using len

theorem Coordinates.index (h : Coordinates rs ts parts) :
    (table parts)[i]? = some (k,c) ↔
      ∃ part, parts[k]? = some part ∧ (i,c) ∈ part := by
  have address {j : Nat} {m} (pos : (entries parts)[j]? = some m) : m.1 = j := by
    have lt : j < rs.length := by
      rw [← h.length,table,List.length_map]
      exact (List.getElem?_eq_some_iff.mp pos).choose
    simpa [pos,List.getElem?_range lt] using congrArg (fun l => l[j]?) h.addresses
  have indexed : (table parts)[i]? = some (k,c) ↔ (i,k,c) ∈ entries parts := by
    constructor
    · intro hit
      rw [table,List.getElem?_map] at hit
      obtain ⟨⟨j,k,c⟩,pos,eq⟩ := Option.map_eq_some_iff.mp hit
      have idx : j = i := address pos
      cases eq; subst j; exact List.mem_of_getElem? pos
    · intro mem
      obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp mem
      have idx : i = j := address pos
      subst i; simp [table,pos]
  rw [indexed,entries,List.mem_mergeSort]
  simp [List.mem_flatMap,List.mem_map,List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨part,_,hit,_,_,mem,rfl,rfl,rfl⟩
    exact ⟨part,hit,mem⟩
  · rintro ⟨part,hit,mem⟩
    exact ⟨part,k,hit,i,c,mem,rfl,rfl,rfl⟩

theorem Coordinates.known (h : Coordinates rs ts parts)
    (entry : (table parts)[i]? = some (k,c)) : rs[i]? = some c.row := by
  obtain ⟨part,atPart,mem⟩ := h.index.mp entry
  exact ((h.supported part (List.mem_of_getElem? atPart)).2 _ mem).1

theorem Coordinates.fit (h : Coordinates rs ts parts) (mem : part ∈ parts) :
    ∀ c ∈ part.map Prod.snd, c.Fits (width part) := by
  intro c hit
  obtain ⟨m,here,rfl⟩ := List.mem_map.mp hit
  exact ((h.supported part mem).2 _ here).2

#print axioms compacted
#print axioms Coordinates.index
end No.PermutationRelation.Shared
