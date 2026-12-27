import ChoiceResolvedKeys

/- The auxiliary digit records a position in the vocabulary, never
   the numerical address of the resolved value. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open ChoiceTape (Within)

def slots (base : Nat) (rows : List Data) :=
  List.replicate rows.length (vocabulary base rows).length

def rank (base : Nat) (rows : List Data) (ks : List Nat) :=
  let entries := vocabulary base rows
  ks.map entries.idxOf

def keys (base : Nat) (rows : List Data) (vs : List Nat) :=
  let entries := (vocabulary base rows).toArray
  vs.map fun k => entries[k]?.getD 0

variable {base : Nat} {rows : List Data} {ks js vs : List Nat}

private theorem index {xs : List Nat} {k i : Nat} (nd : xs.Nodup) :
    xs[i]? = some k ↔ k ∈ xs ∧ xs.idxOf k = i := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases eq : x = k
    · subst x
      cases i with
      | zero => simp
      | succ i =>
        have miss : xs[i]? ≠ some k := fun h => fresh (List.mem_of_getElem? h)
        simp [miss]
    · cases i <;> simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,eq,Ne.symm eq,ih rest]

private theorem uniform {n w : Nat} :
    Within (List.replicate n w) vs ↔ vs.length = n ∧ ∀ j ∈ vs, j < w := by
  induction n generalizing vs with
  | zero =>
    cases vs with
    | nil => exact iff_of_true .nil (by simp)
    | cons => constructor <;> intro h <;> cases h <;> contradiction
  | succ n ih =>
    rw [List.replicate_succ]
    cases vs with
    | nil => constructor <;> intro h <;> cases h <;> contradiction
    | cons j vs =>
      simp only [List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      constructor
      · intro ok
        cases ok with
        | cons lt tail => exact ⟨(ih.mp tail).1,lt,(ih.mp tail).2⟩
      · exact fun h => .cons h.2.1 (ih.mpr ⟨h.1,h.2.2⟩)

theorem encode (prior : Earlier base rows) (ok : Within (widths rows) js)
    (spec : Values base rows js ks) :
    Within (slots base rows) (rank base rows ks) ∧ keys base rows (rank base rows ks) = ks := by
  have mem := support prior ok spec
  constructor
  · rw [slots,uniform]
    simp only [rank,List.length_map,List.forall_mem_map]
    exact ⟨spec.1,fun _ h => List.idxOf_lt_length_of_mem (mem h)⟩
  · simp only [keys,rank,List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id ks)
    intro k h
    have hit := (index (distinct base rows)).mpr ⟨mem h,rfl⟩
    simp [hit]

theorem lookup {i j : Nat} (ok : Within (slots base rows) vs) (hit : vs[i]? = some j) :
    ∃ k, (vocabulary base rows)[j]? = some k ∧ (keys base rows vs)[i]? = some k := by
  have bound := (uniform.mp ok).2 j (List.mem_of_getElem? hit)
  have read := List.getElem?_eq_getElem bound
  exact ⟨_,read,by simp [keys,hit,read]⟩

theorem decode (ok : Within (slots base rows) vs) :
    rank base rows (keys base rows vs) = vs ∧ (keys base rows vs).length = rows.length := by
  refine ⟨?_,by simpa [keys] using (uniform.mp ok).1⟩
  apply List.ext_getElem?
  intro i
  cases h : vs[i]? with
  | none => simp [rank,keys,h]
  | some j =>
    obtain ⟨k,read,atKey⟩ := lookup ok h
    simp [rank,atKey,((index (distinct base rows)).mp read).2]

#print axioms encode
#print axioms decode
#print axioms lookup
end No.ChoiceRelation.Resolved
