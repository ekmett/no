import ObservationHorizon

/- Synchronous typed steps keep the entire tuple in one carrier.
   Count positions inside each block, even if blocks overlap or repeat. -/
namespace No.ObservationHorizon
set_option autoImplicit false

def sortSize (blocks : List (List Nat)) (p k : Nat) :=
  (blocks.map fun b => b.length^p * falling b.length k).sum

-- Only the proof needs the tuples. Planning uses the sum above.
def sortPool (blocks : List (List Nat)) (p k : Nat) : List (List Nat) :=
  blocks.flatMap fun b => (pool b.length p k).map fun xs => xs.map fun i => b[i]?.getD 0

theorem sortPool_size (blocks : List (List Nat)) (p k : Nat) :
    (sortPool blocks p k).length = sortSize blocks p k := by
  simp [sortPool,sortSize,List.length_flatMap,pool_size]

private theorem at_position {b : List Nat} {x : Nat} (h : x ∈ b) :
    b[b.idxOf x]?.getD 0 = x := by
  induction b with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : y = x
    · simp [eq]
    have tail := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
    simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,ih tail]

theorem sortPool_member {blocks : List (List Nat)} {p k : Nat} {xs b : List Nat}
    (hit : b ∈ blocks) (len : xs.length = p+k) (inside : xs ⊆ b)
    (nd : (xs.drop p).Nodup) : xs ∈ sortPool blocks p k := by
  have back : (xs.map b.idxOf).map (fun i => b[i]?.getD 0) = xs := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) fun _ h => at_position (inside h)).trans (List.map_id xs)
  refine List.mem_flatMap.mpr ⟨b,hit,List.mem_map.mpr ⟨xs.map b.idxOf,
    Admissible.member ⟨by simpa using len,?_,?_⟩,back⟩⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.idxOf_lt_length_iff.mpr (inside hx)
  · apply List.Pairwise.of_map (fun i => b[i]?.getD 0) (S:=(· ≠ ·))
      (fun x y ne (eq : x = y) => ne (by rw [eq]))
    rw [List.map_drop,back]
    exact nd

theorem sortSize_singleton (b : List Nat) (p k : Nat) :
    sortSize [b] p k = b.length^p * falling b.length k := by
  simp [sortSize]

theorem sortSize_one (blocks : List (List Nat)) :
    sortSize blocks 0 1 = (blocks.map List.length).sum := by
  simp [sortSize,falling]

-- Assign each carrier a consecutive range, retaining empty blocks.
private def blocksFrom (i : Nat) : List Nat → List (List Nat)
  | [] => []
  | n :: ns => List.range' i n :: blocksFrom (i+n) ns

def sortBlocks (widths : List Nat) := blocksFrom 0 widths

theorem sortBlocks_sizes (widths : List Nat) :
    (sortBlocks widths).map List.length = widths := by
  unfold sortBlocks
  generalize 0 = i
  induction widths generalizing i with
  | nil => rfl
  | cons n ns ih => simp [blocksFrom,ih]

theorem mem_sortBlocks {widths : List Nat} {i : Nat} :
    (∃ b ∈ sortBlocks widths, i ∈ b) ↔ i < widths.sum := by
  have aux (start : Nat) : (∃ b ∈ blocksFrom start widths, i ∈ b) ↔
      start ≤ i ∧ i < start + widths.sum := by
    induction widths generalizing start with
    | nil => simp [blocksFrom]
    | cons n ns ih =>
      rw [blocksFrom,List.sum_cons]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,List.mem_range'_1,ih]
      omega
  simpa [sortBlocks] using aux 0

#print axioms sortPool_size
#print axioms sortPool_member
#print axioms sortSize_singleton
#print axioms sortSize_one
#print axioms sortBlocks_sizes
#print axioms mem_sortBlocks
end No.ObservationHorizon
