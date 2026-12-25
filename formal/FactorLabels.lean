import Std

/- Component labels use original argument positions and factor ports.
   Signed predicates and natural tape gates supply different port lists
   to the same algorithm. -/
namespace No.Separator.Incidence
variable {i j : Nat}

-- This reference relabels the classes incident on a factor. The
-- implementation can discover the same relation by a stack walk.
private def identify (touch : List Nat) (i : Nat) :=
  if i ∈ touch then touch.headD 0 else i

private theorem identify_iff (xs : List Nat) (x y : Nat) :
    identify xs x = identify xs y ↔ x = y ∨ x ∈ xs ∧ y ∈ xs := by
  cases xs with
  | nil => simp [identify]
  | cons z zs =>
    have : z ∈ z::zs := List.mem_cons_self
    simp only [identify,List.headD_cons]
    grind

def lookup (a : Array Nat) (i : Nat) := a[i]?.getD i

-- A factor touching just one current class is the identity, even
-- when several ports or repeated occurrences gave that same label.
private def relabel (a : Array Nat) : List Nat → Array Nat
  | [] => a
  | x::xs =>
    let leader := lookup a x
    let others := xs.map (lookup a)
    if others.all (· == leader) then a
    else a.map fun i => if i ∈ others then leader else i

private theorem relabel_eq (a : Array Nat) (xs : List Nat) :
    relabel a xs = a.map (identify (xs.map (lookup a))) := by
  have same (ys : List Nat) (stable : ∀ j ∈ ys, identify ys j = j) : a.map (identify ys) = a := by
    have identity : identify ys = id := by
      funext i
      by_cases h : i ∈ ys
      · exact stable i h
      · simp [identify,h]
    rw [identity,Array.map_id]
  match xs with
  | [] => exact (same [] (by simp)).symm
  | x::ys =>
    rw [relabel,List.map_cons]
    split
    · next yes =>
      symm
      apply same
      intro j present
      simp only [identify,if_pos present,List.headD_cons]
      rcases List.mem_cons.mp present with rfl | mem
      · rfl
      · exact (beq_iff_eq.mp (List.all_eq_true.mp yes j mem)).symm
    · congr 1
      funext i
      simp only [identify,List.headD_cons,List.mem_cons]
      split <;> split <;> grind

def classes (width : Nat) (ports : α → List Nat) (factors : List α) : Array Nat :=
  factors.foldr (fun f a => relabel a (ports f)) (Array.range width)

def arrayClasses (width : Nat) (ports : α → List Nat) (factors : Array α) : Array Nat :=
  factors.foldr (fun f a => relabel a (ports f)) (Array.range width)

theorem arrayClasses_eq (width : Nat) (ports : α → List Nat) (factors : Array α) :
    arrayClasses width ports factors = classes width ports factors.toList := by
  rw [arrayClasses,classes,Array.foldr_toList]

private theorem size {width : Nat} {ports : α → List Nat} (factors : List α) :
    (classes width ports factors).size = width := by
  induction factors with
  | nil => simp [classes]
  | cons _ _ ih => simpa only [classes,List.foldr_cons,relabel_eq,Array.size_map] using ih

private theorem update {width : Nat} {ports : α → List Nat}
    (f : α) (gs : List α) (bound : i < width) :
    lookup (classes width ports (f::gs)) i =
      identify ((ports f).map (lookup (classes width ports gs))) (lookup (classes width ports gs) i) := by
  have h : i < (classes width ports gs).size := by rw [size]; exact bound
  change lookup (relabel (classes width ports gs) (ports f)) i = _
  rw [relabel_eq]
  simp [lookup,h]

theorem classes_cons {width : Nat} {ports : α → List Nat}
    (f : α) (fs : List α) (x : i < width) (y : j < width) :
    lookup (classes width ports (f::fs)) i = lookup (classes width ports (f::fs)) j ↔
      let prior := lookup (classes width ports fs)
      let touch := (ports f).map prior
      prior i = prior j ∨ prior i ∈ touch ∧ prior j ∈ touch := by
  rw [update f fs x,update f fs y,identify_iff]

theorem together {width : Nat} {ports : α → List Nat} {gs : List α} {g : α}
    (hit : g ∈ gs) (a : i ∈ ports g) (b : j ∈ ports g) (x : i < width) (y : j < width) :
    lookup (classes width ports gs) i = lookup (classes width ports gs) j := by
  induction gs with
  | nil => contradiction
  | cons f gs ih =>
    rw [classes_cons f gs x y]
    rcases List.mem_cons.mp hit with rfl | tail
    · exact .inr ⟨List.mem_map_of_mem a,List.mem_map_of_mem b⟩
    · exact .inl (ih tail)


def distinct : List Nat → List Nat
  | [] => []
  | x::xs =>
    let ys := distinct xs
    if x ∈ ys then ys else x::ys

theorem mem_distinct {xs : List Nat} : i ∈ distinct xs ↔ i ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [distinct,List.mem_cons]
    split <;> grind

theorem distinct_nodup (xs : List Nat) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

#print axioms arrayClasses_eq
#print axioms classes_cons
#print axioms together
end No.Separator.Incidence
