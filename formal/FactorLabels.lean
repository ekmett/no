import Std

/- Component labels use original argument positions and factor ports.
   Signed predicates and natural tape gates supply different port lists
   to the same algorithm. -/
namespace No.Separator.Incidence
variable {i j : Nat}

-- Reverse links keep original occurrence order. Repeated ports,
-- including aliases after projection, register a rule only once.
def subscribers (ports : α → List Nat) (fs : List α) (i : Nat) :=
  (List.range fs.length).filter fun k => fs[k]?.any fun f => decide (i ∈ ports f)

theorem mem_subscribers {ports : α → List Nat} {fs : List α} {k : Nat} :
    k ∈ subscribers ports fs i ↔ ∃ f, fs[k]? = some f ∧ i ∈ ports f := by
  simp only [subscribers,List.mem_filter,List.mem_range]
  cases eq : fs[k]? with
  | none => simp
  | some g =>
    have lt := (List.getElem?_eq_some_iff.mp eq).choose
    simp [lt]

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


-- One path step crosses one original factor. The callers supply its
-- active occurrences and the condition on an isolated vertex.
inductive Reach (live : Nat → Prop) (ports : α → List Nat) (fs : List α) :
    Nat → Nat → Prop where
  | stay {i} : live i → Reach live ports fs i i
  | hop {f i j} : f ∈ fs → i ∈ ports f → j ∈ ports f → Reach live ports fs i j
  | trans {i k j} : Reach live ports fs i k → Reach live ports fs k j → Reach live ports fs i j

section
variable {live : Nat → Prop} {ports : α → List Nat} {fs gs : List α} {width : Nat}

theorem Reach.extend (link : Reach live ports fs i j) (more : fs ⊆ gs) :
    Reach live ports gs i j := by
  induction link with
  | stay h => exact .stay h
  | hop h a b => exact .hop (more h) a b
  | trans _ _ a b => exact .trans a b

theorem Reach.equal (link : Reach live ports fs i j)
    (inside : ∀ {i}, live i → i < width)
    (allowed : ∀ {f i}, f ∈ fs → i ∈ ports f → live i) :
    lookup (classes width ports fs) i = lookup (classes width ports fs) j := by
  induction link with
  | stay => rfl
  | hop h a b => exact together h a b (inside (allowed h a)) (inside (allowed h b))
  | trans _ _ l r => exact l.trans r

theorem classes_iff (inside : ∀ {i}, live i → i < width)
    (allowed : ∀ {f i}, f ∈ fs → i ∈ ports f → live i) (x : live i) (y : live j) :
    lookup (classes width ports fs) i = lookup (classes width ports fs) j ↔
      Reach live ports fs i j := by
  refine ⟨?_,fun link => link.equal inside allowed⟩
  induction fs generalizing i j with
  | nil =>
    simp [classes,lookup,inside x,inside y]
    rintro rfl
    exact .stay x
  | cons f fs ih =>
    rw [classes_cons f fs (inside x) (inside y)]
    have more : fs ⊆ f::fs := fun _ h => List.mem_cons_of_mem _ h
    have tail : ∀ {g i}, g ∈ fs → i ∈ ports g → live i := fun h a => allowed (more h) a
    rintro (same | ⟨left,right⟩)
    · exact (ih tail x y same).extend more
    obtain ⟨a,la,eq⟩ := List.mem_map.mp left
    obtain ⟨b,lb,eq'⟩ := List.mem_map.mp right
    exact ((ih tail x (allowed List.mem_cons_self la) eq.symm).extend more).trans
      ((Reach.hop List.mem_cons_self la lb).trans
        ((ih tail (allowed List.mem_cons_self lb) y eq').extend more))

-- Appending a test on at most one position cannot merge classes,
-- even when that position already appears in many earlier factors.
theorem classes_unary (fs : List α) (f : α) (small : (ports f).length ≤ 1) :
    classes width ports (fs ++ [f]) = classes width ports fs := by
  have single (a : Array Nat) : relabel a (ports f) = a := by
    cases h : ports f with
    | nil => rfl
    | cons x xs =>
      simp [h] at small
      simp [relabel,small]
  simp [classes,List.foldr_append,single]
end

#print axioms classes_iff
#print axioms classes_unary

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
