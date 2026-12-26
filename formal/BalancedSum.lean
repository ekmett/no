import PermutationTape

/- Balanced sums of natural words. The root equation names a supplied
   target. All other internal nodes occupy consecutive scratch cells
   in left-to-right postorder. Leaves keep their original addresses. -/
namespace No.BalancedSum
set_option autoImplicit false

private inductive Tree where
  | leaf (x : Nat)
  | join (l r : Tree)

private def tree (xs : List Nat) (pos : 0 < xs.length) : Tree :=
  match xs with
  | [x] => .leaf x
  | x::y::ys =>
    let row := x::y::ys
    let k := (row.length + 1) / 2
    .join (tree (row.take k) (by simp [row,k]; omega))
      (tree (row.drop k) (by simp [row,k]; omega))
termination_by xs.length
decreasing_by all_goals simp <;> omega

private def Tree.cells : Tree → Nat
  | .leaf _ => 0
  | .join l r => l.cells + r.cells + 1

private def Tree.out (aux : Nat) : Tree → Nat
  | .leaf x => x
  | .join l r => aux + (l.cells + r.cells)

private def Tree.emit (aux : Nat) : Tree → List Gate
  | .leaf _ => []
  | .join l r =>
    let next := aux + l.cells
    l.emit aux ++ r.emit next ++ [.add (l.out aux) (r.out next) (aux + (l.cells + r.cells))]

private def Tree.row (t aux : Nat) : Tree → List Gate
  | .leaf x => [.eq x t]
  | .join l r =>
    let next := aux + l.cells
    l.emit aux ++ r.emit next ++ [.add (l.out aux) (r.out next) t]

-- Even an empty row constrains its target. Over naturals t+t=t forces zero.
def equation (t aux : Nat) : List Nat → List Gate
  | [] => [.add t t t]
  | x::xs => (tree (x::xs) (by simp)).row t aux

private def Tree.total : Tree → Nat
  | .leaf x => x
  | .join l r => l.total + r.total

private def Tree.words : Tree → List Nat
  | .leaf _ => []
  | .join l r => l.words ++ r.words ++ [l.total + r.total]

private def Tree.scratch : Tree → List Nat
  | .leaf _ => []
  | .join l r => l.words ++ r.words

def sums : List Nat → List Nat
  | [] => []
  | x::xs => (tree (x::xs) (by simp)).scratch

private def Tree.leaves : Tree → List Nat
  | .leaf x => [x]
  | .join l r => l.leaves ++ r.leaves

private def Tree.rename (f : Nat → Nat) : Tree → Tree
  | .leaf x => .leaf (f x)
  | .join l r => .join (l.rename f) (r.rename f)

variable {xs : List Nat}

private theorem leaves_tree (pos : 0 < xs.length) : (tree xs pos).leaves = xs := by
  induction xs, pos using tree.induct with
  | case1 => rw [tree]; rfl
  | case2 x y ys p row k _ left right =>
    rw [tree,Tree.leaves,left,right,List.take_append_drop]

private theorem tree_congr {ys : List Nat} {p q} (eq : xs = ys) : tree xs p = tree ys q := by
  cases eq
  rfl

private theorem tree_map (pos : 0 < xs.length) (v : Values) :
    tree (xs.map v) (by simpa using pos) = (tree xs pos).rename v := by
  induction xs, pos using tree.induct with
  | case1 x p =>
    change tree [v x] (by simp) = (tree [x] p).rename v
    rw [tree,tree]; rfl
  | case2 x y ys p row k _ left right =>
    change tree (v x::v y::ys.map v) (by simp) = (tree row p).rename v
    rw [tree,tree,Tree.rename,← left,← right]
    congr 1
    · apply tree_congr
      simp [row,k,List.map_take]
    · apply tree_congr
      simp [row,k,List.map_drop]

private theorem Tree.length (a : Tree) : a.leaves.length = a.cells + 1 := by
  induction a with
  | leaf => rfl
  | join l r hl hr => simp [leaves,cells,hl,hr]; omega

private theorem Tree.sum (a : Tree) : a.total = a.leaves.sum := by
  induction a <;> simp_all [total,leaves,List.sum_append_nat]

private theorem Tree.words_length (a : Tree) : a.words.length = a.cells := by
  induction a <;> simp_all [words,cells,Nat.add_assoc]

private theorem Tree.scratch_length (a : Tree) : a.scratch.length = a.leaves.length - 2 := by
  cases a with
  | leaf => rfl
  | join l r => simp [scratch,words_length,Tree.length,cells]

theorem sums_length (xs : List Nat) : (sums xs).length = xs.length - 2 := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [sums,Tree.scratch_length,leaves_tree]

private theorem Tree.words_bound (a : Tree) : ∀ y ∈ a.words, y ≤ a.total := by
  induction a with
  | leaf => simp [words]
  | join l r hl hr =>
    simp only [words,total,List.forall_mem_append]
    exact ⟨⟨fun y h => Nat.le_trans (hl y h) (Nat.le_add_right ..),
      fun y h => Nat.le_trans (hr y h) (Nat.le_add_left ..)⟩,by simp⟩

private theorem Tree.scratch_bound (a : Tree) : ∀ y ∈ a.scratch, y ≤ a.leaves.sum := by
  rw [← Tree.sum]
  have keep : a.scratch ⊆ a.words := by
    cases a with
    | leaf => exact List.Subset.refl _
    | join => exact List.subset_append_left ..
  exact fun y h => a.words_bound y (keep h)

theorem sums_bound (xs : List Nat) : ∀ x ∈ sums xs, x ≤ xs.sum := by
  cases xs with
  | nil => simp [sums]
  | cons x xs =>
    rw [sums]
    have h := (tree (x::xs) (by simp)).scratch_bound
    rwa [leaves_tree] at h

private theorem Tree.emit_length (a : Tree) (aux : Nat) : (a.emit aux).length = a.cells := by
  induction a generalizing aux <;> simp_all [emit,cells,Nat.add_assoc]

private theorem Tree.row_length (a : Tree) (t aux : Nat) :
    (a.row t aux).length = max 1 (a.leaves.length - 1) := by
  cases a with
  | leaf => rfl
  | join => simp [row,emit_length,Tree.length,cells]; omega

theorem equation_length (t aux : Nat) (xs : List Nat) :
    (equation t aux xs).length = max 1 (xs.length - 1) := by
  cases xs with
  | nil => rfl
  | cons => rw [equation,Tree.row_length,leaves_tree]

private theorem Tree.rename_cells (a : Tree) (v : Values) : (a.rename v).cells = a.cells := by
  induction a <;> simp_all [rename,cells]

private theorem Tree.read (v : Values) (a : Tree) (aux : Nat)
    (stored : Compare.Stores v aux (a.rename v).words) :
    v (a.out aux) = (a.rename v).total := by
  cases a with
  | leaf => rfl
  | join l r =>
    have last := ((Compare.stores_append ..).mp stored).2
    simpa [out,rename,total,List.length_append,words_length,rename_cells,Compare.Stores] using last

private theorem Tree.emit_iff (v : Values) (a : Tree) (aux : Nat) :
    Accept (a.emit aux) v ↔ Compare.Stores v aux (a.rename v).words := by
  induction a generalizing aux with
  | leaf => simp [emit,Accept,rename,words,Compare.Stores]
  | join l r left right =>
    rw [emit,independent,independent,left,right,rename,words,Compare.stores_append,
      Compare.stores_append]
    simp only [List.length_append,words_length,rename_cells]
    apply and_congr_right
    rintro ⟨hl,hr⟩
    simp [Accept,Gate.holds,Tree.read v _ _ hl,Tree.read v _ _ hr,Compare.Stores,eq_comm]

private theorem Tree.row_iff (v : Values) (a : Tree) (t aux : Nat) :
    Accept (a.row t aux) v ↔ (a.rename v).total = v t ∧
      Compare.Stores v aux (a.rename v).scratch := by
  cases a with
  | leaf => simp [row,Accept,Gate.holds,rename,total,scratch,Compare.Stores]
  | join l r =>
    rw [row,independent,independent,emit_iff,emit_iff,rename,scratch,Compare.stores_append,
      words_length,rename_cells,and_comm]
    apply and_congr_left
    rintro ⟨hl,hr⟩
    simp [Accept,Gate.holds,Tree.read v _ _ hl,Tree.read v _ _ hr,total]

-- Exact natural equality and all intermediate cells are necessary
-- and sufficient, with no separation premise on the addresses.
theorem equation_iff (v : Values) (t aux : Nat) (xs : List Nat) :
    Accept (equation t aux xs) v ↔
      (xs.map v).sum = v t ∧ Compare.Stores v aux (sums (xs.map v)) := by
  cases xs with
  | nil => simp [equation,Accept,Gate.holds,sums,Compare.Stores,eq_comm]
  | cons x xs =>
    rw [equation,Tree.row_iff,← tree_map,Tree.sum,leaves_tree]
    rfl

-- Up to three leaves the left-biased split gives the original chain.
theorem small (t aux x : Nat) (xs : List Nat) (len : xs.length ≤ 2) :
    equation t aux (x::xs) = PermutationTape.chain t aux x xs ∧
      sums (x::xs) = PermutationTape.partials x xs := by
  cases xs with
  | nil =>
    simp [equation,sums,tree,Tree.row,Tree.scratch,PermutationTape.chain,PermutationTape.partials]
  | cons y ys =>
    cases ys with
    | nil => simp [equation,sums,tree,Tree.row,Tree.scratch,Tree.words,Tree.emit,Tree.out,
        PermutationTape.chain,PermutationTape.partials]
    | cons z zs =>
      have empty : zs = [] := by simpa using len
      subst zs
      simp [equation,sums,tree,Tree.row,Tree.scratch,Tree.words,Tree.emit,Tree.out,Tree.cells,Tree.total,
        PermutationTape.chain,PermutationTape.partials]

-- Counting the consumption of the root as well makes every auxiliary
-- address occur twice. The statement also counts repeated inputs.
private theorem Tree.count (a : Tree) (aux x : Nat) :
    ((a.emit aux).flatMap Gate.reads ++ [a.out aux]).count x =
      a.leaves.count x + 2 * (List.range' aux a.cells).count x := by
  induction a generalizing aux with
  | leaf => simp [emit,out,leaves,cells]
  | join l r left right =>
    specialize left aux
    specialize right (aux+l.cells)
    simp only [emit,Gate.reads,out,leaves,cells,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.range'_1_concat,← List.range'_append_1,
      List.count_append,List.count_cons,List.count_nil] at left right ⊢
    omega

private theorem Tree.reads (a : Tree) (t aux : Nat) :
    let range := List.range' aux (a.leaves.length - 2)
    ((a.row t aux).flatMap Gate.reads).Perm (a.leaves ++ range ++ range ++ [t]) := by
  apply List.perm_iff_count.mpr
  intro x
  cases a with
  | leaf => simp [row,Gate.reads,leaves]
  | join l r =>
    have left := l.count aux x
    have right := r.count (aux+l.cells) x
    have width : (l.join r).leaves.length - 2 = l.cells + r.cells := by
      simp [Tree.length,cells]
    rw [width]
    simp only [row,Gate.reads,leaves,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,← List.range'_append_1,List.count_append,List.count_cons,List.count_nil]
      at left right ⊢
    omega

theorem reads_perm (t aux : Nat) (xs : List Nat) (ne : xs ≠ []) :
    ((equation t aux xs).flatMap Gate.reads).Perm
      (xs ++ List.range' aux (xs.length-2) ++ List.range' aux (xs.length-2) ++ [t]) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have h := (tree (x::xs) (by simp)).reads t aux
    dsimp only at h
    rw [leaves_tree] at h
    exact h

theorem inside {lo hi t aux : Nat} {xs : List Nat}
    (target : lo ≤ t ∧ t < hi) (room : lo ≤ aux ∧ aux + (xs.length-2) ≤ hi)
    (args : ∀ i ∈ xs, lo ≤ i ∧ i < hi) :
    ∀ g ∈ equation t aux xs, ∀ i ∈ g.reads, lo ≤ i ∧ i < hi := by
  by_cases ne : xs = []
  · simp [ne,equation,Gate.reads,target]
  intro g edge i hit
  have present := (reads_perm t aux xs ne).subset (List.mem_flatMap.mpr ⟨g,edge,hit⟩)
  simp only [List.mem_append,List.mem_singleton,List.mem_range',Nat.one_mul] at present
  rcases present with ((arg | scratch) | scratch) | rfl
  · exact args i arg
  · omega
  · omega
  · exact target

private def Tree.depth : Tree → Nat
  | .leaf _ => 0
  | .join l r => max l.depth r.depth + 1

-- Count successive binary reductions. A singleton equality and the
-- empty row's zero constraint each use one gate and no reductions.
def depth : List Nat → Nat
  | [] => 0
  | x::xs => (tree (x::xs) (by simp)).depth

private theorem depth_tree (pos : 0 < xs.length) (h : Nat) :
    (tree xs pos).depth ≤ h ↔ xs.length ≤ 2^h := by
  induction xs, pos using tree.induct generalizing h with
  | case1 =>
    rw [tree,Tree.depth]
    exact iff_of_true (Nat.zero_le _) (Nat.two_pow_pos _)
  | case2 x y ys p row k _ left right =>
    rw [tree,Tree.depth]
    cases h with
    | zero => simp
    | succ h =>
      rw [Nat.succ_le_succ_iff,Nat.max_le,left,right,Nat.pow_succ]
      simp only [row,k,List.length_drop,List.length_take,List.length_cons]
      omega

theorem depth_le_iff (xs : List Nat) (h : Nat) : depth xs ≤ h ↔ xs.length ≤ 2^h := by
  cases xs with
  | nil => simp [depth]
  | cons => rw [depth,depth_tree]

-- A branch writes exactly the half-open interval [lo,hi). The output
-- of a leaf is its existing address. A join writes the final cell.
inductive Branch : Nat → Nat → Nat → List Nat → Nat → List Gate → Prop where
  | leaf (lo x) : Branch lo lo x [x] 0 []
  | join {lo mid z x y l r a b gs hs} :
      Branch lo mid x l a gs → Branch mid z y r b hs →
      Branch lo (z+1) z (l++r) (max a b + 1) (gs ++ hs ++ [.add x y z])

-- The last addition writes the externally supplied destination.
inductive Row (t aux : Nat) : Nat → List Nat → Nat → List Gate → Prop where
  | empty : Row t aux aux [] 0 [.add t t t]
  | single (x) : Row t aux aux [x] 0 [.eq x t]
  | join {mid hi x y l r a b gs hs} :
      Branch aux mid x l a gs → Branch mid hi y r b hs →
      Row t aux hi (l++r) (max a b + 1) (gs ++ hs ++ [.add x y t])

private theorem Tree.branch (a : Tree) (lo : Nat) :
    Branch lo (lo+a.cells) (a.out lo) a.leaves a.depth (a.emit lo) := by
  induction a generalizing lo with
  | leaf x => exact .leaf lo x
  | join l r left right =>
    simpa only [out,leaves,depth,emit,cells,Nat.add_assoc] using
      Branch.join (left lo) (right (lo+l.cells))

private theorem Tree.layout (a : Tree) (t aux : Nat) :
    Row t aux (aux+(a.leaves.length-2)) a.leaves a.depth (a.row t aux) := by
  cases a with
  | leaf x => exact .single x
  | join l r =>
    have len : (l.join r).leaves.length - 2 = l.cells + r.cells := by
      simp [Tree.length,cells]
    rw [len,← Nat.add_assoc]
    exact .join (l.branch aux) (r.branch (aux+l.cells))

theorem layout (t aux : Nat) (xs : List Nat) :
    Row t aux (aux+(xs.length-2)) xs (depth xs) (equation t aux xs) := by
  cases xs with
  | nil => exact .empty
  | cons x xs =>
    have h := (tree (x::xs) (by simp)).layout t aux
    rw [leaves_tree] at h
    exact h

#print axioms layout

-- A repeated input is counted twice. The two child totals occupy the
-- last cells of their respective subtrees, including for an odd width.
#guard Id.run do
  let row := [1,1,2,3,4]
  let p : Record.Plan := ⟨16,[some 27,some 2,some 5,some 7,some 11,none,none,none],
    equation 0 5 row⟩
  let words := sums [2,2,5,7,11]
  return depth row == 3 && words == [4,9,18] && Record.check p words &&
    !(Record.check p [4,9,16]) && !(Record.check p [4,8,19])

#print axioms equation_iff
#print axioms sums_length
#print axioms sums_bound
#print axioms equation_length
#print axioms reads_perm
#print axioms inside
#print axioms small
#print axioms depth_le_iff
end No.BalancedSum
