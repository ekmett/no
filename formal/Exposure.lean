import Std

/- Terminal observations on a common integer grid. A path of width w
   at depth b occupies w * 2^(depth-b) cells at any finer depth.
   The schedule may deliver paths in any order. A deferred interval
   has no terminal entry, while a completed failure has answer none. -/
namespace No.Exposure

structure Path (α : Type) where
  lo : Nat
  hi : Nat
  answer : Option α
  deriving DecidableEq, Repr

variable {α : Type}

def Path.width (p : Path α) := p.hi - p.lo

def owns (i : Nat) (p : Path α) := decide (p.lo ≤ i ∧ i < p.hi)

private def walk : Nat → List (Path α) → Option Nat
  | lo,[] => some lo
  | lo,x::xs => if x.lo = lo ∧ lo < x.hi then walk x.hi xs else none

private def ordered (xs : List (Path α)) :=
  xs.mergeSort (fun x y => decide (x.lo ≤ y.lo))

-- Test the endpoints themselves. A repeated completion and a hole
-- may have balancing widths, even though neither is legal.
def closed (depth : Nat) (xs : List (Path α)) :=
  walk 0 (ordered xs) == some (2^depth)

variable {lo hi depth : Nat} {xs ys : List (Path α)} {e : Path α}

private theorem scanned (ok : walk lo xs = some hi) :
    lo ≤ hi ∧ (∀ p ∈ xs, lo ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ hi) ∧
      xs.Pairwise (fun x y => x.lo < y.lo) ∧ lo + (xs.map Path.width).sum = hi := by
  induction xs generalizing lo with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    next check =>
      obtain ⟨endPt,bounds,sorted,total⟩ := ih ok
      refine ⟨by omega,List.forall_mem_cons.mpr ⟨by omega,?_⟩,
        List.pairwise_cons.mpr ⟨?_,sorted⟩,?_⟩
      · intro p mem
        have := bounds p mem
        omega
      · intro p mem
        have := bounds p mem
        omega
      · simp only [List.map_cons,List.sum_cons,Path.width]
        omega

private theorem arranged : (ordered xs).Perm xs := List.mergeSort_perm ..

private theorem by_start : (ordered xs).Pairwise (fun x y => x.lo ≤ y.lo) := by
  unfold ordered
  refine (List.sorted_mergeSort (le:=fun x y : Path α => decide (x.lo ≤ y.lo))
    ?_ ?_ xs).imp (fun h => of_decide_eq_true h)
  · simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans
  · simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => Nat.le_total ..

private theorem sorted (ok : walk lo ys = some hi) (perm : xs.Perm ys) :
    ordered xs = ys := by
  have lt := (scanned ok).2.2.1
  have unique : (ys.map Path.lo).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact lt.imp (fun h => Nat.ne_of_lt h)
  have moved := arranged.trans perm
  have ne := (moved.map Path.lo).symm.nodup unique
  rw [List.Nodup,List.pairwise_map] at ne
  apply List.Perm.eq_of_sorted (le:=fun x y => x.lo < y.lo) _ _ lt moved
  · intro a b _ _ _ _; omega
  · exact (by_start.and ne).imp (fun ⟨h,neq⟩ => Nat.lt_of_le_of_ne h neq)

theorem permuted (ok : closed depth xs) (changed : ys.Perm xs) : closed depth ys := by
  have done := beq_iff_eq.mp ok
  rw [closed,sorted done (changed.trans arranged.symm)]
  exact beq_iff_eq.mpr done

theorem distinct (ok : closed depth xs) : (xs.map Path.lo).Nodup := by
  have sorted := (scanned (beq_iff_eq.mp ok)).2.2.1
  apply (arranged.map Path.lo).nodup
  rw [List.Nodup,List.pairwise_map]
  exact sorted.imp (fun h => Nat.ne_of_lt h)

theorem bounds (ok : closed depth xs) (mem : e ∈ xs) :
    e.lo < e.hi ∧ e.hi ≤ 2^depth :=
  ((scanned (beq_iff_eq.mp ok)).2.1 e (arranged.mem_iff.mpr mem)).2

private theorem at_cell (ok : walk lo xs = some hi) (i : Nat) :
    (xs.filter (owns i)).length = if lo ≤ i ∧ i < hi then 1 else 0 := by
  induction xs generalizing lo with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    next h =>
      have bound := (scanned ok).1
      rw [List.filter_cons]
      split <;> simp only [List.length_cons,ih ok]
      all_goals simp only [owns,decide_eq_true_eq] at *; split <;> split <;> omega

theorem coverage (ok : closed depth xs) (i) :
    (xs.filter (owns i)).length = if i < 2^depth then 1 else 0 := by
  rw [← (arranged.filter (owns i)).length_eq]
  simpa only [Nat.zero_le,true_and] using at_cell (beq_iff_eq.mp ok) i

-- A proof may recur on many disjoint paths. A particular cell
-- nevertheless identifies exactly one terminal occurrence.
theorem receipt (ok : closed depth xs) (mem : e ∈ xs) {i}
    (inside : owns i e) : xs.filter (owns i) = [e] := by
  have lt := Nat.lt_of_lt_of_le (of_decide_eq_true inside).2 (bounds ok mem).2
  have size := coverage ok i
  rw [if_pos lt] at size
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp size
  have present := List.mem_filter.mpr (And.intro mem inside)
  rw [eq,List.mem_singleton] at present
  rw [eq,present]

def count (pick : Option α → Bool) (xs : List (Path α)) :=
  xs.countP fun p => pick p.answer

def mass (pick : Option α → Bool) (xs : List (Path α)) :=
  (xs.map fun p => if pick p.answer then p.width else 0).sum

theorem totals (ok : closed depth xs) : mass (fun _ => true) xs = 2^depth := by
  have sum := (scanned (beq_iff_eq.mp ok)).2.2.2
  simpa [mass, (arranged.map Path.width).sum_nat] using sum

-- A prefix may omit arbitrarily many intervals in the middle. A
-- disjoint delivery stays in bounds and never counts an address twice.
private def fits : Nat → Nat → List (Path α) → Bool
  | lo,hi,[] => decide (lo ≤ hi)
  | lo,hi,p::ps => decide (lo ≤ p.lo ∧ p.lo < p.hi) && fits p.hi hi ps

def disjoint (depth : Nat) (xs : List (Path α)) :=
  fits 0 (2^depth) (ordered xs)

private theorem admitted (done : walk lo xs = some hi) : fits lo hi xs := by
  induction xs generalizing lo with
  | nil => cases done; simp [fits]
  | cons p ps ih =>
    rw [walk] at done
    split at done <;> try contradiction
    next h => simp [fits,h.2,ih done,h.1]

theorem disjoint_of_closed (done : closed depth xs) : disjoint depth xs :=
  admitted (beq_iff_eq.mp done)

private theorem filled (ok : fits lo hi xs) :
    lo + (xs.map Path.width).sum ≤ hi ∧
      (lo + (xs.map Path.width).sum = hi ↔ walk lo xs = some hi) := by
  induction xs generalizing lo with
  | nil => simpa [fits,walk] using ok
  | cons p ps ih =>
    obtain ⟨bound,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨left,right⟩ : lo ≤ p.lo ∧ p.lo < p.hi := of_decide_eq_true bound
    obtain ⟨le,iff⟩ := ih tail
    simp only [List.map_cons,List.sum_cons,Path.width,walk]
    by_cases start : p.lo = lo
    · rw [if_pos ⟨start,by omega⟩,←iff]; omega
    · rw [if_neg (by simp [start])]; simp; omega

theorem balance (ok : disjoint depth xs) :
    mass (fun _ => true) xs ≤ 2^depth ∧
      (mass (fun _ => true) xs = 2^depth ↔ closed depth xs = true) := by
  have exact := filled (xs:=ordered xs) (lo:=0) (hi:=2^depth) ok
  simpa [mass,closed,(arranged.map Path.width).sum_nat] using exact

#print axioms disjoint_of_closed
#print axioms balance

-- The persistent frontier tests the union. Charged mass counts every
-- occurrence. The two tests together also rule out overlapping paths.
def Covers (depth : Nat) (xs : List (Path α)) :=
  ∀ i, i < 2^depth → ∃ p ∈ xs, owns i p

private theorem consumed (sorted : xs.Pairwise (fun x y => x.lo ≤ y.lo))
    (fit : ∀ x ∈ xs, x.lo < x.hi ∧ x.hi ≤ hi)
    (cover : ∀ i, lo ≤ i → i < hi → ∃ x ∈ xs, owns i x)
    (le : lo ≤ hi) :
    hi ≤ lo + (xs.map Path.width).sum ∧
      (lo + (xs.map Path.width).sum = hi → walk lo xs = some hi) := by
  induction xs generalizing lo with
  | nil =>
    have eq : lo = hi := by
      by_cases endPt : lo = hi
      · exact endPt
      · obtain ⟨p,h,_⟩ := cover lo (by omega) (by omega)
        contradiction
    simp [eq,walk]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨⟨pos,bound⟩,range⟩ := List.forall_mem_cons.mp fit
    simp only [List.map_cons,List.sum_cons,Path.width]
    by_cases endPt : lo = hi
    · constructor <;> intros <;> omega
    have start : x.lo ≤ lo := by
      obtain ⟨p,h,cell⟩ := cover lo (by omega) (by omega)
      have left := (of_decide_eq_true cell).1
      rcases List.mem_cons.mp h with rfl | mem
      · exact left
      · exact Nat.le_trans (first p mem) left
    have more : ∀ i, max lo x.hi ≤ i → i < hi → ∃ p ∈ xs, owns i p := by
      intro i ge lt
      obtain ⟨p,h,cell⟩ := cover i (by omega) lt
      rcases List.mem_cons.mp h with rfl | mem
      · have := (of_decide_eq_true cell).2
        omega
      · exact ⟨p,mem,cell⟩
    obtain ⟨lower,exact⟩ := ih tail range more (by omega)
    refine ⟨by omega,?_⟩
    intro paid
    have origin : x.lo = lo := by omega
    rw [walk,if_pos ⟨origin,by omega⟩]
    rw [Nat.max_eq_right (by omega : lo ≤ x.hi)] at exact
    exact exact (by omega)

theorem covered_iff (fit : ∀ x ∈ xs, x.lo < x.hi ∧ x.hi ≤ 2^depth) :
    closed depth xs = true ↔ Covers depth xs ∧ mass (fun _ => true) xs = 2^depth := by
  constructor
  · intro ok
    refine ⟨?_,totals ok⟩
    intro i bound
    have one := coverage ok i
    rw [if_pos bound] at one
    obtain ⟨p,h⟩ := List.length_eq_one_iff.mp one
    exact ⟨p,List.mem_filter.mp (by rw [h];simp)⟩
  · rintro ⟨cover,paid⟩
    apply beq_iff_eq.mpr
    refine (consumed by_start (fun x h => fit x (arranged.mem_iff.mp h)) ?_ (Nat.zero_le _)).2 ?_
    · intro i _ bound
      obtain ⟨x,mem,own⟩ := cover i bound
      exact ⟨x,arranged.mem_iff.mpr mem,own⟩
    · simpa [mass,(arranged.map Path.width).sum_nat] using paid

#print axioms covered_iff

theorem reordered (changed : ys.Perm xs) (pick : Option α → Bool) :
    count pick ys = count pick xs ∧ mass pick ys = mass pick xs :=
  ⟨changed.countP_eq _,(changed.map _).sum_nat⟩

theorem partition (pick : Option α → Bool) (xs : List (Path α)) :
    count pick xs + count (fun x => !pick x) xs = xs.length ∧
    mass pick xs + mass (fun x => !pick x) xs = mass (fun _ => true) xs := by
  unfold count mass
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : pick x.answer <;> simp [h] at * <;> omega

-- Refinement preserves the payload and the exact width. Only the
-- number of occurrences of the selected outcome can change.
def split (p : Path α) (i : Nat) := [{p with hi := i},{p with lo := i}]

private theorem walk_split {prior tail : List (Path α)} {i}
    (lt : e.lo < i) (gt : i < e.hi)
    (done : walk lo (prior ++ e::tail) = some hi) :
    walk lo (prior ++ split e i ++ tail) = some hi := by
  induction prior generalizing lo with
  | nil =>
    simp only [List.nil_append,walk] at done
    split at done <;> try contradiction
    next h => simp [split,walk,h.1,gt,done,show lo < i by omega]
  | cons a prior ih =>
    simp only [List.cons_append,walk] at done ⊢
    split at done <;> try contradiction
    next h => rw [if_pos h]; exact ih done

variable {left right : List (Path α)} {cut : Nat}

theorem refined (ok : closed depth (left ++ e::right)) (l : e.lo < cut) (r : cut < e.hi) :
    closed depth (left ++ split e cut ++ right) := by
  have mem : e ∈ ordered (left ++ e::right) := arranged.mem_iff.mpr (by simp)
  obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp mem
  have walk := beq_iff_eq.mp ok
  have rearranged := arranged (xs:=left ++ e::right)
  rw [eq] at walk rearranged
  have rest := (List.perm_middle.symm.trans (rearranged.trans List.perm_middle)).cons_inv
  have take (xs ys : List (Path α)) :
      (xs ++ split e cut ++ ys).Perm (split e cut ++ (xs ++ ys)) := by
    rw [←List.append_assoc (split e cut)]
    exact List.perm_append_comm.append_right ys
  have same := (take left right).trans ((rest.symm.append_left _).trans (take a b).symm)
  rw [closed,sorted (walk_split l r walk) same]
  exact beq_iff_eq.mpr (walk_split l r walk)

theorem split_totals (l : e.lo < cut) (r : cut < e.hi) (pick : Option α → Bool) :
    let before := left ++ e::right
    let after := left ++ split e cut ++ right
    count pick after = count pick before + (if pick e.answer then 1 else 0) ∧
      mass pick after = mass pick before := by
  cases h : pick e.answer <;> simp [count,mass,split,h,Path.width,List.sum_append_nat] <;> omega

-- A finite counting specification only. Validation sorts the interval
-- endpoints and never materializes this grid.
def cells (p : Path α) := List.range' p.lo p.width

theorem mem_cells {i} : i ∈ cells e ↔ owns i e := by
  rw [cells,List.mem_range'_1,owns,decide_eq_true_eq,Path.width]
  omega

private theorem tiled (ok : walk lo xs = some hi) :
    xs.flatMap cells = List.range' lo (hi-lo) := by
  induction xs generalizing lo with
  | nil => cases ok; simp
  | cons p ps ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    next flags =>
      have inside := (scanned ok).1
      have left : lo + (p.hi - lo) = p.hi := by omega
      have both : p.hi - lo + (hi - p.hi) = hi - lo := by omega
      rw [List.flatMap_cons,ih ok,cells,Path.width,flags.1]
      simpa only [left,both] using
        List.range'_append_1 (s:=lo) (m:=p.hi-lo) (n:=hi-p.hi)

def available (depth : Nat) (spent : List (Path α)) :=
  (List.range (2^depth)).filter fun i => !(spent.any (owns i))

variable {spent rest : List (Path α)}

theorem frontier (ok : closed depth (spent ++ rest)) :
    (available depth spent).Perm (rest.flatMap cells) := by
  have packed : (List.range (2^depth)).Perm (spent.flatMap cells ++ rest.flatMap cells) := by
    have same := (arranged (xs:=spent ++ rest)).flatMap_right cells
    rw [tiled (beq_iff_eq.mp ok),List.flatMap_append,Nat.sub_zero,←List.range_eq_range'] at same
    exact same
  have apart := (List.nodup_append.mp (packed.nodup List.nodup_range)).2.2
  let keep := fun i => !(spent.any (owns i))
  have gone : (spent.flatMap cells).filter keep = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hit
    obtain ⟨mem,kept⟩ := List.mem_filter.mp hit
    obtain ⟨p,paid,inside⟩ := List.mem_flatMap.mp mem
    have claimed := List.any_eq_true.mpr ⟨p,paid,mem_cells.mp inside⟩
    simp [keep,claimed] at kept
  have live : (rest.flatMap cells).filter keep = rest.flatMap cells := by
    apply List.filter_eq_self.mpr
    intro i mem
    cases h : spent.any (owns i) with
    | false => simp [keep,h]
    | true =>
      obtain ⟨p,paid,inside⟩ := List.any_eq_true.mp h
      exact False.elim (apart i (List.mem_flatMap.mpr ⟨p,paid,mem_cells.mpr inside⟩) i mem rfl)
  simpa only [List.filter_append,gone,live,List.nil_append] using packed.filter keep

-- Under a uniform live cell, the next path has precisely its width
-- in tickets out of the current balance. Deleting that interval leaves
-- every other occurrence live, including a duplicate proof.
theorem remove (ok : closed depth (spent ++ e::rest)) :
    let before := available depth spent
    let after := available depth (spent ++ [e])
    (before.filter (fun i => owns i e)).length = e.width ∧
      before.length = e.width + after.length ∧
      ∀ p ∈ rest, ∀ i ∈ cells p, i ∈ after := by
  intro before after
  have initial := frontier ok
  rw [List.flatMap_cons] at initial
  have tail : after.Perm (rest.flatMap cells) :=
    frontier (by simpa only [List.append_assoc,List.singleton_append] using ok)
  have apart := (List.nodup_append.mp (initial.nodup (List.nodup_range.filter _))).2.2
  have own : (cells e).filter (fun i => owns i e) = cells e :=
    List.filter_eq_self.mpr fun _ h => mem_cells.mp h
  have alone : (rest.flatMap cells).filter (fun i => owns i e) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hit
    obtain ⟨mem,here⟩ := List.mem_filter.mp hit
    exact apart i (mem_cells.mpr here) i mem rfl
  refine ⟨?_,?_,fun p present i inside =>
    tail.mem_iff.mpr (List.mem_flatMap.mpr ⟨p,present,inside⟩)⟩
  · rw [(initial.filter _).length_eq,List.filter_append,own,alone]
    simp [cells]
  · rw [initial.length_eq,List.length_append,tail.length_eq]
    simp [cells]

-- Unpaid progress never establishes complete coverage.
theorem outstanding (ok : closed depth (spent ++ e::rest)) :
    closed depth (spent ++ rest) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have lost := coverage bad e.lo
  have full := coverage ok e.lo
  have ownsStart : owns e.lo e := by
    simp [owns,(bounds ok (e:=e) (by simp)).1]
  simp only [List.filter_append,List.filter_cons,if_pos ownsStart,List.length_append,
    List.length_cons] at full lost
  omega

-- Counting the cells of any observable (a proof, an original
-- assignment, a displayed key or failure) gives its live mass.
def receives (pick : Option α → Bool) (paths : List (Path α)) (i : Nat) :=
  paths.any fun p => owns i p && pick p.answer

theorem live_mass (ok : closed depth (spent ++ rest)) (pick : Option α → Bool) :
    ((available depth spent).filter (receives pick rest)).length = mass pick rest := by
  rw [((frontier ok).filter _).length_eq,List.filter_flatMap,List.length_flatMap,mass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hit
  have same (i) (mem : i ∈ cells p) : receives pick rest i = pick p.answer := by
    have own := mem_cells.mp mem
    apply Bool.eq_iff_iff.mpr
    rw [receives,List.any_eq_true]
    constructor
    · rintro ⟨q,seen,found⟩
      obtain ⟨cell,keep⟩ := Bool.and_eq_true_iff.mp found
      have one := receipt ok (List.mem_append_right _ hit) own
      have there := List.mem_filter.mpr ⟨List.mem_append_right spent seen,cell⟩
      rw [one,List.mem_singleton] at there
      exact there ▸ keep
    · intro keep
      exact ⟨p,hit,by simp [own,keep]⟩
  change ((cells p).filter (receives pick rest)).length = _
  rw [List.filter_congr (q:=fun _ => pick p.answer) same]
  cases chosen : pick p.answer <;> simp [cells]
  rw [List.filter_eq_self.mpr (by intros; rfl),List.length_range']

#print axioms live_mass
#print axioms distinct
#print axioms bounds
#print axioms permuted
#print axioms partition
#print axioms frontier
#print axioms remove
#print axioms outstanding
#print axioms coverage
#print axioms receipt
#print axioms totals
#print axioms reordered
#print axioms refined
#print axioms split_totals
-- Raising the common precision preserves the path itself. It changes
-- the number of grid cells represented by each endpoint and width.
def Path.scale (k : Nat) (p : Path α) : Path α :=
  ⟨p.lo * 2^k,p.hi * 2^k,p.answer⟩

theorem scale_width (k) (p : Path α) :
    (p.scale k).width = p.width * 2^k := (Nat.sub_mul ..).symm

private theorem scaled_walk (lo hi : Nat) (xs : List (Path α)) (k) :
    walk (lo * 2^k) (xs.map (Path.scale k)) = some (hi * 2^k) ↔ walk lo xs = some hi := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have same {a b : Nat} : a * 2^k = b * 2^k ↔ a = b :=
    ⟨Nat.mul_right_cancel pos,fun h => h ▸ rfl⟩
  induction xs generalizing lo with
  | nil => simp [walk,same]
  | cons x xs ih =>
    rw [List.map_cons,walk,walk]
    simp only [Path.scale,same,Nat.mul_lt_mul_right pos]
    split
    · exact ih _
    · simp

theorem scale_closed (d k) (xs : List (Path α)) :
    closed (d+k) (xs.map (Path.scale k)) = closed d xs := by
  have orderEq : ordered (xs.map (Path.scale k)) = (ordered xs).map (Path.scale k) := by
    symm
    apply List.map_mergeSort
    intro a _ b _
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    simp only [Path.scale,decide_eq_decide]
    exact ⟨Nat.mul_le_mul_right _,fun h => Nat.le_of_mul_le_mul_right h pos⟩
  apply Bool.eq_iff_iff.mpr
  simp only [closed,orderEq,beq_iff_eq,Nat.pow_add]
  simpa only [Nat.zero_mul] using scaled_walk 0 (2^d) (ordered xs) k

theorem scale_tally (pick : Option α → Bool) (xs : List (Path α)) (k) :
    count pick (xs.map (Path.scale k)) = count pick xs ∧
      mass pick (xs.map (Path.scale k)) = mass pick xs * 2^k := by
  induction xs with
  | nil => simp [count,mass]
  | cons p ps ih =>
    unfold count mass at ih ⊢
    have same : (p.scale k).answer = p.answer := rfl
    simp only [List.map_cons,List.sum_cons,List.countP_cons,same,scale_width,Nat.add_mul,
      ih.1,ih.2]
    cases pick p.answer <;> simp

#print axioms scale_closed
#print axioms scale_tally
end No.Exposure
