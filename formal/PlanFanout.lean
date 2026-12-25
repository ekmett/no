import PlanUniform

/- A row may have different numbers of completions under different
   prefixes. Give each candidate a contiguous interval in source order.
   A query can skip that whole interval using just the child's count. -/
namespace No.Pattern.Fanout
open Uniform (Allowed)

variable {α : Type}

private inductive Tree (α : Type) where
  | done
  | empty
  | last (n : Nat) (fits : α → Bool) (row : List α)
  | branch (n : Nat) (x : α) (child rest : Tree α)

private def Tree.count : Tree α → Nat
  | .done => 1
  | .empty => 0
  | .last n .. | .branch n .. => n

private def Tree.select : Tree α → Nat → List α
  | .done, _ | .empty, _ => []
  | .last _ fits row, i => (row.filter fits)[i]?.toList
  | .branch _ x child rest, i =>
    if i < child.count then x :: child.select i else rest.select (i - child.count)

-- Carry the start of the current interval while skipping siblings.
private def Tree.rank [DecidableEq α] : Tree α → List α → Nat → Option Nat
  | .done, [], base => some base
  | .last _ fits row, [x], base => ((row.filter fits).idxOf? x).map (base + ·)
  | .branch _ x child rest, y::ys, base =>
    if y = x then child.rank ys base else rest.rank (y::ys) (base + child.count)
  | _, _, _ => none

private def branches (next : α → Tree α) (roots : List α) : Tree α :=
  roots.foldr (fun x rest =>
    let child := next x
    .branch (child.count + rest.count) x child rest) .empty

variable (ok : α → α → Bool)

-- The prefix is stored newest first so siblings share its tail.
-- At the last row only cache the count. One lookup filters one row.
private def build (xs : List α) : List (List α) → Tree α
  | [] => .done
  | [r] =>
    let fits := fun y => xs.all (ok · y)
    .last (r.countP fits) fits r
  | r::s::rs =>
    branches (fun x => build (x::xs) (s::rs)) (r.filter fun y => xs.all (ok · y))

structure Table (rows : List (List α)) where
  private tree : Tree α
  private checked : tree = build ok [] rows

def prepare (rows : List (List α)) : Table ok rows := ⟨build ok [] rows,rfl⟩

variable {ok} {rows : List (List α)}

instance : Subsingleton (Table ok rows) where
  allEq
    | ⟨_,rfl⟩, ⟨_,rfl⟩ => rfl

instance : DecidableEq (Table ok rows) := fun _ _ => isTrue (Subsingleton.elim _ _)

def Table.count (t : Table ok rows) := t.tree.count
def Table.select (t : Table ok rows) (i : Nat) := t.tree.select i
def Table.rank [DecidableEq α] (t : Table ok rows) (ys : List α) := t.tree.rank ys 0

variable [DecidableEq α]

private structure Exact (t : Tree α) (P : List α → Prop) : Prop where
  run : ∀ i base, i < t.count → P (t.select i) ∧ t.rank (t.select i) base = some (base + i)
  complete : ∀ ys, P ys → ∃ i, i < t.count ∧ t.select i = ys
  sound : ∀ ys base, (t.rank ys base).isSome → P ys

private def starts (roots : List α) (P : α → List α → Prop) : List α → Prop
  | [] => False
  | x::xs => x ∈ roots ∧ P x xs

private theorem branch_exact (next : α → Tree α) (roots : List α) (P : α → List α → Prop)
    (nd : roots.Nodup) (good : ∀ x, Exact (next x) (P x)) :
    Exact (branches next roots) (starts roots P) := by
  induction roots with
  | nil =>
    constructor
    · simp [branches,Tree.count]
    · intro ys
      cases ys <;> simp [starts]
    · intro ys
      cases ys <;> simp [branches,Tree.rank]
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have rest := ih tail
    let a := next x
    let b := branches next xs
    change Exact (.branch (a.count + b.count) x a b) _
    constructor
    · intro i base hi
      change i < a.count + b.count at hi
      by_cases h : i < a.count
      · obtain ⟨p,back⟩ := (good x).run i base h
        simp [Tree.select,h,starts,Tree.rank,a,p,back]
      · obtain ⟨p,back⟩ := rest.run (i - a.count) (base + a.count) (by change _ < b.count; omega)
        change starts xs P (b.select _) at p
        change b.rank (b.select _) _ = _ at back
        cases eq : b.select (i - a.count) with
        | nil => simp [eq,starts] at p
        | cons y ys =>
          rw [eq] at back p
          obtain ⟨hit,q⟩ := p
          have diff : y ≠ x := by rintro rfl; contradiction
          simp [Tree.select,h,eq,starts,hit,q,Tree.rank,diff,back,
            Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_lt h)]
    · intro ys p
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨hit,q⟩ := p
        rcases List.mem_cons.mp hit with rfl | mem
        · obtain ⟨i,hi,eq⟩ := (good y).complete ys q
          refine ⟨i,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),?_⟩
          simp [Tree.select,a,hi,eq]
        · obtain ⟨i,hi,eq⟩ := rest.complete (y::ys) ⟨mem,q⟩
          refine ⟨a.count + i,Nat.add_lt_add_left hi _,?_⟩
          simp [Tree.select,b,eq,Nat.not_lt_of_ge (Nat.le_add_right a.count i)]
    · intro ys base hit
      cases ys with
      | nil => contradiction
      | cons y ys =>
        by_cases h : y = x
        · subst y
          simp [Tree.rank] at hit
          exact ⟨List.mem_cons_self,(good x).sound ys _ hit⟩
        · simp [Tree.rank,h] at hit
          obtain ⟨mem,p⟩ := rest.sound (y::ys) _ hit
          exact ⟨List.mem_cons_of_mem _ mem,p⟩

private abbrev Fits (ok : α → α → Bool) (xs : List α) (rs : List (List α)) (ys : List α) :=
  Allowed ok rs ys ∧ ∀ a ∈ xs, ∀ b ∈ ys, ok a b = true

private theorem last_exact (xs r : List α) (nd : r.Nodup) :
    Exact (build ok xs [r]) (Fits ok xs [r]) := by
  let fits := fun y => xs.all (ok · y)
  let live := r.filter fits
  have one (x) : Fits ok xs [r] [x] ↔ x ∈ live := by
    simp [Fits,Allowed,live,fits,List.all_eq_true]
  rw [build,List.countP_eq_length_filter]
  change Exact (.last live.length fits r) _
  constructor
  · intro i base hi
    change i < live.length at hi
    have hit := List.getElem?_eq_getElem hi
    simp only [Tree.select,show r.filter fits = live from rfl,hit]
    exact ⟨(one _).mpr (List.getElem_mem hi),by
      simp [Tree.rank,ChoiceTape.rank (nd.filter _) hit,live,fits]⟩
  · intro ys h
    cases ys with
    | nil => simp [Fits,Allowed] at h
    | cons y ys =>
      cases ys with
      | cons => simp [Fits,Allowed] at h
      | nil =>
        obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp ((one y).mp h)
        refine ⟨i,(List.getElem?_eq_some_iff.mp hit).choose,?_⟩
        change live[i]?.toList = [y]
        rw [hit]
        rfl
  · intro ys base h
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [Tree.rank,Option.isSome_map,List.isSome_idxOf?] at h
        exact (one y).mpr h
      | cons => contradiction

private theorem exact_build (xs : List α) (nd : ∀ r ∈ rows, r.Nodup) :
    Exact (build ok xs rows) (Fits ok xs rows) := by
  induction rows generalizing xs with
  | nil =>
    constructor
    · intro i base hi
      simp [build,Tree.count] at hi
      simp [build,Tree.select,Tree.rank,hi,Fits,Allowed]
    · intro ys p
      exact ⟨0,Nat.zero_lt_one,(List.length_eq_zero_iff.mp p.1.1.symm).symm⟩
    · intro ys base h
      cases ys <;> simp_all [build,Tree.rank,Fits,Allowed]
  | cons r rs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp nd
    cases rs with
    | nil => exact last_exact xs r first
    | cons s rs =>
      have step : Fits ok xs (r::s::rs) =
          starts (r.filter fun y => xs.all (ok · y)) (fun y => Fits ok (y::xs) (s::rs)) := by
        funext ys
        cases ys <;> simp [starts,Fits,Allowed,List.pairwise_cons,List.all_eq_true,
          forall_and,and_assoc,and_comm,and_left_comm]
      rw [step,build]
      exact branch_exact _ _ _ (first.filter _) (fun x => ih (x::xs) tail)

private theorem exact_table (t : Table ok rows) (nd : ∀ r ∈ rows, r.Nodup) :
    Exact t.tree (Allowed ok rows) := by
  have base : Fits ok [] rows = Allowed ok rows := by funext ys; simp [Fits]
  rw [t.checked,← base]
  exact exact_build [] nd

theorem run (t : Table ok rows) (nd : ∀ r ∈ rows, r.Nodup) {i} (lt : i < t.count) :
    Allowed ok rows (t.select i) ∧ t.rank (t.select i) = some i := by
  simpa [Table.select,Table.rank] using (exact_table t nd).run i 0 lt

theorem complete (t : Table ok rows) (nd : ∀ r ∈ rows, r.Nodup) {ys}
    (h : Allowed ok rows ys) : ∃ i, i < t.count ∧ t.select i = ys :=
  (exact_table t nd).complete ys h

theorem rankable (t : Table ok rows) (nd : ∀ r ∈ rows, r.Nodup) {ys} :
    (t.rank ys).isSome ↔ Allowed ok rows ys := by
  refine ⟨(exact_table t nd).sound ys 0,?_⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := complete t nd h
  exact Option.isSome_iff_exists.mpr ⟨_,(run t nd hi).2⟩

#print axioms run
#print axioms rankable
#print axioms complete

-- The dead first branch and unequal remaining widths must preserve source order.
#guard Id.run do
  let lt := fun a b : Nat => decide (a < b)
  let t := prepare lt [[8,3,1],[4,2],[6,5,3]]
  return t.count == 7 && t.select 0 == [3,4,6] && t.select 1 == [3,4,5] &&
    t.select 2 == [1,4,6] && t.rank [1,2,3] == some 6 &&
    (List.range t.count).all (fun i => t.rank (t.select i) == some i) &&
    t.rank [1,4,3] == none && t.rank [8,4,6] == none && t.rank [1,2] == none

#guard Id.run do
  let different := fun a b : Nat => a != b
  let t := prepare different []
  return t.count == 1 && t.rank [] == some 0 && t.rank [0] == none &&
    (prepare different [[1,2],[],[0]]).count == 0 &&
    (prepare different [[1],[2],[1]]).count == 0

end No.Pattern.Fanout
