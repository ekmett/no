import Std

/- Closed integer runs support rank and selection without traversing the
   gaps or expanding the integers between the two endpoints. -/
namespace No.RankedRuns

structure Span where
  low : Int
  high : Int
  deriving DecidableEq, Repr

def Span.has (s : Span) (x : Int) := s.low ≤ x ∧ x ≤ s.high

def Span.width (s : Span) : Nat := (s.high + 1 - s.low).toNat

private def scan (current : Span) (rev : List Span) : List Span → List Span
  | [] => (current :: rev).reverse
  | h :: hs =>
    if h.low ≤ current.high + 1 then scan ⟨current.low,max current.high h.high⟩ rev hs
    else scan h (current :: rev) hs

def merge (xs : List Span) : List Span :=
  match (xs.filter (fun s => decide (s.low ≤ s.high))).mergeSort
      (fun a b => decide (a.low ≤ b.low)) with
  | [] => []
  | s :: ss => scan s [] ss

-- Fold in traversal order. Sparse exclusions can leave many more
-- surviving runs than the interpreter can visit by right recursion.
def size (runs : List Span) := runs.foldl (fun n span => n + span.width) 0

private theorem size_sum (runs : List Span) : size runs = (runs.map Span.width).sum := by
  have aux (k : Nat) :
      runs.foldl (fun n span => n + span.width) k = k + (runs.map Span.width).sum := by
    induction runs generalizing k with
    | nil => rfl
    | cons s rs ih => simp [ih,Nat.add_assoc]
  simpa [size] using aux 0

def select : List Span → Nat → Option Int
  | [], _ => none
  | s :: ss, i =>
    if i < s.width then some (s.low + i)
    else select ss (i - s.width)

private def find (x : Int) (base : Nat) : List Span → Option Nat
  | [] => none
  | s :: ss =>
    if s.low ≤ x ∧ x ≤ s.high then some (base + (x - s.low).toNat)
    else find x (base + s.width) ss

def rank (runs : List Span) (x : Int) := find x 0 runs

-- A specification only. The executable operations above use run widths.
def Span.values (s : Span) := (List.range s.width).map fun (i : Nat) => s.low + i

def values (runs : List Span) := runs.flatMap Span.values

theorem length (runs : List Span) : (values runs).length = size runs := by
  simp [values,size_sum,List.length_flatMap,Span.values]

theorem select_eq (runs : List Span) (i : Nat) : select runs i = (values runs)[i]? := by
  induction runs generalizing i with
  | nil => simp [values,select]
  | cons s ss ih =>
    rw [select,values,List.flatMap_cons]
    have len : s.values.length = s.width := by simp [Span.values]
    split
    · rename_i hit
      rw [List.getElem?_append_left (by omega),Span.values,
        List.getElem?_map,List.getElem?_range hit]
      rfl
    · rw [List.getElem?_append_right (by omega),len,ih]
      rfl

theorem Span.mem (s : Span) (x : Int) : x ∈ s.values ↔ s.has x := by
  simp only [Span.values,List.mem_map,List.mem_range,Span.has,Span.width]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · exact fun h => ⟨(x - s.low).toNat,by omega,by omega⟩

theorem mem_values (runs : List Span) (x : Int) :
    x ∈ values runs ↔ ∃ s ∈ runs, s.has x := by
  simp only [values,List.mem_flatMap,Span.mem]

-- Normal runs are nonempty, and there is at least one missing integer
-- between any two of them, even when an endpoint is negative.
def Normal (runs : List Span) :=
  (∀ s ∈ runs, s.low ≤ s.high) ∧ runs.Pairwise (fun a b => a.high + 1 < b.low)

theorem Normal.sorted {runs : List Span} (ok : Normal runs) :
    (values runs).Pairwise (· < ·) := by
  rw [values,List.pairwise_flatMap]
  constructor
  · intro s _
    rw [Span.values,List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  · refine ok.2.imp ?_
    intro a b gap x hx y hy
    have ⟨_,l⟩ := (a.mem x).mp hx
    have ⟨r,_⟩ := (b.mem y).mp hy
    omega

private theorem scan_ok (s : Span) (rev xs : List Span)
    (full : s.low ≤ s.high) (valid : ∀ t ∈ xs, t.low ≤ t.high)
    (before : ∀ t ∈ xs, s.low ≤ t.low)
    (order : xs.Pairwise (fun a b => a.low ≤ b.low)) :
    ∃ rs, scan s rev xs = rev.reverse ++ rs ∧ Normal rs ∧
      (∀ t ∈ rs, s.low ≤ t.low) ∧
      ∀ x, x ∈ values rs ↔ s.has x ∨ x ∈ values xs := by
  induction xs generalizing s rev with
  | nil =>
    refine ⟨[s],?_⟩
    simp [scan,Normal,full,values,Span.mem]
  | cons h hs ih =>
    obtain ⟨nonempty,valid⟩ := List.forall_mem_cons.mp valid
    obtain ⟨le,remaining⟩ := List.forall_mem_cons.mp before
    obtain ⟨next,order⟩ := List.pairwise_cons.mp order
    rw [scan]
    split
    · obtain ⟨rs,eq,good,lower,hit⟩ := ih ⟨s.low,max s.high h.high⟩ rev
        (by dsimp; omega) valid remaining order
      refine ⟨rs,eq,good,lower,?_⟩
      intro x
      rw [hit]
      simp only [values,List.flatMap_cons,List.mem_append,Span.mem,Span.has]
      rw [← or_assoc]
      exact or_congr (by omega) Iff.rfl
    · obtain ⟨rs,eq,⟨bounds,separated⟩,lower,hit⟩ := ih h (s::rev) nonempty valid next order
      refine ⟨s::rs,by simp [eq],⟨List.forall_mem_cons.mpr ⟨full,bounds⟩,?_⟩,
        List.forall_mem_cons.mpr ⟨Int.le_refl _,?_⟩,?_⟩
      · exact List.pairwise_cons.mpr ⟨fun t ht => by have := lower t ht; omega,separated⟩
      · exact fun t ht => Int.le_trans le (lower t ht)
      · intro x
        simp only [values,List.flatMap_cons,List.mem_append,Span.mem] at hit ⊢
        rw [hit]

private theorem union (xs : List Span) :
    Normal (merge xs) ∧ ∀ x, x ∈ values (merge xs) ↔ x ∈ values xs := by
  let le := fun (a b : Span) => decide (a.low ≤ b.low)
  let clean := xs.filter fun s => decide (s.low ≤ s.high)
  have order : (clean.mergeSort le).Pairwise (fun a b => a.low ≤ b.low) := by
    have sorted := List.sorted_mergeSort (le:=le)
      (fun a b c => by simp [le]; omega) (fun a b => by simp [le]; omega) clean
    simpa [le] using sorted
  have valid : ∀ s ∈ clean.mergeSort le, s.low ≤ s.high := by
    simp [clean]
  have exactUnion (x : Int) : x ∈ values (clean.mergeSort le) ↔ x ∈ values xs := by
    simp only [mem_values,List.mem_mergeSort,clean,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun ⟨s,h,hit⟩ => ⟨s,h.1,hit⟩,
      fun ⟨s,h,hit⟩ => ⟨s,⟨h,Int.le_trans hit.1 hit.2⟩,hit⟩⟩
  unfold merge
  change Normal (match clean.mergeSort le with | [] => [] | s::ss => scan s [] ss) ∧ _
  generalize h : clean.mergeSort le = ss at order valid exactUnion ⊢
  cases ss with
  | nil => exact ⟨by simp [Normal],exactUnion⟩
  | cons s ss =>
    obtain ⟨full,ok⟩ := List.forall_mem_cons.mp valid
    obtain ⟨first,later⟩ := List.pairwise_cons.mp order
    obtain ⟨rs,eq,normal,_,hit⟩ := scan_ok s [] ss full ok first later
    simp only [List.reverse_nil,List.nil_append] at eq
    simp only [eq,normal,true_and]
    intro x
    rw [hit,←exactUnion]
    simp only [values,List.flatMap_cons,List.mem_append,Span.mem]

theorem normal (xs : List Span) : Normal (merge xs) := (union xs).1

theorem sorted (xs : List Span) : (values (merge xs)).Pairwise (· < ·) := (normal xs).sorted

theorem mem (xs : List Span) (x : Int) :
    x ∈ values (merge xs) ↔ ∃ s ∈ xs, s.has x :=
  ((union xs).2 x).trans (mem_values xs x)

private theorem location (x : Int) (base : Nat) (runs : List Span) :
    match find x base runs with
    | none => x ∉ values runs
    | some i => ∃ j, i = base + j ∧ select runs j = some x := by
  induction runs generalizing base with
  | nil => simp [find,values]
  | cons s ss ih =>
    rw [find]
    by_cases inside : s.low ≤ x ∧ x ≤ s.high
    · rw [if_pos inside]
      refine ⟨(x - s.low).toNat,rfl,?_⟩
      rw [select,if_pos (by unfold Span.width; omega)]
      congr 1
      omega
    · rw [if_neg inside]
      specialize ih (base + s.width)
      cases h : find x (base + s.width) ss with
      | none =>
        rw [h] at ih
        simp only [values,List.flatMap_cons,List.mem_append,Span.mem,Span.has] at ih ⊢
        exact not_or_intro inside ih
      | some k =>
        rw [h] at ih
        obtain ⟨j,rfl,hit⟩ := ih
        refine ⟨s.width + j,Nat.add_assoc _ _ _,?_⟩
        rw [select,if_neg (by omega),Nat.add_sub_cancel_left,hit]

theorem Normal.rank_iff {rs : List Span} (ok : Normal rs) (x : Int) (i : Nat) :
    rank rs x = some i ↔ select rs i = some x := by
  have loc := location x 0 rs
  unfold rank
  cases h : find x 0 rs with
  | none =>
    rw [h] at loc
    exact ⟨by simp,fun hit => False.elim (loc (List.mem_of_getElem? ((select_eq rs i).symm.trans hit)))⟩
  | some j =>
    rw [h] at loc
    obtain ⟨k,rfl,hit⟩ := loc
    rw [Nat.zero_add,Option.some.injEq]
    refine ⟨fun eq => eq ▸ hit,?_⟩
    rw [select_eq] at hit ⊢
    intro second
    obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp hit
    obtain ⟨hi,same⟩ := List.getElem?_eq_some_iff.mp second
    have strict := List.pairwise_iff_getElem.mp ok.sorted
    rcases Nat.lt_trichotomy i k with lt | eq | gt
    · exact False.elim (by have := strict i k hi hk lt; omega)
    · exact eq.symm
    · exact False.elim (by have := strict k i hk hi gt; omega)

theorem rank_iff (xs : List Span) (x : Int) (i : Nat) :
    rank (merge xs) x = some i ↔ select (merge xs) i = some x :=
  (normal xs).rank_iff x i

#print axioms normal
#print axioms length
#print axioms mem
#print axioms sorted
#print axioms rank_iff
#print axioms select_eq
end No.RankedRuns
