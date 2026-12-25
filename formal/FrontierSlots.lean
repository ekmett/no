import FrontierCut
import SwapRemove

/- A live key stores its slot in the row indexed by its length. The
   ordinal belongs to that row alone. Deleting a key can move the
   previous last key into the vacancy. -/
namespace No.FrontierCut

structure Store where
  levels : Array (Array Key)
  live : Std.TreeMap Key Nat

namespace Store

abbrev Rows := Array (Array Key)

def read (rows : Rows) (d : Nat) := rows[d]?.getD #[]

-- Growing the outer vector and trimming empty rows both preserve
-- every other depth, including all internal gaps.
private def write (rows : Rows) (d : Nat) (a : Array Key) :=
  let expanded := rows ++ Array.replicate (d+1-rows.size) #[]
  (expanded.setIfInBounds d a).popWhile Array.isEmpty

private theorem trimmed (rows : Rows) (i : Nat) :
    read (rows.popWhile Array.isEmpty) i = read rows i := by
  rw [Array.popWhile]
  split
  next pos =>
    split
    next e =>
      rw [trimmed rows.pop i,read,Array.getElem?_pop]
      by_cases small : i < rows.size-1
      · rw [if_pos small];rfl
      rw [if_neg small,read]
      by_cases hit : i < rows.size
      · have eq : i = rows.size-1 := by omega
        subst i
        simp [Array.getElem?_eq_getElem hit,Array.isEmpty_iff.mp e]
      · simp [Array.getElem?_eq_none (by omega : rows.size ≤ i)]
    next => rfl
  next => rfl
termination_by rows.size
decreasing_by simp;omega

private theorem written (rows : Rows) (d i : Nat) (a : Array Key) :
    read (write rows d a) i = if d = i then a else read rows i := by
  rw [write,trimmed,read,Array.getElem?_setIfInBounds]
  have fit : d < (rows ++ Array.replicate (d+1-rows.size) (#[] : Array Key)).size := by
    simp;omega
  rw [if_pos fit]
  by_cases same : d = i
  · simp [same]
  simp only [if_neg same,Array.getElem?_append,Array.getElem?_replicate]
  by_cases room : i < rows.size
  · rw [if_pos room];rfl
  rw [if_neg room,read,Array.getElem?_eq_none (by omega : rows.size ≤ i)]
  split <;> rfl

def Correct (s : Store) := ∀ (d i : Nat) (k : Key), (read s.levels d)[i]? = some k ↔
  k.length = d ∧ s.live[k]? = some i

def empty : Store := ⟨#[],∅⟩

theorem initial : empty.Correct := by
  simp [Correct,read,empty]

def add (s : Store) (k : Key) : Store :=
  let xs := read s.levels k.length
  ⟨write s.levels k.length (xs.push k),s.live.insert k xs.size⟩

-- The bound checks the source map slot before using the same array
-- primitive as the finite answer table.
private def repair (s : Store) (k : Key) (i : Nat) (tail : Array Key) :=
  let erased := s.live.erase k
  match tail[i]? with
  | none => erased
  | some moved => erased.insert moved i

def drop (s : Store) (k : Key) : Option Store := do
  let i ← s.live[k]?
  let (_,tail) ← SwapRemove.remove (read s.levels k.length) i
  return ⟨write s.levels k.length tail,repair s k i tail⟩

variable {s : Store} {k x : Key} {i d : Nat}

theorem Correct.bound (ok : s.Correct) (hit : s.live[k]? = some i) :
    i < (read s.levels k.length).size :=
  (Array.getElem?_eq_some_iff.mp ((ok k.length i k).mpr ⟨rfl,hit⟩)).choose

theorem Correct.add (ok : s.Correct) (fresh : k ∉ s.live) :
    (s.add k).Correct := by
  have none : s.live[k]? = none := Option.not_isSome_iff_eq_none.mp
    (mt Std.TreeMap.mem_iff_isSome_getElem?.mpr fresh)
  intro d i x
  simp only [Store.add,written,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq]
  by_cases same : k.length = d
  · subst d
    rw [if_pos rfl,Array.getElem?_push]
    split
    next hit =>
      subst i
      by_cases eq : k = x
      · subst x;simp
      rw [if_neg eq]
      constructor
      · intro h; exact False.elim (eq (Option.some.inj h))
      · rintro ⟨size,readAt⟩
        have bad := ok.bound readAt
        rw [size] at bad
        omega
    next miss =>
      rw [ok]
      by_cases eq : k = x
      · subst x; simp [none,Ne.symm miss]
      · rw [if_neg eq]
  · rw [if_neg same,ok]
    by_cases eq : k = x
    · subst x; simp [same]
    · rw [if_neg eq]

private theorem swap {a b : Array Key} (ok : SwapRemove.remove a i = some (k,b)) :
    a[i]? = some k ∧ i < a.size ∧
      ∀ j, b[j]? = if j < a.size-1 then a[if i = j then a.size-1 else j]? else none := by
  rw [SwapRemove.remove] at ok
  split at ok
  next h =>
    cases ok
    refine ⟨Array.getElem?_eq_getElem h,h,?_⟩
    intro j
    rw [Array.getElem?_pop,Array.size_swap,Array.getElem?_swap]
    by_cases inside : j < a.size-1
    · rw [if_pos inside,if_pos inside,if_neg (by omega : a.size-1 ≠ j)]
      by_cases eq : i = j
      · rw [if_pos eq,if_pos eq,Array.getElem?_eq_getElem (by omega : a.size-1 < a.size)]
      · rw [if_neg eq,if_neg eq]
    · rw [if_neg inside,if_neg inside]
  next => contradiction

private theorem repaired {tail : Array Key} (ok : s.Correct)
    (hit : s.live[k]? = some i)
    (removed : SwapRemove.remove (read s.levels k.length) i = some (k,tail))
    (x : Key) :
    let last := (read s.levels k.length).size-1
    (repair s k i tail)[x]? =
      if k = x then none else
      if i < last ∧ x.length = k.length ∧ s.live[x]? = some last then some i else s.live[x]? := by
  intro last
  have moved (y : Key) : tail[i]? = some y ↔
      i < last ∧ y.length = k.length ∧ s.live[y]? = some last := by
    rw [(swap removed).2.2,if_pos rfl]
    by_cases fits : i < last
    · rw [if_pos fits,ok,and_iff_right fits]
    · rw [if_neg fits]; simp [fits]
  have different : tail[i]? ≠ some k := by
    rw [Ne,moved,hit]
    simp; omega
  simp only [←moved]
  cases eq : tail[i]? with
  | none => simp [repair,eq,Std.TreeMap.getElem?_erase]
  | some y =>
    have distinct : y ≠ k := fun same => different (eq.trans (congrArg some same))
    by_cases same : k = x
    · subst x
      simp [repair,eq,distinct]
    · simp [repair,eq,Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,
        same]

private theorem dropped {tail : Array Key} (ok : s.Correct)
    (hit : s.live[k]? = some i)
    (removed : SwapRemove.remove (read s.levels k.length) i = some (k,tail)) :
    Correct ⟨write s.levels k.length tail,repair s k i tail⟩ := by
  intro d j x
  simp only [written,repaired ok hit removed]
  by_cases same : k.length = d
  · subst d
    rw [if_pos rfl,(swap removed).2.2]
    let last := (read s.levels k.length).size-1
    have start : i ≤ last := Nat.le_pred_of_lt (ok.bound hit)
    have bound (l : Nat) (depth : x.length = k.length) (member : s.live[x]? = some l) : l ≤ last := by
      obtain lt := ok.bound member
      rw [depth] at lt
      exact Nat.le_pred_of_lt lt
    have unique (depth : x.length = k.length) (member : s.live[x]? = some i) : k = x :=
      Option.some.inj ((swap removed).1.symm.trans ((ok ..).mpr ⟨depth,member⟩))
    change (if j < last then _ else _) = some x ↔
      x.length = k.length ∧ (if k = x then none else
        if i < last ∧ x.length = k.length ∧ s.live[x]? = some last then some i else s.live[x]?) = some j
    split
    · rw [ok]
      grind
    · grind
  · rw [if_neg same,ok]
    grind

theorem Correct.drop (ok : s.Correct) (present : k ∈ s.live) :
    ∃ t, s.drop k = some t ∧ t.Correct ∧ ∀ x, x ∈ t.live ↔ k ≠ x ∧ x ∈ s.live := by
  obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp present)
  have bound := ok.bound hit
  have source := (ok k.length i k).mpr ⟨rfl,hit⟩
  rw [Array.getElem?_eq_getElem bound] at source
  have loc := Option.some.inj source
  have removed : ∃ tail, SwapRemove.remove (read s.levels k.length) i = some (k,tail) := by
    rw [SwapRemove.remove,dif_pos bound]
    exact ⟨_,by rw [loc]⟩
  obtain ⟨tail,removed⟩ := removed
  refine ⟨_,by simp [Store.drop,hit,removed],dropped ok hit removed,?_⟩
  intro x
  rw [Std.TreeMap.mem_iff_isSome_getElem?,Std.TreeMap.mem_iff_isSome_getElem?]
  simp only [repaired ok hit removed]
  split
  · simp_all
  · split <;> simp_all

-- Repeated insertion appends same-depth keys in their input order.
theorem appended (s : Store) (xs : Leaves) (d : Nat) :
    (read (xs.foldl Store.add s).levels d).toList =
      (read s.levels d).toList ++ xs.filter (fun k => decide (k.length = d)) := by
  induction xs generalizing s with
  | nil => simp
  | cons k xs ih =>
    rw [List.foldl_cons,ih,List.filter_cons]
    by_cases level : k.length = d
    · subst d
      simp [Store.add,written]
    · simp [Store.add,written,level]

#print axioms appended
#print axioms initial
#print axioms Correct.add
#print axioms Correct.drop
end Store
end No.FrontierCut
