import ChoiceSearch

/- Binary comparisons use ranks of the numeric keys in the two
   endpoints. Rank zero can stand for the smallest key. The
   consumer checks eligibility on each original label. -/
namespace No.ChoiceRelation.Ordered
set_option autoImplicit false
open Std (TreeMap TreeSet)

def numeric (k : Nat) : Bool := decide (0 < k ∧ k < 2^256+1)

structure Ranks where
  table : TreeMap Nat Nat

def Ranks.code (r : Ranks) (x : Nat) : Nat := r.table.getD x 0
def Ranks.width (r : Ranks) : Nat := max 1 (Cover.width r.table.size)

-- Build the ordered vocabulary once. After deduplication its traversal
-- inserts each distinct key at the next consecutive rank.
def ranks (xs : List Nat) : Ranks :=
  ⟨Cover.ranks (TreeSet.ofList (xs.filter numeric)).toList⟩

private structure Indexed (xs : List Nat) (table : TreeMap Nat Nat) : Prop where
  member : ∀ x, x ∈ table ↔ x ∈ xs
  count : table.size = xs.length
  bound : ∀ x ∈ xs, table.getD x 0 < table.size
  strict : ∀ x ∈ xs, ∀ y ∈ xs, x < y → table.getD x 0 < table.getD y 0

private theorem Indexed.add {xs : List Nat} {table : TreeMap Nat Nat} {k : Nat}
    (h : Indexed xs table) (later : ∀ x ∈ xs, x < k) :
    Indexed (xs ++ [k]) (table.insertIfNew k table.size) := by
  have fresh : k ∉ table := fun p => Nat.lt_irrefl k (later k ((h.member k).mp p))
  have size : (table.insertIfNew k table.size).size = table.size+1 := by
    simp [TreeMap.size_insertIfNew,fresh]
  have last : (table.insertIfNew k table.size).getD k 0 = table.size := by
    simp [TreeMap.getD_insertIfNew,fresh]
  have old (x) (p : x ∈ xs) : (table.insertIfNew k table.size).getD x 0 = table.getD x 0 := by
    simp [TreeMap.getD_insertIfNew,Nat.ne_of_gt (later x p)]
  constructor
  · intro x
    simp [TreeMap.mem_insertIfNew,h.member]
    grind only
  · rw [size,h.count,List.length_append]; rfl
  · intro x hx
    rw [size]
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with p|rfl
    · rw [old x p]
      exact Nat.lt_succ_of_lt (h.bound x p)
    · rw [last]; omega
  · intro x hx y hy lt
    simp only [List.mem_append,List.mem_singleton] at hx hy
    rcases hx with p|rfl
    · rw [old x p]
      rcases hy with q|rfl
      · rw [old y q]
        exact h.strict x p y q lt
      · rw [last]
        exact h.bound x p
    rcases hy with q|rfl
    · exact (Nat.lt_asymm lt (later y q)).elim
    · omega

private theorem ordered (xs : List Nat) (sorted : xs.Pairwise (· < ·)) :
    Indexed xs (Cover.ranks xs) := by
  suffices ∀ ys : List Nat, ys.reverse.Pairwise (· < ·) →
      Indexed ys.reverse (Cover.ranks ys.reverse) by
    simpa using this xs.reverse (by simpa)
  intro ys
  induction ys with
  | nil => intro _; constructor <;> simp [Cover.ranks]
  | cons k ys ih =>
    rw [List.reverse_cons,List.pairwise_append]
    rintro ⟨before,_,after⟩
    simpa only [Cover.ranks,List.foldl_append,List.foldl_cons,List.foldl_nil]
      using (ih before).add (k:=k) (fun x hx => after x hx k (by simp))

variable {xs : List Nat} {x y : Nat}

private abbrev keys (xs : List Nat) := (TreeSet.ofList (xs.filter numeric)).toList

private theorem indexed (xs : List Nat) : Indexed (keys xs) (ranks xs).table :=
  ordered _ (TreeSet.ordered_toList.imp fun lt => Nat.compare_eq_lt.mp lt)

private theorem eligible : x ∈ keys xs ↔ x ∈ xs ∧ numeric x := by
  simp [keys,TreeSet.mem_toList,TreeSet.mem_ofList]

theorem rank_mem : x ∈ (ranks xs).table ↔ x ∈ xs ∧ numeric x :=
  ((indexed xs).member x).trans eligible

theorem rank_lt (hx : x ∈ xs) (hy : y ∈ xs) (a : numeric x) (b : numeric y) :
    (ranks xs).code x < (ranks xs).code y ↔ x < y := by
  have p := eligible.mpr ⟨hx,a⟩
  have q := eligible.mpr ⟨hy,b⟩
  constructor
  · intro lt
    rcases Nat.lt_trichotomy x y with h|h|h
    · exact h
    · subst y; omega
    · exact (Nat.lt_asymm lt ((indexed xs).strict y q x p h)).elim
  exact (indexed xs).strict x p y q

theorem rank_ne (hx : x ∈ xs) (hy : y ∈ xs) (a : numeric x) (b : numeric y) :
    (ranks xs).code x ≠ (ranks xs).code y ↔ x ≠ y := by
  have := rank_lt hx hy a b
  have := rank_lt hy hx b a
  omega

private theorem room (n : Nat) : n ≤ 2 ^ Cover.width n := by
  unfold Cover.width
  split
  · simp; omega
  · have := Nat.lt_log2_self (n:=n-1)
    omega

theorem rank_width (xs : List Nat) :
    0 < (ranks xs).width ∧ (ranks xs).width ≤ max 1 (Cover.width xs.length) := by
  have count : (ranks xs).table.size ≤ xs.length := by
    rw [(indexed xs).count,keys,TreeSet.length_toList]
    exact Nat.le_trans TreeSet.size_ofList_le (List.length_filter_le ..)
  unfold Ranks.width
  have bound := Nat.le_trans (room xs.length)
    (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (Nat.le_max_right 1 (Cover.width xs.length)))
  have monotone : Cover.width (ranks xs).table.size ≤ max 1 (Cover.width xs.length) := by
    rw [Cover.width]
    split
    · omega
    · exact (Nat.log2_lt (by omega)).mpr (by omega)
  omega

-- Endpoints with the same numeric vocabulary can reuse the entire
-- rank table, regardless of multiplicities, order or nonnumeric keys.
theorem rank_share {ys : List Nat}
    (same : ∀ v, numeric v → (v ∈ xs ↔ v ∈ ys)) :
    ranks xs = ranks ys := by
  have eq : keys xs = keys ys := by
    apply TreeSet.Equiv.toList_eq
    apply TreeSet.Equiv.of_forall_mem_iff
    intro v
    rw [← TreeSet.mem_toList, ← TreeSet.mem_toList]
    change v ∈ keys xs ↔ v ∈ keys ys
    rw [eligible,eligible]
    by_cases ok : numeric v
    · rw [same v ok]
    simp [ok]
  exact congrArg (fun ks => Ranks.mk (Cover.ranks ks)) eq

theorem rank_invalid (bad : ¬numeric x) : (ranks xs).code x = 0 := by
  have miss : x ∉ (ranks xs).table := by simp [rank_mem,bad]
  simp [Ranks.code,TreeMap.getD_eq_getD_getElem?,TreeMap.getElem?_eq_none miss]

theorem rank_bound (hx : x ∈ xs) : (ranks xs).code x < 2 ^ (ranks xs).width := by
  by_cases ok : numeric x
  · have h := (indexed xs).bound x (eligible.mpr ⟨hx,ok⟩)
    exact Nat.lt_of_lt_of_le h (Nat.le_trans (room _) (Nat.pow_le_pow_right (by decide)
      (Nat.le_max_right ..)))
  rw [rank_invalid ok]
  exact Nat.two_pow_pos _

#print axioms rank_share
#print axioms rank_mem
#print axioms rank_invalid
#print axioms rank_lt
#print axioms rank_ne
#print axioms rank_width
#print axioms rank_bound

#print axioms ranks
end No.ChoiceRelation.Ordered
