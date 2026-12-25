import PlanTower

/- A family can be observed at different declared tuples. Check
   every lexical name whose effective formal position can change
   under a permitted exchange of the marker classes. -/
namespace No.Pattern.Tower
open Index

-- Compare effective formal positions. Duplicating a name earlier
-- leaves its rightmost occurrence unchanged.
private def changes (k : Nat) (a b : List Nat) :=
  let left := a.reverse
  let right := b.reverse
  (List.range k).filter fun j => left.idxOf? j != right.idxOf? j

def affected (xs : List Nat) (profile : Nat → List Nat) (a b : List Nat) :=
  let classes := arguments (changes xs.length a b) (xs.map profile)
  xs.filter fun i => classes.contains (profile i)

abbrev Stable (xs : List Nat) (profile : Nat → List Nat) (a : List Nat) (p : Ty) (b : List Nat) :=
  a.length = b.length ∧ (∀ j ∈ b, j < xs.length) ∧
    (a = b ∨ ren (forget (affected xs profile a b) (xs.sum+1)) id p = p)

variable {xs ys a b : List Nat} {profile : Nat → List Nat} {p : Ty}

private theorem fresh (xs : List Nat) (profile a b) :
    xs.sum+1 ∉ affected xs profile a b := by
  intro mem
  have bound (i : Nat) (ls : List Nat) (h : i ∈ ls) : i ≤ ls.sum := by
    induction ls with
    | nil => contradiction
    | cons x ls ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | rest
      · omega
      · have := ih rest; omega
  exact Nat.not_succ_le_self _ (bound _ xs (List.mem_filter.mp mem).1)

theorem independent (xs : List Nat) (profile a b p) :
    ren (forget (affected xs profile a b) (xs.sum+1)) id p = p ↔
      ∀ f : Nat → Nat, (∀ i, i ∉ affected xs profile a b → f i = i) → ren f id p = p :=
  independent_iff (fresh xs profile a b) p

-- A permutation changes the name, never the position it occupies.
private theorem lookup {i n : Nat} (nd : xs.Nodup) (valid : ∀ j ∈ a, j < xs.length)
    (hit : xs[i]? = some n) :
    (arguments a xs).reverse.idxOf? n = a.reverse.idxOf? i := by
  have bound : ∀ j ∈ a.reverse, j < xs.length := by simpa using valid
  unfold arguments
  rw [← List.filterMap_reverse]
  clear valid
  generalize a.reverse = slots at bound ⊢
  induction slots with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp bound
    have read := List.getElem?_eq_getElem first
    have equal : xs[j] = n ↔ j = i := by
      constructor
      · intro e; exact List.getElem?_inj first nd (read.trans ((congrArg some e).trans hit.symm))
      · rintro rfl; exact Option.some.inj (read.symm.trans hit)
    simp only [List.filterMap_cons,read,List.idxOf?_cons,beq_iff_eq,equal,ih rest]

theorem Stable.agree (valid : ∀ i ∈ a, i < xs.length) (ok : Stable xs profile a p b)
    (nd : xs.Nodup) (order : xs.Perm ys) (labels : xs.map profile = ys.map profile) :
    abstractMotive (arguments a ys) p = abstractMotive (arguments b ys) p := by
  obtain ⟨size,other,same | fixed⟩ := ok
  · rw [same]
  rw [order.length_eq] at valid other
  apply abstractMotive_agree (fresh xs profile a b) fixed
  · rw [arguments_length valid,arguments_length other,size]
  intro n outside
  by_cases mem : n ∈ ys
  · obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    rw [lookup (order.nodup nd) valid hit,lookup (order.nodup nd) other hit]
    apply Decidable.byContradiction
    intro differs
    apply outside
    apply List.mem_filter.mpr
    refine ⟨order.mem_iff.mpr mem,List.contains_iff_mem.mpr ?_⟩
    have bound := (List.getElem?_eq_some_iff.mp hit).choose
    refine List.mem_filterMap.mpr ⟨j,?_,?_⟩
    · simp [changes,order.length_eq,bound,differs]
    · rw [labels]; simp [hit]
  · have absent (ds) : n ∉ (arguments ds ys).reverse := by
      rw [List.mem_reverse]
      exact fun h => mem (arguments_subset ds ys h)
    rw [List.idxOf?_eq_none_iff.mpr (absent a),List.idxOf?_eq_none_iff.mpr (absent b)]

#print axioms independent
#print axioms Stable.agree
end No.Pattern.Tower
