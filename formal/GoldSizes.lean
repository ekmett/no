import HonestFri

/- The same upper bounds as certificate_limits. Each opened index
   needs at most one sibling at a level, and two queried children of
   the same parent need no sibling at all. -/
namespace No.GoldSizes
open Encoding HonestFri Merkle.Batch

def siblings : Nat → Nat → Nat
  | 0, _ => 0
  | height+1, k => siblings height k + min k (2^height)

def batch (height k w : Nat) :=
  min k (2^height) * w + 32 * siblings height k

theorem batch_mono {i j k w : Nat} (le : i ≤ j) : batch i k w ≤ batch j k w := by
  have step (n) : batch n k w ≤ batch (n+1) k w := by
    have pow : 2^n ≤ 2^(n+1) := by rw [Nat.pow_succ]; omega
    rw [batch,batch,siblings]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (step _)

private theorem capacity {xs : List Nat} {n : Nat}
    (sorted : xs.Pairwise (· < ·)) (range : InRange n xs) :
    xs.length ≤ 2^n := by
  suffices ∀ a, a ≤ 2^n → (∀ x ∈ xs, a ≤ x) → a + xs.length ≤ 2^n by
    simpa using this 0 (Nat.zero_le _) (by simp)
  induction xs with
  | nil => simp_all
  | cons i xs ih =>
    rw [List.pairwise_cons] at sorted
    rw [InRange,List.forall_mem_cons] at range
    intro a _ lo
    have := ih sorted.2 range.2 (i+1) range.1 sorted.1
    have := lo i List.mem_cons_self
    rw [List.length_cons]; omega

private theorem missing_length (known ids : List Nat) :
    (missing known ids).length =
      (ids.filter fun i => decide ((i ^^^ 1) ∉ known)).length := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    unfold missing at *
    by_cases hit : i ^^^ 1 ∈ known <;> simp [hit,ih]

private theorem missing_le {n : Nat} {ids : List Nat}
    (sorted : ids.Pairwise (· < ·)) (range : InRange (n+1) ids) :
    (missing ids ids).length ≤ 2^n := by
  let lone := fun i => decide ((i ^^^ 1) ∉ ids)
  rw [missing_length,← List.length_map (fun i => i/2)]
  apply capacity
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (sorted.filter lone)
    intro i j left right lt
    have ne : (i ^^^ 1) ∉ ids := of_decide_eq_true (List.mem_filter.mp left).2
    have diff : i ^^^ 1 ≠ j := fun e => ne (e.symm ▸ (List.mem_filter.mp right).1)
    have sib : (i ^^^ 1)/2 = i/2 ∧ ((i ^^^ 1)%2=1 ↔ i%2≠1) := by simp [Nat.xor_div_two]
    omega
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa [Nat.pow_succ] using range v (List.mem_filter.mp hv).1)

theorem ordered_le (ids : List Nat) : (ordered ids).length ≤ ids.length := by
  rw [ordered,Std.TreeSet.length_toList]
  exact Std.TreeSet.size_ofList_le

theorem route_le {ids : List Nat} {height k : Nat} (range : InRange height ids)
    (count : ids.length ≤ k) :
    (route 0 height (ordered ids)).length ≤ siblings height k := by
  suffices ∀ level, (route level height (ordered ids)).length ≤ siblings height k from this 0
  induction height generalizing ids with
  | zero => simp [route,siblings]
  | succ n ih =>
    intro level
    have fits : InRange (n+1) (ordered ids) := fun i h => range i (mem_ordered.mp h)
    have top : (ordered ids).length ≤ k := Nat.le_trans (ordered_le ids) count
    have bound : (missing (ordered ids) (ordered ids)).length ≤ min k (2^n) :=
      Nat.le_min.mpr ⟨Nat.le_trans (List.length_filterMap_le ..) top,missing_le (increasing _) fits⟩
    have tail : InRange n ((ordered ids).map (· / 2)) := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using fits v hv)
    have later := ih tail (by simpa using top) (level+1)
    rw [route,List.length_append,List.length_map,siblings,up]
    omega

theorem paired_length (k : Nat) (ids : List Nat) : (paired k ids).length = 2*ids.length := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    unfold paired at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp; omega

variable {A : Type} {h : Digests A Bytes} {w height k d : Nat}

private theorem width (size : Sized h) (row : Nat → A) (start n : Nat) :
    (Merkle.root h (segment row start n)).length = 32 := by
  induction n generalizing start with
  | zero => exact size.leaf _ _
  | succ _ ih => exact size.node _ _ (ih _) (ih _)

private theorem cells {X : Type} (v : X → Bytes) (len : ∀ x, (v x).length = w)
    (xs : List X) : (xs.flatMap v).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,len,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem payload_length (size : Sized h) (emit : A → Bytes) (len : ∀ x, (emit x).length = w)
    (row : Nat → A) (height : Nat) (ids : List Nat) :
    (payload emit (opened h row height ids)).length =
      (ordered ids).length * w + 32 * (route 0 height (ordered ids)).length := by
  simp only [payload,opened,packetFor,List.length_append,cells emit len,List.length_map]
  rw [← List.flatMap_def,cells (fun p : Nat × Nat => atNode h row p.1 p.2) (fun _ => width size row _ _),Nat.mul_comm 32]

theorem payload_le (size : Sized h) (emit : A → Bytes) (len : ∀ x, (emit x).length = w)
    (row : Nat → A) (ids : List Nat) (range : InRange height ids) (count : ids.length ≤ k) :
    (payload emit (opened h row height ids)).length ≤ batch height k w := by
  rw [payload_length size emit len,batch]
  have fit : InRange height (ordered ids) := fun i h => range i (mem_ordered.mp h)
  exact Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.le_min.mpr ⟨Nat.le_trans (ordered_le ids) count,capacity (increasing _) fit⟩))
    (Nat.mul_le_mul_left _ (route_le range count))

theorem payload_mod (size : Sized h) (emit : A → Bytes) (len : ∀ x, (emit x).length = w)
    (row : Nat → A) (height : Nat) (ids : List Nat) (word : w%d=0) (node : 32%d=0) :
    (payload emit (opened h row height ids)).length % d = 0 := by
  rw [payload_length size emit len]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero word) _)
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero node) _))

-- Committed layers run from four evaluations up to 2^(rounds+1).
-- Their digests and the terminal cell are counted separately.
def bounds (w : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => bounds w i + batch (i+2) 1024 w

theorem increasing_bounds {i j : Nat} (le : i ≤ j) : bounds w i ≤ bounds w j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [bounds]; exact Nat.le_trans ih (Nat.le_add_right ..)

variable {F : Type} [Lean.Grind.Field F]

theorem scalar_bound (h : Hashes F) (size : ∀ k, Sized (h.scalar k))
    (ids : List Nat) (count : ids.length = 512) (g shift : F)
    (t : Sampling.Transcript F) (emit : F → Bytes) (len : ∀ x, (emit x).length = w)
    (word : w%d=0) (node : 32%d=0) :
    let n := (batches emit (scalar h ids g shift t)).length
    n ≤ bounds w (betas t).length ∧ n%d=0 := by
  induction t generalizing g shift with
  | constant => exact ⟨Nat.le_refl _,Nat.zero_mod _⟩
  | step v b t ih =>
    let k := (betas t).length+1
    let row := atIndex g shift v
    have total : (paired k ids).length ≤ 1024 := by rw [paired_length,count]; decide
    have cost := payload_le (size (k+1)) emit len row _ (paired_range k ids) total
    have align := payload_mod (size (k+1)) emit len row (k+1) (paired k ids) word node
    obtain ⟨bound,div⟩ := ih (g*g) (shift*shift)
    simp only [scalar,batches,List.length_append,betas,List.length_cons]
    constructor
    · rw [bounds,Nat.add_comm]
      exact Nat.add_le_add bound cost
    · rw [Nat.add_mod,align,div]; simp

theorem late (h : Hashes F) (size : ∀ k, Sized (h.scalar k))
    (ids : List Nat) (count : ids.length = 512) (g shift : F)
    (t : Sampling.Transcript F) (emit : F → Bytes) (len : ∀ x, (emit x).length = 32)
    (depth : (betas t).length ≤ 16) :
    (batches emit (scalar h ids g shift t)).length ≤ 1506560 ∧
    (batches emit (scalar h ids g shift t)).length % 32 = 0 := by
  obtain ⟨le,div⟩ := scalar_bound (d:=32) h size ids count g shift t emit len rfl rfl
  exact ⟨Nat.le_trans le (Nat.le_trans (increasing_bounds depth)
    (by decide : bounds 32 16 ≤ 1506560)),div⟩

theorem early (h : Hashes F) (size : ∀ k, Sized (h.scalar k))
    (ids : List Nat) (count : ids.length = 512) (g shift : F)
    (t : Sampling.Transcript F) (emit : F → Bytes) (len : ∀ x, (emit x).length = 24)
    (depth : (betas t).length ≤ 19) :
    (batches emit (scalar h ids g shift t)).length ≤ 2489536 ∧
    (batches emit (scalar h ids g shift t)).length % 8 = 0 := by
  obtain ⟨le,div⟩ := scalar_bound (d:=8) h size ids count g shift t emit len rfl rfl
  exact ⟨Nat.le_trans le (Nat.le_trans (increasing_bounds depth)
    (by decide : bounds 24 19 ≤ 2489536)),div⟩

#print axioms route_le
#print axioms payload_mod
#print axioms payload_le
#print axioms late
#print axioms early
end No.GoldSizes
