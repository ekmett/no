import DyadicExposure
import LivePrefix

/- A live key denotes its entire cylinder. Cut only the ancestor
   of an endpoint, retaining its siblings and the endpoint itself.
   A range removal then deletes whole keys in lexicographic order. -/
namespace No.FrontierCut
open List DyadicExposure

local instance : Std.IsLinearOrder Bool where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_total := by decide

local instance : Std.LawfulOrderLT Bool where
  lt_iff := by decide

abbrev Key := List Bool
abbrev Leaves := List Key

def visits (x : Key) (ks : Leaves) := ks.countP (·.isPrefixOf x)
def Free (ks : Leaves) := ∀ x, visits x ks ≤ 1

private abbrev Strict (x p : Key) := x <+: p ∧ x ≠ p

private def branch (k : Key) : Key → Leaves
  | [] => [k]
  | b::bs => (k ++ [!b]) :: branch (k ++ [b]) bs

def splitLeaf (p k : Key) : Leaves :=
  if k <+: p then branch k (p.drop k.length) else [k]

def cut (e : Endpoint) (ks : Leaves) : Leaves :=
  match e with
  | none => ks
  | some p => ks.flatMap (splitLeaf p)

private def before (e : Endpoint) (k : Key) := e.all (fun p => decide (k < p))

def inside (lo hi : Endpoint) (k : Key) := !before lo k && before hi k

def remove (lo hi : Endpoint) (ks : Leaves) :=
  (cut hi (cut lo ks)).filter (fun k => !inside lo hi k)

variable {ks : Leaves} {x k p : Key}

private theorem below (h : ¬ k <+: x) (ts) : ¬ k ++ ts <+: x :=
  fun a => h ((prefix_append ..).trans a)

private theorem branch_visits (x k bs) :
    visits x (branch k bs) = if Strict x (k ++ bs) then 0 else if k <+: x then 1 else 0 := by
  induction bs generalizing k with
  | nil =>
    simp only [branch,append_nil,visits,countP_cons,countP_nil,Nat.zero_add,
      isPrefixOf_iff_prefix]
    by_cases h : Strict x k
    · have not := fun y : k <+: x => h.2 (h.1.eq_of_length_le y.length_le)
      rw [if_neg not,if_pos h]
    · simp [h]
  | cons b bs ih =>
    rw [branch,visits,countP_cons,←visits,ih,append_assoc,singleton_append]
    simp only [isPrefixOf_iff_prefix]
    by_cases root : k <+: x
    · obtain ⟨t,eq⟩ := root
      subst x
      cases t with
      | nil =>
        have short (v : Bool) : ¬ k ++ [v] <+: k := fun h => by
          have := h.length_le
          simp at this; omega
        simp [short,Strict]
      | cons a t =>
        cases a <;> cases b <;> simp [Strict,cons_prefix_cons]
    · simp [root,below root]

private theorem refined (x p k) :
    visits x (splitLeaf p k) = if Strict x p then 0 else if k <+: x then 1 else 0 := by
  rw [splitLeaf]
  split
  next hit =>
    rw [branch_visits]
    obtain ⟨t,rfl⟩ := hit
    rw [drop_left]
  next miss =>
    simp only [visits,countP_cons,countP_nil,Nat.zero_add,isPrefixOf_iff_prefix]
    by_cases lt : Strict x p
    · simp [show ¬ k <+: x from fun h => miss (h.trans lt.1)]
    · simp [lt]

private theorem cut_visits (x : Key) (e : Endpoint) (ks : Leaves) :
    visits x (cut e ks) =
      if ∃ p, e = some p ∧ Strict x p then 0 else visits x ks := by
  cases e with
  | none => simp [cut]
  | some p =>
    have same : (∃ q, some p = some q ∧ Strict x q) ↔ Strict x p := by simp
    simp only [cut,same]
    induction ks with
    | nil => simp [visits]
    | cons k ks ih =>
      rw [flatMap_cons,visits,countP_append,←visits,←visits,refined,ih]
      by_cases h : Strict x p
      · simp only [if_pos h,Nat.add_zero]
      · simp [h,visits,countP_cons,isPrefixOf_iff_prefix,Nat.add_comm]

theorem owner_unique {a} (free : Free ks) (ha : a ∈ ks) (hk : k ∈ ks)
    (left : a <+: x) (right : k <+: x) : a = k := by
  let anc := ks.filter (·.isPrefixOf x)
  have atA : a ∈ anc := mem_filter.mpr ⟨ha,isPrefixOf_iff_prefix.mpr left⟩
  have atK : k ∈ anc := mem_filter.mpr ⟨hk,isPrefixOf_iff_prefix.mpr right⟩
  have size : anc.length ≤ 1 := by
    simpa only [visits,countP_eq_length_filter] using free x
  have pos := length_pos_of_mem atA
  obtain ⟨l,same⟩ := length_eq_one_iff.mp (show anc.length = 1 by omega)
  rw [same,mem_singleton] at atA atK
  exact atA.trans atK.symm

-- Among the ordered live keys, only the last key at or below the
-- point can be an ancestor. This justifies the predecessor lookup.
theorem predecessor (free : Free ks) (here : k ∈ ks) (owner : k <+: p) :
    ∀ a ∈ ks, a ≤ p → a ≤ k := by
  intro a mem le
  cases Std.Total.total (r:=fun a b : Key => a ≤ b) a k with
  | inl h => exact h
  | inr h =>
    have both := LivePrefix.convex prefix_rfl owner h le
    rw [owner_unique free mem here prefix_rfl both]
    exact Std.le_refl _

-- The endpoint comparison uses ASCII digits in the ordered map.
private def byte (b : Bool) : UInt8 := if b then 49 else 48

def bytes (k : Key) : LivePrefix.Address := k.map byte

theorem sibling (k : Key) (b : Bool) :
    bytes (k ++ [!b]) = bytes k ++ [byte b ^^^ 1] := by
  have eq : byte (!b) = byte b ^^^ 1 := by cases b <;> decide
  simp [bytes,eq]

theorem bytes_lt (k p) : bytes k < bytes p ↔ k < p := by
  induction k generalizing p with
  | nil => cases p <;> simp [bytes]
  | cons a l ih =>
    cases p with
    | nil => simp [bytes]
    | cons b r =>
      have lt : ∀ a b, byte a < byte b ↔ a < b := by decide
      have eq : ∀ a b, byte a = byte b ↔ a = b := by decide
      change byte a :: bytes l < byte b :: bytes r ↔ _
      rw [cons_lt_cons_iff,cons_lt_cons_iff,lt,eq,ih]

theorem bytes_le (k p) : bytes k ≤ bytes p ↔ k ≤ p := by
  rw [←Std.not_lt,←Std.not_lt,bytes_lt]

theorem bytes_prefix (k p) : bytes k <+: bytes p ↔ k <+: p := by
  induction k generalizing p with
  | nil => simp [bytes]
  | cons a l ih =>
    cases p with
    | nil => simp [bytes]
    | cons b r =>
      have eq : ∀ a b, byte a = byte b ↔ a = b := by decide
      change byte a :: bytes l <+: byte b :: bytes r ↔ _
      rw [cons_prefix_cons,cons_prefix_cons,eq,ih]

def cutAt (p : Key) (last : Option Key) (ks : Leaves) :=
  ks.flatMap fun k => if last = some k then splitLeaf p k else [k]

theorem cutAt_eq (free : Free ks) {last : Option Key}
    (found : ∀ k, last = some k → k ∈ ks ∧ bytes k ≤ bytes p)
    (best : ∀ k ∈ ks, bytes k ≤ bytes p → ∃ l, last = some l ∧ bytes k ≤ bytes l) :
    cutAt p last ks = cut (some p) ks := by
  apply congrArg List.flatten
  apply List.map_congr_left
  intro k mem
  by_cases owner : k <+: p
  · obtain ⟨l,hit,le⟩ := best k mem ((bytes_le ..).mpr owner.le)
    obtain ⟨here,ge⟩ := found _ hit
    have same := Std.le_antisymm ((bytes_le ..).mp le)
      (predecessor free mem owner _ here ((bytes_le ..).mp ge))
    subst l
    simp [hit]
  · simp [splitLeaf,owner]

private theorem cut_le (x e ks) : visits x (cut e ks) ≤ visits x ks := by
  rw [cut_visits]
  split <;> omega

theorem Free.nodup (free : Free ks) : ks.Nodup := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have head : visits k ks = 0 := by
      simpa [visits] using free k
    have tail : Free ks := by
      intro x
      have bound := free x
      rw [visits,List.countP_cons] at bound
      rw [visits]
      omega
    exact List.nodup_cons.mpr
      ⟨fun h => List.countP_eq_zero.mp head k h (List.isPrefixOf_iff_prefix.mpr List.prefix_rfl),
        ih tail⟩

theorem Free.cut (free : Free ks) (e) : Free (cut e ks) :=
  fun x => Nat.le_trans (cut_le ..) (free x)

theorem split_same (miss : ¬ k <+: p ∨ k = p) : splitLeaf p k = [k] := by
  rcases miss with h | rfl
  · simp [splitLeaf,h]
  · simp [splitLeaf,branch]

private theorem unchanged {e} (deep : places e ≤ x.length) (ks) :
    visits x (cut e ks) = visits x ks := by
  rw [cut_visits,if_neg]
  rintro ⟨p,rfl,h,ne⟩
  exact ne (h.eq_of_length_le deep)

private theorem compare {e} (hit : 0 < visits k (cut e ks)) (atX : k <+: x) :
    before e k = before e x := by
  cases e with
  | none => rfl
  | some p =>
    simp only [before,Option.all_some,decide_eq_decide]
    refine ⟨?_,Std.lt_of_le_of_lt atX.le⟩
    intro lt
    by_cases h : x < p
    · exact h
    have pre := LivePrefix.convex prefix_rfl atX (Std.le_of_lt lt) (Std.not_lt.mp h)
    have ne : k ≠ p := fun eq => (Std.lt_iff_le_and_not_ge.mp lt).2 (by rw [eq];exact Std.le_refl _)
    rw [cut_visits,if_pos ⟨p,rfl,pre,ne⟩] at hit
    contradiction

private theorem filtered (lo hi x ks) :
    visits x (remove lo hi ks) =
      if inside lo hi x then 0 else visits x (cut hi (cut lo ks)) := by
  let sliced := cut hi (cut lo ks)
  have eq : (remove lo hi ks).filter (·.isPrefixOf x) =
      sliced.filter (fun k => k.isPrefixOf x && !inside lo hi x) := by
    rw [remove,filter_filter]
    apply filter_congr
    intro k mem
    by_cases pre : k <+: x
    · have hit : 0 < visits k sliced :=
        countP_pos_iff.mpr ⟨k,mem,isPrefixOf_iff_prefix.mpr prefix_rfl⟩
      have prev := Nat.lt_of_lt_of_le hit (cut_le k hi (cut lo ks))
      simp [inside,compare hit pre,compare prev pre]
    · have no : k.isPrefixOf x = false := Bool.eq_false_iff.mpr (mt isPrefixOf_iff_prefix.mp pre)
      simp [no]
  rw [visits,countP_eq_length_filter,eq]
  cases h : inside lo hi x <;> simp [visits,countP_eq_length_filter,sliced]

theorem removed_le (lo hi x ks) : visits x (remove lo hi ks) ≤ visits x ks := by
  rw [filtered]
  split
  · omega
  · exact Nat.le_trans (cut_le ..) (cut_le ..)

theorem remove_free (lo hi) (free : Free ks) : Free (remove lo hi ks) :=
  fun x => Nat.le_trans (removed_le ..) (free x)

theorem monotone (lo hi x) {ks ls} (sub : visits x ks ≤ visits x ls) :
    visits x (remove lo hi ks) ≤ visits x (remove lo hi ls) := by
  simp only [filtered,cut_visits]
  split
  · omega
  split
  · omega
  split <;> omega

theorem removed {lo hi} (l : places lo ≤ x.length) (r : places hi ≤ x.length) (ks) :
    visits x (remove lo hi ks) = if inside lo hi x then 0 else visits x ks := by
  rw [filtered,unchanged r,unchanged l]

open BitTape

-- Every full-length address compares to a shorter binary endpoint
-- as if that endpoint were padded with zero bits on the right.
private theorem lexical (size : p.length ≤ x.length) :
    x < p ↔ number x < number p * 2^(x.length-p.length) := by
  induction p generalizing x with
  | nil => simp [number]
  | cons a as ih =>
    cases x with
    | nil => simp at size
    | cons b bs =>
      have fit : as.length ≤ bs.length := Nat.le_of_succ_le_succ size
      have hi := (canonical bs).1
      have top := Nat.mul_lt_mul_of_pos_right (canonical as).1
        (Nat.pow_pos (by decide : 0 < 2) (n:=bs.length-as.length))
      rw [←Nat.pow_add,Nat.add_sub_of_le fit] at top
      rw [cons_lt_cons_iff,ih fit,number_cons,number_cons,length_cons,length_cons,
        Nat.succ_sub_succ_eq_sub,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le fit]
      have lex : ∀ a b : Bool, a < b ↔ a.toNat < b.toNat := by decide
      rw [lex]
      cases b <;> cases a <;> simp <;> omega

private theorem before_iff {e} (size : places e ≤ x.length) :
    before e x = true ↔ number x < units x.length e := by
  cases e with
  | none => simp [before,units,places,(canonical x).1]
  | some p => simpa [before,units,places] using lexical (p:=p) (x:=x) size

theorem owned {α} {e : Observation α} (size : digits e ≤ x.length) :
    inside e.low e.high x = Exposure.owns (number x) (aligned x.length e) := by
  obtain ⟨l,r⟩ := Nat.max_le.mp size
  have flip : ∀ b : Bool, (!b) = true ↔ ¬ b = true := by decide
  rw [Bool.eq_iff_iff,inside,Bool.and_eq_true,flip,
    before_iff l,before_iff r,Exposure.owns,decide_eq_true_eq]
  simp [aligned]

#print axioms sibling
#print axioms bytes_lt
#print axioms bytes_prefix
#print axioms cutAt_eq
#print axioms owner_unique
#print axioms Free.nodup
#print axioms Free.cut
#print axioms split_same
#print axioms predecessor
#print axioms removed_le
#print axioms monotone
#print axioms remove_free
#print axioms removed
#print axioms owned
end No.FrontierCut
