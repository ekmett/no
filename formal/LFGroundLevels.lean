import LFGround
import LFRelative
import LFRelativeAgenda

/- Assign a distance to each productive goal before building any
   proof term. A separate check covers every proposed height as well
   as every alternative, including cyclic and repeated rules. -/
namespace No.LFRelative.Ground
set_option autoImplicit false

namespace Levels

abbrev Table := Horn.Table

-- User keys follow three reserved atom indices. Open goals may
-- use three modes per key. The caller supplies the actual table size.
def propose (n : Nat) (rs : List Rule) (fuel : Nat) :=
  Horn.discover (fun r : Rule => some r.out) Rule.args Prod.snd (3*4099) n rs fuel

def rank (t : Table) (i : Nat) : Nat :=
  (t[i]?.join.map Horn.Discovery.height).getD 0

-- A missing premise blocks the application. The empty list has
-- maximum zero. Every occurrence is read, even for a repeated key.
def peak (rank : Nat → Option Nat) (needs : List Nat) : Option Nat :=
  needs.foldlM (fun prior i => return max prior (← rank i)) 0

def positive (level : Heights) (i : Nat) :=
  if 0 < level i then some (level i) else none

-- Every finite derivation bounds the proposed height from above.
def upper (level : Heights) (r : Rule) :=
  (peak (positive level) r.needs).all fun h =>
    decide (0 < level r.out ∧ level r.out ≤ h+1)

-- Each positive height has an actual rule whose children all have
-- smaller positive heights. Check only the cited rule by index.
def step (t : Table) (rs : Array Rule) (i : Nat) :=
  (t[i]?.join).all fun d =>
    (rs[d.reason]?).any fun r => r.out == i && viable (rank t) d.height r

def valid (t : Table) (rs : List Rule) :=
  let rows := rs.toArray
  (List.range t.size).all (fun i => step t rows i && rank t i ≤ t.size) &&
    rs.all (upper (rank t))

end Levels

def levels (n : Nat) (rs : List Rule) : Option Heights := do
  let t ← Levels.propose n rs allowance
  guard (t.size = n ∧ Levels.valid t rs)
  return Levels.rank t

#print axioms levels

namespace Levels

private theorem peak_from (rank : Nat → Option Nat) (xs : List Nat) (n k : Nat) :
    (∃ h ≤ k, xs.foldlM (fun prior i => return max prior (← rank i)) n = some h) ↔
      n ≤ k ∧ ∀ i ∈ xs, ∃ h ≤ k, rank i = some h := by
  induction xs generalizing n with
  | nil => simp
  | cons i xs ih =>
    cases atI : rank i with
    | none => simp [List.foldlM_cons,atI]
    | some v =>
      simp only [List.foldlM_cons,atI,Option.bind_eq_bind,Option.bind_some,
        Option.pure_def,List.forall_mem_cons,Option.some.injEq]
      simp only [Option.bind_eq_bind, Option.pure_def] at ih
      rw [ih]
      simp [Nat.max_le, and_assoc]

theorem peak_iff (rank : Nat → Option Nat) (xs : List Nat) (k : Nat) :
    (∃ h ≤ k, peak rank xs = some h) ↔ ∀ i ∈ xs, ∃ h ≤ k, rank i = some h := by
  simpa [peak] using peak_from rank xs 0 k

variable {t : Table} {rs : List Rule} {k h : Nat}

private theorem witness (ok : valid t rs) (pos : 0 < rank t k) :
    ∃ r ∈ rs, r.out = k ∧ viable (rank t) (rank t k) r := by
  have inside : k < t.size := by
    by_cases lt : k < t.size
    · exact lt
    simp [rank,Array.getElem?_eq_none (Nat.le_of_not_gt lt)] at pos
  have verified := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp ok).1 k (List.mem_range.mpr inside))).1
  cases atK : t[k]?.join with
  | none => simp [rank,atK] at pos
  | some d =>
    simp only [step,atK,Option.all_some,Option.any_eq_true,List.getElem?_toArray,
      Bool.and_eq_true,beq_iff_eq] at verified
    obtain ⟨r,slot,eq,hit⟩ := verified
    exact ⟨r,List.mem_of_getElem? slot,eq,by simpa [rank,atK] using hit⟩

private theorem estimate (ok : valid t rs) {r : Rule} (member : r ∈ rs)
    (met : ∀ j ∈ r.needs, 0 < rank t j ∧ rank t j ≤ h) :
    0 < rank t r.out ∧ rank t r.out ≤ h+1 := by
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r member
  have ready := (peak_iff (positive (rank t)) r.needs h).mpr (by
    intro j hj
    obtain ⟨pos,le⟩ := met j hj
    exact ⟨_,le,by simp [positive,pos]⟩)
  obtain ⟨m,small,hit⟩ := ready
  simp only [upper,hit,Option.all_some,decide_eq_true_eq] at checked
  exact ⟨checked.1,Nat.le_trans checked.2 (Nat.succ_le_succ small)⟩

-- The LF tree uses the original order and one subterm per occurrence.
-- No exchange or idempotence law for LF arguments is needed.
private theorem arguments {level : Heights} (terms :
    ∀ j, (∃ t, Derives rs j h t) ↔ 0 < level j ∧ level j ≤ h) (ks : List Nat) :
    (∃ ts, Args rs h ks ts) ↔ ∀ j ∈ ks, 0 < level j ∧ level j ≤ h := by
  induction ks with
  | nil => exact ⟨(by simp),fun _ => ⟨[],.nil⟩⟩
  | cons j ks ih =>
    rw [List.forall_mem_cons,← terms,← ih]
    constructor
    · rintro ⟨_,used⟩
      cases used with
      | cons arg more => exact ⟨⟨_,arg⟩,_,more⟩
    · rintro ⟨⟨_,arg⟩,_,more⟩
      exact ⟨_,.cons arg more⟩

theorem exact (ok : valid t rs) : Ranks rs (rank t) := by
  intro i h
  induction h generalizing i with
  | zero =>
    constructor
    · rintro ⟨_,hit⟩; cases hit
    · omega
  | succ h ih =>
    constructor
    · rintro ⟨_,hit⟩
      cases hit with
      | node mem proof => exact estimate ok mem ((arguments ih _).mp ⟨_,proof⟩)
    · rintro ⟨pos,small⟩
      obtain ⟨r,mem,eq,ready⟩ := witness ok pos
      have use := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2
      obtain ⟨ts,proof⟩ := (arguments ih r.needs).mpr fun j hj => by
        have := of_decide_eq_true (use j hj)
        omega
      rw [← eq]
      exact ⟨_,.node mem proof⟩

end Levels

theorem levels_ok {n : Nat} {rs : List Rule} {level : Heights}
    (ok : levels n rs = some level) : Ranks rs level := by
  unfold levels at ok
  obtain ⟨t,hit,next⟩ := Option.bind_eq_some_iff.mp ok
  simp [Option.bind_eq_some_iff,guard] at next
  exact next.2 ▸ Levels.exact next.1.2

variable {n : Nat} {rs : List Rule} {level : Heights}

theorem levels_bound (ok : levels n rs = some level) (i : Nat) : level i ≤ n := by
  unfold levels at ok
  obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp ok
  simp [Option.bind_eq_some_iff,guard] at next
  obtain ⟨⟨rfl,h⟩,rfl⟩ := next
  by_cases inside : i < t.size
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 i (List.mem_range.mpr inside))).2
  · simp [Levels.rank,Array.getElem?_eq_none (Nat.le_of_not_gt inside)]

theorem levels_least (ok : levels n rs = some level) (i : Nat) :
    0 < level i ↔ (∃ t, Derives rs i (level i) t) ∧
      ∀ h t, Derives rs i h t → level i ≤ h := by
  constructor
  · intro pos
    exact ⟨(levels_ok ok i _).mpr ⟨pos,Nat.le_refl _⟩,
      fun h t term => ((levels_ok ok i h).mp ⟨t,term⟩).2⟩
  · exact fun h => ((levels_ok ok i _).mp h.1).1

theorem levels_missing (ok : levels n rs = some level) (i : Nat) :
    level i = 0 ↔ ¬ ∃ h t, Derives rs i h t := by
  constructor
  · rintro zero ⟨h,t,term⟩
    have := ((levels_ok ok i h).mp ⟨t,term⟩).1
    omega
  · intro none
    exact Nat.eq_zero_of_not_pos fun pos => none ⟨_,((levels_least ok i).mp pos).1⟩

#print axioms Levels.peak_iff
#print axioms Levels.exact
#print axioms levels_ok
#print axioms levels_bound
#print axioms levels_least
#print axioms levels_missing

-- The first route to 5 uses a repeated prerequisite. A shorter one
-- comes later in declaration order. Only the cycle through 3 is seeded.
#guard Id.run do
  let rs : List Rule := [
    ⟨10,[(.one,4),(.zero,4)],5⟩,⟨11,[(.many,3)],4⟩,⟨12,[(.one,4)],3⟩,
    ⟨13,[(.one,6)],7⟩,⟨14,[(.one,7)],6⟩,⟨15,[],3⟩,
    ⟨16,[(.one,3)],5⟩,⟨17,[(.one,4),(.many,3),(.zero,4)],1⟩]
  let some level := levels 18 rs | return false
  return [3,4,5,6,7,1].map level == [1,2,2,0,0,3]

-- An invented seed, a missed seed and a non-minimal rank all fail
-- the certificate check independently of the queue implementation.
#guard !Levels.valid #[some ⟨1,0⟩] [⟨3,[(.zero,0)],0⟩]
#guard !Levels.valid #[none] [⟨3,[],0⟩]
#guard !Levels.valid #[none,some ⟨2,0⟩] [⟨3,[],1⟩]
#guard (Levels.propose 1 [⟨3,[(.one,0),(.many,0)],0⟩] 5).isNone
#guard (levels 1 [⟨3,[(.one,1)],0⟩]).isNone
end No.LFRelative.Ground
