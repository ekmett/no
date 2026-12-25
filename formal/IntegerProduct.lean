import IntegerPool
import ProductRows

/- Public integer multiplication shares add/sub's live-word and
   store contract. The variable-width loop cannot overflow its
   scratch. Inline multiplication can fail either on the high end
   of the array or on a reserved address pattern. -/
namespace No.WordPool.Arithmetic
open AnswerKey ProductRows

def multiply (x y : Magnitude) : Option Magnitude := do
  if x.isEmpty || y.isEmpty then return []
  let ds ← product false 32 (x.length + y.length) (x.map UInt32.toNat) (y.map UInt32.toNat)
  return normalize (ds.map Nat.toUInt32)

theorem multiply_ok (x y : Magnitude) :
    ∃ out, multiply x y = some out ∧ (Digits.pooled out).Valid ∧
      number out = number x * number y := by
  by_cases empty : x = [] ∨ y = []
  · rcases empty with rfl|rfl <;>
      exact ⟨[],by simp [multiply],by simp [Digits.Valid,LimbOrder.Trimmed],
        by simp [number,Digits.magnitude,Limbs.value]⟩
  obtain ⟨ds,done,_,ok,same⟩ := unrestricted (w:=32) (fit x) (fit y)
  rw [List.length_map,List.length_map] at done
  have skip : (x.isEmpty || y.isEmpty) = false := by simpa using empty
  refine ⟨normalize (ds.map Nat.toUInt32),by simp [multiply,skip,done],(normalized _).1,?_⟩
  exact (normalized _).2.trans (by rw [magnitude,cast32 ok]; exact same)

def wordProduct (a b : Word) : Option Word := do
  let ds ← product true 64 4 (a.map UInt64.toNat) (b.map UInt64.toNat)
  let w := ds.map Nat.toUInt64
  if escaped w then none else some w

variable {h : Hash} {s : Store} {a b : Word} {x y : Cell}

theorem wordProduct_ok (sa : a.length = 4) :
    InlineResult (value a * value b) (wordProduct a b) := by
  have law := product_ok true (w:=64) (fit64 a) (fit64 b) (n:=4) (by simp [sa])
  rw [wordProduct]
  cases done : product true 64 4 (a.map UInt64.toNat) (b.map UInt64.toNat) with
  | none =>
    rw [done,Result] at law
    change 2^256 ≤ value a * value b at law
    exact Nat.le_trans (Nat.sub_le ..) law
  | some ds =>
    rw [done,Result] at law
    obtain ⟨size,ok,eq⟩ := law
    have fixed : (ds.map Nat.toUInt64).length = 4 := (List.length_map ..).trans size
    have exact : value (ds.map Nat.toUInt64) = value a * value b := by
      change Limbs.value radix _ = _
      rw [cast64 ok]
      exact eq
    simp only [bind,Option.bind]
    split
    · next bad => exact exact ▸ (reserved fixed).mp bad
    · next good => exact ⟨fixed,Bool.eq_false_iff.mpr good,exact⟩

private def slow (h : Hash) (s : Store) (a b : Word) : Option (Word × Store) := do
  let x ← read s.values a false
  let y ← read s.values b false
  let n ← multiply (unpack x) (unpack y)
  return s.assign h n (negative x != negative y)

private theorem slow_eq (live : History h s)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) :
    slow h s a b = some (issue h s (x.value*y.value)) := by
  obtain ⟨z,made,valid,eq⟩ := multiply_ok (unpack x) (unpack y)
  have left := (unpack_ok (live.canonical ra)).2
  have right := (unpack_ok (live.canonical rb)).2
  have same : integer z (negative x != negative y) = x.value*y.value := by
    rw [← left,← right]
    cases negative x <;> cases negative y <;> simp [integer,eq,Int.neg_mul,Int.mul_neg]
  rw [slow,ra,rb]
  simp only [bind,Option.bind,pure,made,assign_eq h s valid,same]

def mul (h : Hash) (s : Store) (a b : Word) : Option (Word × Store) :=
  if a = single 0 ∨ b = single 0 then some (single 0,s)
  else if b = single 1 then some (a,s)
  else if a = single 1 then some (b,s)
  else if !escaped a && !escaped b then
    match wordProduct a b with
    | some v => some (v,s)
    | none => slow h s a b
  else slow h s a b

theorem mul_eq (live : History h s) (room : s.values.size < radix)
    (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) :
    mul h s a b = some (issue h s (x.value * y.value)) := by
  rw [mul]
  split
  · next zero =>
    have clear : x.value * y.value = 0 := by
      rcases zero with rfl|rfl
      · simp [single_value ra]
      · simp [single_value rb]
    rw [clear]
    exact congrArg some (immediate live room (a:=single 0) rfl rfl).symm
  split
  · next one =>
    subst b
    simp [single_value rb,reuse live room sa ra]
  split
  · next one =>
    subst a
    simp [single_value ra,reuse live room sb rb]
  split
  · next both =>
    cases result : wordProduct a b with
    | none => exact slow_eq live ra rb
    | some v =>
      have ok := wordProduct_ok sa (b:=b)
      rw [result,InlineResult] at ok
      obtain ⟨width,plain,eq⟩ := ok
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at both
      rw [plain_value ra both.1,plain_value rb both.2,← Int.natCast_mul,
        ← eq,immediate live room width plain]
  · exact slow_eq live ra rb

#print axioms multiply_ok
#print axioms wordProduct_ok
#print axioms mul_eq
end No.WordPool.Arithmetic
