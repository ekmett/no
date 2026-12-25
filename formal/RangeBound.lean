import DyadicExposure

/- Endpoint reconstruction after range renormalization. Read a prefix
   of already emitted bits, the next leading bit, its deferred complements
   and the remaining 31 low bits in most-significant order. -/
namespace No.RangeBound
open BitTape DyadicExposure

private def lower (bits : List Bool) : Endpoint :=
  some (bits.reverse.dropWhile (!·)).reverse

-- Add one to the word encoding high-1. Trailing ones disappear,
-- and carrying past the whole word uses the upper-one sentinel.
private def upper (bits : List Bool) : Endpoint :=
  match bits.reverse.dropWhile id with
  | [] => none
  | _::rest => some (rest.reverse ++ [true])

private theorem snoc (xs : List Bool) (b : Bool) :
    number (xs ++ [b]) = 2 * number xs + b.toNat := by
  rw [number,List.foldl_append]
  rfl

private theorem lower_ok (bits) :
    places (lower bits) ≤ bits.length ∧ units bits.length (lower bits) = number bits := by
  rw [←List.reverse_reverse bits]
  induction bits.reverse with
  | nil => simp [lower,places,units,number]
  | cons b bs ih =>
    rw [List.reverse_cons,List.length_append,List.length_singleton]
    cases b
    · have eq : lower (bs.reverse ++ [false]) = lower bs.reverse := by
        simp [lower]
      rw [eq,at_more ih.1 1,ih.2,snoc]
      simp at ih ⊢; omega
    · simp [lower,places,units]

private theorem upper_ok (bits) :
    places (upper bits) ≤ bits.length ∧ units bits.length (upper bits) = number bits + 1 := by
  rw [←List.reverse_reverse bits]
  induction bits.reverse with
  | nil => simp [upper,places,units,number]
  | cons b bs ih =>
    rw [List.reverse_cons,List.length_append,List.length_singleton]
    cases b
    · simp [upper,places,units,snoc]
    · have eq : upper (bs.reverse ++ [true]) = upper bs.reverse := by simp [upper]
      rw [eq,at_more ih.1 1,ih.2,snoc]
      simp at ih ⊢; omega

private theorem leading (b : Bool) (xs) :
    number (b::xs) = b.toNat * 2^xs.length + number xs := by
  rw [number,List.foldl_cons,start_value]
  simp [push]

private theorem padding (n : Nat) :
    number (List.replicate n false) = 0 ∧ number (List.replicate n true) + 1 = 2^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    simp only [List.replicate_succ,leading,List.length_replicate,Nat.pow_succ]
    simp; omega

private def word (emitted : List Bool) (deferred v : Nat) :=
  let bit := decide (2^31 ≤ v)
  emitted ++ ((bit :: List.replicate deferred (!bit)) ++ encode 31 (v % 2^31))

private theorem length (emitted deferred v) :
    (word emitted deferred v).length = 32 + emitted.length + deferred := by
  simp [word,encode_length]; omega

private theorem append (as bs) :
    number (as ++ bs) = number as * 2^bs.length + number bs := by
  rw [number,List.foldl_append,start_value]
  rfl

-- Both half cases have one common translation, including all the
-- middle-half shifts. The local coordinate still advances by one.
private theorem translated (emitted deferred) {v} (ok : v < 2^32) :
    number (word emitted deferred v) =
      number emitted * 2^(deferred+32) + (2^deferred-1)*2^31 + v := by
  have pad := padding deferred
  have bound : v % 2^31 < 2^31 := Nat.mod_lt v (by decide)
  rw [word]
  simp only [append,List.length_append,List.length_cons,List.length_replicate,
    encode_length,decode bound,leading]
  by_cases half : 2^31 ≤ v
  · have rem : v % 2^31 = v - 2^31 := by omega
    simp [half,rem,pad.1,Nat.add_assoc]
    omega
  · simp [half,Nat.mod_eq_of_lt (show v < 2^31 by omega),Nat.add_assoc]
    omega

def observation {α : Type} (emitted : List Bool) (deferred lo hi : Nat)
    (answer : Option α) : Observation α :=
  ⟨lower (word emitted deferred lo),upper (word emitted deferred (hi-1)),answer⟩

theorem callback {α : Type} {lo hi : Nat} (live : lo < hi) (bound : hi ≤ 2^32)
    (emitted deferred) (answer : Option α) :
    let d := 32 + emitted.length + deferred
    let e := observation emitted deferred lo hi answer
    digits e ≤ d ∧ (aligned d e).width = hi - lo := by
  have left := lower_ok (word emitted deferred lo)
  have right := upper_ok (word emitted deferred (hi-1))
  rw [length] at left right
  refine ⟨Nat.max_le.mpr ⟨left.1,right.1⟩,?_⟩
  simp only [aligned,observation,Exposure.Path.width,left.2,right.2,
    translated emitted deferred (v:=lo) (by omega),
    translated emitted deferred (v:=hi-1) (by omega)]
  omega

-- Equality of the callback's width/depth pair and the displayed
-- interval at any precision sufficient for both of its endpoints.
theorem mass {α : Type} {lo hi : Nat} (live : lo < hi) (bound : hi ≤ 2^32)
    (emitted deferred) (answer : Option α) {depth}
    (ok : digits (observation emitted deferred lo hi answer) ≤ depth) :
    (aligned depth (observation emitted deferred lo hi answer)).width *
      2^(32 + emitted.length + deferred) = (hi-lo)*2^depth := by
  obtain ⟨sized,exact⟩ := callback live bound emitted deferred answer
  rw [same_width ok sized,exact]

-- A carry past all ones closes the unit interval. Two deferred
-- complements then place a full local window inside a finer prefix.
#guard Id.run do
  let root := observation [] 0 0 (2^32) (some ())
  let middle := observation [true] 2 0 (2^32) (some ())
  return root.low == some [] && root.high.isNone &&
    middle.low == some [true,false,true,true] && middle.high == some [true,true,false,true]

#print axioms mass
#print axioms callback
end No.RangeBound
