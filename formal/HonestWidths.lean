import AffineWidth

/- The first pass is a completeness argument for accepted records.
   After encoding, only the actual byte capacities justify omissions. -/
namespace No.HonestWidths
open Record FirstFailure

def comparisons : Gate → Bool
  | .le .. | .lt .. => true
  | _ => false

-- Seed the forward pass with all literal upper comparisons and both
-- factors of a positive literal product. These implications only size
-- honest records. They never enter the plan or its residual scan.
def seed (slots : Cells) (b : Widths) (g : Gate) : Widths :=
  if comparisons g then next slots b g else
  match g with
  | .mul x y z =>
    match slots[z]? with
    | some (some (_+1)) => next slots (next slots b (.le x z)) (.le y z)
    | _ => b
  | _ => b

def caps (p : Plan) : Widths :=
  let slots := p.slots.toArray
  let start := p.gates.foldl (seed slots) (initial p.width slots)
  p.gates.foldl (next slots) start

@[macro_inline] def bytes (p : Plan) : Nat → Nat :=
  let t := caps p
  fun i => (get t i + 7) / 8

variable {p : Plan} {inputs xs : List Nat}

theorem factors {v : Values} {x y z : Nat} (ok : (Gate.mul x y z).holds v)
    (positive : 0 < v z) : v x ≤ v z ∧ v y ≤ v z := by
  change v x * v y = v z at ok
  rw [← ok] at positive ⊢
  exact ⟨Nat.le_of_dvd positive (Nat.dvd_mul_right ..),
    Nat.le_of_dvd positive (Nat.dvd_mul_left ..)⟩

private theorem seed_ok (binding : Binds p.slots inputs xs) {g : Gate} {b : Widths}
    (h : Bounded (values xs) b) (ok : g.holds (values xs)) :
    Bounded (values xs) (seed p.slots.toArray b g) := by
  unfold seed
  split
  · exact next_ok (p:=p) binding h ok
  split
  · simp only [List.getElem?_toArray]
    split
    · rename_i x y z k eq
      obtain ⟨left,right⟩ := factors ok (by rw [binding.literal eq]; exact Nat.succ_pos k)
      exact next_ok (p:=p) binding (next_ok (p:=p) binding h left) right
    · exact h
  · exact h

private theorem transfer (step : Widths → Gate → Widths)
    (safe : ∀ {b : Widths} {g : Gate}, Bounded (values xs) b →
      g.holds (values xs) → Bounded (values xs) (step b g)) (gs : List Gate)
    (ok : Accept gs (values xs)) (t : Widths) (bounded : Bounded (values xs) t) :
    Bounded (values xs) (gs.foldl step t) := by
  induction gs generalizing t with
  | nil => exact bounded
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    exact ih tail _ (safe bounded head)

theorem exponents (ready : prepare p inputs = some xs) (valid : check p inputs = true) :
    ∀ i, values xs i < 2^get (caps p) i := by
  obtain ⟨binding,_⟩ := prepare_iff.mp ready
  obtain ⟨ys,other,_,ok⟩ := check_iff.mp valid
  rw [← binding.unique other] at ok
  exact transfer (next _) (next_ok (p:=p) binding) _ ok _
    (transfer (seed _) (seed_ok (p:=p) binding) _ ok _ (initial_ok ready))

theorem honest (ready : prepare p inputs = some xs) (valid : check p inputs = true) :
    ∀ i, values xs i < 2^(8 * bytes p i) := by
  intro i
  apply Nat.lt_of_lt_of_le (exponents ready valid i)
  apply Nat.pow_le_pow_right (by decide)
  unfold bytes
  omega

private theorem seed_le (slots : Cells) (b : Widths) (g : Gate) (i : Nat) :
    get (seed slots b g) i ≤ get b i := by
  unfold seed
  split
  · exact next_le ..
  split
  · split
    · exact Nat.le_trans (next_le ..) (next_le ..)
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem shrinks (step : Widths → Gate → Widths)
    (le : ∀ b g i, get (step b g) i ≤ get b i) (gs : List Gate) (t : Widths) (i : Nat) :
    get (gs.foldl step t) i ≤ get t i := by
  induction gs generalizing t with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.le_trans (ih _) (le t g i)

theorem capped (p : Plan) (i : Nat) : bytes p i ≤ (p.width + 7) / 8 := by
  have upper : get (caps p) i ≤ p.width := by
    unfold caps
    apply Nat.le_trans (shrinks _ (next_le _) ..)
    apply Nat.le_trans (shrinks _ (seed_le _) ..)
    simp only [FirstFailure.get,initial,Array.getElem?_map]
    cases p.slots.toArray[i]? with
    | none => exact Nat.zero_le _
    | some x => cases x <;> simp [Nat.min_le_left]
  unfold bytes
  omega

-- Round up to whole bytes before sizing any affine expression. At
-- width zero the only possible retained value is zero.
@[macro_inline] def capacity (p : Plan) : Nat → Nat :=
  let counts := bytes p
  fun i => 8 * counts i

@[macro_inline] def allow (p : Plan) := AffineWidth.policy p (capacity p)

abbrev omitted (p : Plan) := AffinePartition.definitions p (allow p)
abbrev remaining (p : Plan) := AffinePartition.residuals p (allow p)

theorem fits (aligned : 8 ∣ p.width) (i : Nat) : capacity p i ≤ p.width := by
  have := capped p i
  change 8 * bytes p i ≤ p.width
  omega

/-- An encoding need only enforce capacities on the words it transmits.
    Neither the truth of any gate nor the bounds of omitted words are
    assumptions here. -/
theorem sized {b : Values} (aligned : 8 ∣ p.width)
    (literals : ∀ i k, p.slots[i]? = some (some k) → b i = k ∧ k < 2^p.width)
    (encoded : ∀ i, p.slots[i]? = some none → i ∉ (omitted p).map AffineTape.Def.z →
       b i < 2^(8 * bytes p i)) :
    AffineWidth.Sized p (capacity p) b := by
  refine ⟨literals,?_⟩
  intro i slot free
  rw [Nat.min_eq_right (fits aligned i)]
  exact encoded i slot free

theorem bounded {b : Values} (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (seed : AffineWidth.Sized p (capacity p) b) :
    ∀ i, i < p.slots.length → AffineTape.replay (omitted p) b i < 2^p.width :=
  AffineWidth.bounded_by scope seed

-- Applying the honest estimate of one bit to the omitted result at
-- wire 3 would wrongly drop the second equation. Replay from the byte
-- 255 instead yields 256 there. Multiplication would produce 65536.
private def late : Plan :=
  ⟨16,[none,some 1,some 256,none,none],
   [.add 0 1 3,.mul 2 3 4,.lt 0 2,.le 3 1]⟩

#guard check late [0,1,256] && (List.range 5).map (bytes late) == [1,1,2,1,2]
#guard (omitted late).map AffineTape.Def.z == [3] && remaining late == late.gates.drop 1
#guard
  let b := values [255,1,256,0,0]
  let v := AffineTape.replay (omitted late) b
  get (caps late) 3 == 1 && v 3 == 256 && v 2 * v 3 == 65536

-- The input below 2 still takes a full byte. For an arbitrary byte
-- multiplying by 512 can overflow, so the product has to be supplied.
#guard
  let p : Plan := ⟨16,[none,some 512,none,some 2],[.mul 0 1 2,.lt 0 3]⟩
  (List.range 4).map (bytes p) == [1,2,2,1] && remaining p == p.gates

-- Zero-byte private operands cannot remove a nonlinear row or turn
-- a private variable into a literal multiplier.
#guard
  let p : Plan := ⟨16,[none,some 0,none,none],[.mul 0 0 2,.le 0 1,.add 0 2 3]⟩
  (List.range 4).map (bytes p) == [0,0,0,0] && remaining p == [.mul 0 0 2,.le 0 1]

-- In the emitted 256-bit triangle plan the two legs use one byte
-- each and their squares use two. The sum of two arbitrary 16-bit
-- words fits the original width and need not be supplied.
#guard
  let p : Plan := ⟨256,[none,none,some 25,some 1,some 24,none,none,none,none],
    [.le 3 0,.le 0 4,.le 3 1,.le 1 4,.lt 0 1,.mul 2 2 5,.mul 0 0 6,
     .mul 1 1 7,.add 6 7 8,.eq 8 5]⟩
  check p [7,24,625,49,576,625] && check p [15,20,625,225,400,625] &&
    (List.range 9).map (bytes p) == [1,1,1,1,1,2,2,2,2] &&
    (AffineWidth.omitted p).map AffineTape.Def.z == [5] &&
    (omitted p).map AffineTape.Def.z == [5,8]

-- A later product constrains the earlier sum. Neither operand is
-- privileged, and repeated factors can update the same wire twice.
#guard
  let p : Plan := ⟨256,[none,none,none,some 256],[.add 0 1 2,.mul 0 1 3]⟩
  check p [1,256,257] && check p [256,1,257] && caps p == #[9,9,10,9]

#guard
  let p : Plan := ⟨256,[none,some 4],[.mul 0 0 1]⟩
  check p [2] && caps p == #[3,3]

-- A zero product allows either input to be arbitrarily wide.
-- A variable result supplies no literal bound.
#guard
  let p : Plan := ⟨256,[none,none,some 0],[.mul 0 1 2]⟩
  let big := 2^256 - 1
  check p [big,0] && check p [0,big] && caps p == #[256,256,0] &&
    caps {p with slots := [none,none,none]} == #[256,256,256]

#print axioms factors
#print axioms exponents
#print axioms honest
#print axioms capped
#print axioms fits
#print axioms sized
#print axioms bounded
end No.HonestWidths
