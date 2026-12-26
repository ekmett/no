import AffineWidth

/- The first pass is a completeness argument for accepted records.
   After encoding, only the actual byte capacities justify omissions. -/
namespace No.HonestWidths
open Record FirstFailure

def comparisons : Gate → Bool
  | .le .. | .lt .. => true
  | _ => false

-- Start with all literal upper comparisons, including those appearing
-- after their uses. Then propagate through the original gates in order.
def caps (p : Plan) : Widths :=
  let slots := p.slots.toArray
  let start := (p.gates.filter comparisons).foldl (next slots) (initial p.width slots)
  p.gates.foldl (next slots) start

@[macro_inline] def bytes (p : Plan) : Nat → Nat :=
  let t := caps p
  fun i => (get t i + 7) / 8

variable {p : Plan} {inputs xs : List Nat}

private theorem transfer (binding : Binds p.slots inputs xs) (gs : List Gate)
    (ok : Accept gs (values xs)) (t : Widths) (bounded : Bounded (values xs) t) :
    Bounded (values xs) (gs.foldl (next p.slots.toArray) t) := by
  induction gs generalizing t with
  | nil => exact bounded
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    exact ih tail _ (next_ok (p := p) binding bounded head)

theorem exponents (ready : prepare p inputs = some xs) (valid : check p inputs = true) :
    ∀ i, values xs i < 2^get (caps p) i := by
  obtain ⟨binding,_⟩ := prepare_iff.mp ready
  obtain ⟨ys,other,_,ok⟩ := check_iff.mp valid
  rw [← binding.unique other] at ok
  exact transfer (p := p) binding p.gates ok _ (transfer (p := p) binding
    (p.gates.filter comparisons) (fun g hg => ok g (List.mem_filter.mp hg).1) _ (initial_ok ready))

theorem honest (ready : prepare p inputs = some xs) (valid : check p inputs = true) :
    ∀ i, values xs i < 2^(8 * bytes p i) := by
  intro i
  apply Nat.lt_of_lt_of_le (exponents ready valid i)
  apply Nat.pow_le_pow_right (by decide)
  unfold bytes
  omega

private theorem shrinks (slots : Cells) (gs : List Gate) (t : Widths) (i : Nat) :
    get (gs.foldl (next slots) t) i ≤ get t i := by
  induction gs generalizing t with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.le_trans (ih _) (next_le slots t g i)

theorem capped (p : Plan) (i : Nat) : bytes p i ≤ (p.width + 7) / 8 := by
  have upper : get (caps p) i ≤ p.width := by
    unfold caps
    apply Nat.le_trans (shrinks ..)
    apply Nat.le_trans (shrinks ..)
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

#print axioms exponents
#print axioms honest
#print axioms capped
#print axioms fits
#print axioms sized
#print axioms bounded
end No.HonestWidths
