import AffineWidth
import WidthFlow

/- Saturate facts that hold on every accepted natural assignment.
   After encoding, only the actual byte capacities justify omissions. -/
namespace No.HonestWidths
open Record FirstFailure
open WidthFlow (Fact read solve)

def comparisons : Gate → Bool
  | .le .. | .lt .. => true
  | _ => false

-- Preserve the exact exponent of k-1 for x < k. A bit width alone
-- loses this distinction when the literal k is a power of two.
def seed (slots : Cells) (b : Widths) (g : Gate) : Widths :=
  if comparisons g then next slots b g else b

def start (p : Plan) : Array Fact :=
  let slots := p.slots.toArray
  let bits := p.gates.foldl (seed slots) (initial p.width slots)
  slots.mapIdx fun i slot => ⟨get bits i,slot.getD 0 != 0⟩

def facts (p : Plan) := solve p (start p)

def caps (p : Plan) : Widths := (facts p).map Fact.bits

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

private theorem seed_ok (binding : Binds p.slots inputs xs) (gs : List Gate)
    (ok : Accept gs (values xs)) (t : Widths) (h : Bounded (values xs) t) :
    Bounded (values xs) (gs.foldl (seed p.slots.toArray) t) := by
  induction gs generalizing t with
  | nil => exact h
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    apply ih tail
    unfold seed
    split
    · exact next_ok (p:=p) binding h head
    · exact h

theorem start_size (p : Plan) : (start p).size = p.slots.toArray.size := Array.size_mapIdx

theorem initial_facts (ready : prepare p inputs = some xs) (ok : Accept p.gates (values xs)) :
    ∀ i, (read (start p) i).Holds (values xs i) := by
  have binding := (prepare_iff.mp ready).1
  have bits := seed_ok (p:=p) binding _ ok _ (initial_ok ready)
  intro i
  simp only [WidthFlow.read,start,Array.getElem?_mapIdx,List.getElem?_toArray]
  cases slot : p.slots[i]? with
  | none =>
    have empty : xs[i]? = none := List.getElem?_eq_none (by
      rw [binding.width]; exact List.getElem?_eq_none_iff.mp slot)
    simp [Fact.Holds,values,empty]
  | some cell =>
    refine ⟨bits i,?_⟩
    cases cell with
    | none => simp
    | some k => simp [binding.literal slot]; omega

theorem sound (ready : prepare p inputs = some xs) (valid : check p inputs = true) :
    ∀ i, (read (facts p) i).Holds (values xs i) := by
  obtain ⟨ys,other,_,ok⟩ := check_iff.mp valid
  rw [← (prepare_iff.mp ready).1.unique other] at ok
  exact WidthFlow.sound ok (initial_facts ready ok)

theorem get_caps (p : Plan) (i : Nat) : get (caps p) i = (read (facts p) i).bits := by
  simp only [FirstFailure.get,caps,Array.getElem?_map,WidthFlow.read]
  cases (facts p)[i]? <;> rfl

theorem exponents (ready : prepare p inputs = some xs) (valid : check p inputs = true) :
    ∀ i, values xs i < 2^get (caps p) i := by
  intro i
  rw [get_caps]
  exact (sound ready valid i).1

theorem honest (ready : prepare p inputs = some xs) (valid : check p inputs = true) :
    ∀ i, values xs i < 2^(8 * bytes p i) := by
  intro i
  apply Nat.lt_of_lt_of_le (exponents ready valid i)
  apply Nat.pow_le_pow_right (by decide)
  unfold bytes
  omega

private theorem shrinks (slots : Cells) (gs : List Gate) (t : Widths) (i : Nat) :
    get (gs.foldl (seed slots) t) i ≤ get t i := by
  induction gs generalizing t with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    apply Nat.le_trans (ih _)
    unfold seed
    split
    · exact next_le ..
    · exact Nat.le_refl _

theorem initial_cap (p : Plan) (i : Nat) : (read (start p) i).bits ≤ p.width := by
  simp only [WidthFlow.read,start,Array.getElem?_mapIdx]
  cases h : p.slots.toArray[i]? with
  | none => exact Nat.zero_le _
  | some cell =>
    apply Nat.le_trans (shrinks _ _ _ _)
    simp only [FirstFailure.get,initial,Array.getElem?_map,h]
    cases cell <;> simp [Nat.min_le_left]

theorem capped (p : Plan) (i : Nat) : bytes p i ≤ (p.width + 7) / 8 := by
  have cap := Nat.le_trans (WidthFlow.refines p (start p) i).1 (initial_cap p i)
  unfold bytes
  rw [get_caps,facts]
  omega

-- The result is the least strengthening of the literal seed that
-- obeys every transfer rule. Duplicates and contradictory gates need
-- no separate case. There need not be any satisfying assignment.
theorem fixed (p : Plan) :
    (facts p).size = p.slots.length ∧
    WidthFlow.Closed p (read (facts p)) ∧
    (∀ i, (read (facts p) i).Refines (read (start p) i)) ∧
    ∀ c, WidthFlow.Closed p c → (∀ i, (c i).Refines (read (start p) i)) →
      ∀ i, (c i).Refines (read (facts p) i) := by
  obtain ⟨size,stable⟩ := WidthFlow.terminal p (start_size p)
  exact ⟨by simpa only [facts,start_size,List.size_toArray] using size,
    stable,WidthFlow.refines p (start p),fun _ a b => WidthFlow.least a b⟩

-- Exclude the initial comparison scan. Charge all repeated gate IDs
-- during propagation. Every strict decrease or newly known positive
-- value can wake a wire's incidence list at most once per rank unit.
theorem visits (p : Plan) :
    ∃ n ≤ p.gates.length * (1 + 3*(p.width+1)),
      WidthFlow.Visits p.slots.toArray p.gates.toArray (WidthFlow.index p) (start p)
        (List.range p.gates.length) (facts p) n := by
  apply WidthFlow.bounded
  intro f hf
  obtain ⟨i,eq⟩ := Array.mem_iff_getElem?.mp hf
  have h := initial_cap p i
  rw [WidthFlow.read,eq,Option.getD_some] at h
  unfold Fact.rank
  split <;> omega

-- The seed is a meet of upper literal bounds. Its order therefore
-- cannot affect the least closed table, even on an inconsistent plan.
private theorem seeding (slots : Cells) (g : Gate) :
    (∀ b, seed slots b g = b) ∨ ∃ i k, ∀ b, seed slots b g = narrow slots b i k := by
  cases g <;> simp only [seed,comparisons,next,↓reduceIte] <;> try exact .inl (fun _ => rfl)
  all_goals split <;> first | exact .inl (fun _ => rfl) | exact .inr ⟨_,_,fun _ => rfl⟩

private theorem commute (slots : Cells) (g h : Gate) (b : Widths) :
    seed slots (seed slots b g) h = seed slots (seed slots b h) g := by
  rcases seeding slots g with id|⟨i,n,left⟩
  · simp only [id]
  rcases seeding slots h with id|⟨j,m,right⟩
  · simp only [id]
  rw [left,right,right,left]
  apply Array.ext_getElem?
  intro t
  simp only [narrow]
  split <;> split <;> simp only [FirstFailure.get,Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
  all_goals grind

theorem canonical (p : Plan) {gs : List Gate} (order : p.gates.Perm gs) :
    facts {p with gates := gs} = facts p := by
  let q := {p with gates := gs}
  have same : start q = start p := by
    have eq := order.foldl_eq' (f:=seed p.slots.toArray)
      (fun g _ h _ => commute _ g h) (initial p.width p.slots.toArray)
    simp only [q,start,eq]
  have a := fixed p
  have b := fixed q
  have left := a.2.2.2 (read (facts q)) (fun g h => b.2.1 g (order.subset h))
    (by rw [← same]; exact b.2.2.1)
  have right := b.2.2.2 (read (facts p)) (fun g h => a.2.1 g (order.symm.subset h))
    (by rw [same]; exact a.2.2.1)
  change facts q = facts p
  apply Array.ext (b.1.trans a.1.symm)
  intro i hi hj
  have l := left i
  have r := right i
  simp only [WidthFlow.read,Array.getElem?_eq_getElem hi,
    Array.getElem?_eq_getElem hj,Option.getD_some] at l r
  suffices ∀ u v : Fact, u.Refines v → v.Refines u → u = v from this _ _ l r
  rintro ⟨x,a⟩ ⟨y,b⟩ l r
  rw [Fact.mk.injEq]
  exact ⟨Nat.le_antisymm l.1 r.1,Bool.eq_iff_iff.mpr ⟨r.2,l.2⟩⟩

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
  check p [2] && caps p == #[2,3]

-- A zero product allows either input to be arbitrarily wide.
-- A variable result supplies no literal bound.
#guard
  let p : Plan := ⟨256,[none,none,some 0],[.mul 0 1 2]⟩
  let big := 2^256 - 1
  check p [big,0] && check p [0,big] && caps p == #[256,256,0] &&
    caps {p with slots := [none,none,none]} == #[256,256,256]

#print axioms canonical
#print axioms fixed
#print axioms visits
#print axioms sound
#print axioms factors
#print axioms exponents
#print axioms honest
#print axioms capped
#print axioms fits
#print axioms sized
#print axioms bounded
end No.HonestWidths
