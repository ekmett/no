import RangeBound

/- The decoder keeps all possible completions of the consumed bits
   in [a,b), inside its current local interval [low,high). A step
   may only split this entire window, or renormalize both intervals
   by the same translation and doubling. -/
namespace No.RangeBound
open BitTape

structure Window where
  low : Nat
  high : Nat
  a : Nat
  b : Nat
  emitted : Nat
  deferred : Nat
  deriving BEq, Repr

namespace Window
abbrev Bits := List Bool

def root : Window := ⟨0,2^32,0,2^32,0,0⟩
def depth (w : Window) := 32+w.emitted+w.deferred
def origin (w : Window) (bs : Bits) := offset (bs.take w.emitted) w.deferred

structure Valid (w : Window) (bs : Bits) : Prop where
  bounds : w.low ≤ w.a ∧ w.a < w.b ∧ w.b ≤ w.high ∧ w.high ≤ 2^32
  room : bs.length ≤ w.depth
  lower : w.origin bs+w.a = number bs * 2^(w.depth-bs.length)
  upper : w.origin bs+w.b = (number bs+1) * 2^(w.depth-bs.length)

theorem start : root.Valid [] := by exact ⟨by decide,by decide,rfl,rfl⟩

variable {w : Window} {bs : Bits}

theorem Valid.width (ok : w.Valid bs) :
    w.b-w.a = 2^(w.depth-bs.length) := by
  have pos : 0 < 2^(w.depth-bs.length) := Nat.pow_pos (by decide)
  have left := ok.lower
  have right := ok.upper
  rw [Nat.add_mul,Nat.one_mul] at right
  omega

private theorem depth_bound (ok : w.Valid bs) {k} (fit : w.b-w.a ≤ 2^k) :
    w.depth ≤ bs.length+k := by
  by_cases le : w.depth-bs.length ≤ k
  · omega
  have gt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_not_ge le)
  rw [←ok.width] at gt
  omega

theorem Valid.committed (ok : w.Valid bs) :
    w.emitted+w.deferred ≤ bs.length := by
  have bound := ok.bounds
  have cap := depth_bound ok (k:=32) (by omega)
  unfold depth at cap
  omega

private theorem leading {d n} (used : n ≤ bs.length) (size : bs.length ≤ d) :
    ∃ r, r < 2^(d-n) ∧ number bs * 2^(d-bs.length) = number (bs.take n) * 2^(d-n) + r := by
  have split := number_append (bs.take n) (bs.drop n)
  rw [List.take_append_drop,List.length_drop] at split
  have length : bs.length-n + (d-bs.length) = d-n := by omega
  have less := Nat.mul_lt_mul_of_pos_right (canonical (bs.drop n)).1
    (Nat.pow_pos (by decide : 0 < 2) (n:=d-bs.length))
  rw [List.length_drop,←Nat.pow_add,length] at less
  exact ⟨_,less,by rw [split,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,length]⟩

def shift (w : Window) : Option Nat :=
  if w.high ≤ 2^31 then some 0
  else if 2^31 ≤ w.low then some (2^31)
  else if 2^30 ≤ w.low ∧ w.high ≤ 3*2^30 then some (2^30)
  else none

def move (w : Window) (base : Nat) : Window :=
  ⟨(w.low-base)*2,(w.high-base)*2,(w.a-base)*2,(w.b-base)*2,
    if base = 2^30 then w.emitted else w.emitted+1+w.deferred,
    if base = 2^30 then w.deferred+1 else 0⟩

theorem depth_move (w : Window) (base : Nat) :
    (w.move base).depth = w.depth+1 := by
  simp only [depth,move]
  split <;> omega

private theorem offset_factor (bits : Bits) (n) :
    ∃ x, offset bits n = x*2^31 := by
  refine ⟨number bits*2^n*2 + (2^n-1),?_⟩
  rw [offset,Nat.pow_add,←Nat.mul_assoc,Nat.add_mul]
  omega

private theorem at_zero (xs : Bits) : offset xs 0 = number xs * 2^32 := by
  simp [offset]

-- If a half was selected, both ends of the known window justify
-- emitting the leading bit and all of its deferred complements.
private theorem flushed (ok : w.Valid bs) {base}
    (endPt : base = 0 ∨ base = 2^31)
    (left : base ≤ w.low) (right : w.high ≤ base + 2^31) :
    (w.move base).origin bs = (w.origin bs+base)*2 := by
  have fits := ok.bounds
  have n := depth_bound ok (k:=31) (by omega)
  let used := w.emitted+1+w.deferred
  have enough : used ≤ bs.length := by unfold depth at n; unfold used; omega
  have len : w.depth-used = 31 := by unfold depth used;omega
  have carried := leading enough ok.room
  rw [←ok.lower,len] at carried
  obtain ⟨x,key⟩ := offset_factor (bs.take w.emitted) w.deferred
  change w.origin bs = x*2^31 at key
  obtain ⟨r,small,total⟩ := carried
  have eq : number (bs.take used)*2^32 = (w.origin bs+base)*2 := by omega
  have normal : base ≠ 2^30 := by omega
  simp only [origin,move,if_neg normal]
  change offset (bs.take used) 0 = (w.origin bs+base)*2
  exact (at_zero _).trans eq

private theorem middle (w : Window) (bs : Bits) :
    (w.move (2^30)).origin bs = (w.origin bs+2^30)*2 := by
  have nz := Nat.pow_pos (n:=w.deferred) (by decide : 0 < 2)
  simp only [origin,move,if_true,offset]
  rw [show w.deferred+1+32 = w.deferred+32+1 by omega,
    Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
  omega

variable {base : Nat}

theorem moved (ok : w.Valid bs) (step : w.shift = some base) :
    (w.move base).Valid bs ∧
      (w.move base).origin bs+(w.move base).low = (w.origin bs+w.low)*2 ∧
      (w.move base).origin bs+(w.move base).high = (w.origin bs+w.high)*2 := by
  have bounds := ok.bounds
  have fits : base ≤ w.low ∧ w.high ≤ base+2^31 := by
    unfold shift at step
    grind
  have value : (w.move base).origin bs = (w.origin bs+base)*2 := by
    by_cases mid : base = 2^30
    · subst base;exact middle ..
    apply flushed ok _ fits.1 fits.2
    unfold shift at step
    grind
  have room := ok.room
  have delta : (w.move base).depth - bs.length = w.depth-bs.length+1 := by rw [depth_move]; omega
  refine ⟨⟨?_,by rw [depth_move];omega,?_,?_⟩,?_,?_⟩
  · simp [move];omega
  · rw [value,delta,Nat.pow_succ,←Nat.mul_assoc,←ok.lower]
    simp only [move];omega
  · rw [value,delta,Nat.pow_succ,←Nat.mul_assoc,←ok.upper]
    simp only [move];omega
  · rw [value];simp only [move];omega
  · rw [value];simp only [move];omega

-- Each iteration doubles a positive width bounded by the 32-bit
-- window. The structural limit below therefore cannot cut off a live
-- normalization loop. It does not charge the decoder another bit.
private def settle (w : Window) : Nat → Window
  | 0 => w
  | fuel+1 => match w.shift with
    | none => w
    | some base => settle (w.move base) fuel

def renormalize (w : Window) := settle w 32

structure Normalized (w t : Window) (bs : Bits) : Prop where
  valid : t.Valid bs
  done : t.shift = none
  width : 2^30 < t.high-t.low
  increase : w.depth ≤ t.depth
  left : t.origin bs+t.low = (w.origin bs+w.low) * 2^(t.depth-w.depth)
  right : t.origin bs+t.high = (w.origin bs+w.high) * 2^(t.depth-w.depth)

private theorem stable (ok : w.Valid bs) (done : w.shift = none) :
    Normalized w w bs := by
  have bounds := ok.bounds
  refine ⟨ok,done,?_,Nat.le_refl _,by simp,by simp⟩
  unfold shift at done
  grind

private theorem unlimited (ok : w.Valid bs) {fuel}
    (room : 2^32 ≤ (w.high-w.low)*2^fuel) : Normalized w (settle w fuel) bs := by
  induction fuel generalizing w with
  | zero =>
    have fit := ok.bounds
    simp at room
    rw [settle]
    apply stable ok
    unfold shift
    grind
  | succ fuel ih =>
    rw [settle]
    cases step : w.shift with
    | none => exact stable ok step
    | some base =>
      obtain ⟨good,l,r⟩ := moved ok step
      have more : (w.move base).high - (w.move base).low = (w.high-w.low)*2 := by omega
      have remaining : 2^32 ≤ ((w.move base).high - (w.move base).low)*2^fuel := by
        rw [more,Nat.mul_assoc,←Nat.pow_succ']
        exact room
      have reached := ih good remaining
      let t := settle (w.move base) fuel
      have later : (w.move base).depth ≤ t.depth := reached.increase
      have change := depth_move w base
      have delta : t.depth-w.depth = 1+(t.depth-(w.move base).depth) := by omega
      change Normalized w t bs
      refine ⟨reached.valid,reached.done,reached.width,by omega,?_,?_⟩
      · rw [delta,Nat.pow_add,←Nat.mul_assoc,Nat.pow_one,←l]; exact reached.left
      · rw [delta,Nat.pow_add,←Nat.mul_assoc,Nat.pow_one,←r]; exact reached.right

theorem normalized (ok : w.Valid bs) : Normalized w w.renormalize bs := by
  apply unlimited ok
  have bounds := ok.bounds
  exact Nat.le_mul_of_pos_left _ (by omega)

-- A completed shift preserves both global coordinates at every
-- common precision, including a carry through all upper bits.
def observe {α : Type} (w : Window) (bs : Bits) (out : Option α) :=
  observation (bs.take w.emitted) w.deferred w.low w.high out

open DyadicExposure

theorem Valid.exact {α : Type} (ok : w.Valid bs) (out : Option α) :
    digits (w.observe bs out) ≤ w.depth ∧
    aligned w.depth (w.observe bs out) =
      ⟨w.origin bs+w.low,w.origin bs+w.high,out⟩ := by
  have fit := ok.bounds
  obtain ⟨size,l,r⟩ := coordinates (lo:=w.low) (hi:=w.high) (by omega) fit.2.2.2
    (bs.take w.emitted) w.deferred out
  have ready := ok.committed
  rw [List.length_take,Nat.min_eq_left (by omega)] at size l r
  exact ⟨size,by rw [depth,origin,←l,←r];rfl⟩

theorem Valid.preserved {α : Type} (ok : w.Valid bs) (out : Option α) :
    let t := w.renormalize
    aligned t.depth (t.observe bs out) = aligned t.depth (w.observe bs out) := by
  intro t
  have result := normalized ok
  obtain ⟨size,old⟩ := ok.exact out
  have now : aligned t.depth (t.observe bs out) = _ := (result.valid.exact out).2
  let k := t.depth-w.depth
  have increase : w.depth+k = t.depth := Nat.add_sub_of_le result.increase
  have promoted : aligned t.depth (w.observe bs out) =
      (aligned w.depth (w.observe bs out)).scale k := by
    conv => lhs;rw [←increase]
    obtain ⟨l,r⟩ := Nat.max_le.mp size
    simp only [Exposure.Path.scale,aligned,at_more l k,at_more r k]
  rw [promoted,old,now,result.left,result.right]
  rfl

#print axioms normalized
#print axioms Valid.exact
#print axioms Valid.preserved

#print axioms start
#print axioms Valid.width
#print axioms Valid.committed
#print axioms moved
end Window
end No.RangeBound
