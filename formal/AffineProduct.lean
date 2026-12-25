import Gap
import ScalarBounds

/- Inverting a constraint on two signed views of one coordinate.
   The endpoints may come from different comparisons. Keep the gap
   even if neither exterior endpoint is known yet. -/
namespace No.AffineView

structure Window where
  low : Option Int
  high : Option Int
  gap : Gap

namespace Window

def hull (w : Window) : Domain := ⟨w.low,w.high,[]⟩

def allows (w : Window) (x : Int) := w.hull.allows x ∧ w.gap.allows x

def pull (w : Window) (f : View) : Window :=
  let d := w.hull.pull f
  let move := f.inverse.eval
  ⟨d.low,d.high,if f.reflected then ⟨move w.gap.right,move w.gap.left⟩
    else ⟨move w.gap.left,move w.gap.right⟩⟩

theorem transport (w : Window) (f : View) (x : Int) :
    (w.pull f).allows x ↔ w.allows (f.eval x) := by
  have h : (w.pull f).hull = w.hull.pull f := rfl
  rw [allows,h,Domain.transport,allows]
  refine and_congr_right fun _ => ?_
  cases h : f.reflected <;> simp [pull,Gap.allows,View.eval,View.inverse,h] <;> omega

theorem rank (w : Window) (r : Int) :
    (w.gap.project w.hull).allows r ↔ w.allows (w.gap.decode r) := by
  rw [Gap.project_iff _ rfl]
  simp [allows,w.gap.decode_allowed]

private def inner (lo : Int) : Int :=
  if 0 < lo then ScalarBounds.radius (lo-1) + 1 else 0

private theorem inner_iff (lo x : Int) :
    lo ≤ x*x ↔ x ≤ -inner lo ∨ inner lo ≤ x := by
  unfold inner
  split
  · have := ScalarBounds.radius_iff x (n:=lo-1) (by omega)
    omega
  · have pos : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega
    omega

-- For z = x * f(x) with second zero u, put t = 2x - u.
-- Compute the inverse of lo ≤ t² ≤ hi in the original x coordinate.
private def band (u lo : Int) (hi : Option Int) : Window :=
  let k := inner lo
  let gap : Gap := ⟨(u-k)/2,-((-k-u)/2)⟩
  match hi with
  | none => ⟨none,none,gap⟩
  | some h =>
    if h < 0 then ⟨some 1,some 0,gap⟩
    else
      let r := ScalarBounds.radius h
      ⟨some (-((r-u)/2)),some ((u+r)/2),gap⟩

private theorem band_iff (u lo : Int) (hi : Option Int) (x : Int) :
    (band u lo hi).allows x ↔
      lo ≤ (2*x-u)*(2*x-u) ∧ (∀ h ∈ hi, (2*x-u)*(2*x-u) ≤ h) := by
  cases hi with
  | none =>
    simp [band,allows,hull,Domain.allows,Gap.allows,inner_iff]
    omega
  | some h =>
    by_cases neg : h < 0
    · have pos : 0 ≤ (2*x-u)*(2*x-u) := by rw [← Int.natAbs_mul_self]; omega
      simp [band,neg,allows,hull,Domain.allows]
      omega
    · simp [band,neg,allows,hull,Domain.allows,Gap.allows,inner_iff,
        ScalarBounds.radius_iff _ (show 0 ≤ h by omega)]
      omega

-- Reflection exchanges which endpoint supplies a finite exterior
-- interval and which removes the open middle interval.
def inverse (f : View) (d : Domain) : Window :=
  let high := if f.reflected then d.low else d.high
  let low := if f.reflected then d.high else d.low
  band (f.inverse.eval 0) ((low.map f.discriminant).getD 0) (high.map f.discriminant)

theorem inverse_iff (f : View) (d : Domain) (x : Int) :
    (inverse f d).allows x ↔
      (∀ l ∈ d.low, l ≤ x * f.eval x) ∧ (∀ h ∈ d.high, x * f.eval x ≤ h) := by
  have square := (f.square_iff x (x * f.eval x)).mp rfl
  have pos : 0 ≤ (2*x-f.inverse.eval 0)*(2*x-f.inverse.eval 0) := by
    rw [← Int.natAbs_mul_self]
    omega
  rw [inverse,band_iff,square]
  cases reflected : f.reflected <;> cases hlo : d.low <;> cases hhi : d.high <;>
    simp [View.discriminant,reflected] at square ⊢ <;> omega

-- Convert the answer back through the first view. This also handles a
-- reflection on either or both factors, and reversed operand order.
def product (l r : View) (out : Domain) : Window :=
  (inverse (r.comp l.inverse) out).pull l

theorem product_iff (l r : View) (out : Domain) (x : Int) :
    (product l r out).allows x ↔ (∀ a ∈ out.low, a ≤ l.eval x * r.eval x) ∧
      (∀ b ∈ out.high, l.eval x * r.eval x ≤ b) := by
  rw [product,transport,inverse_iff,View.comp_eval,View.cancel]

theorem ranked_iff (l r : View) (out : Domain) (i : Int) :
    let w := product l r out
    let x := w.gap.decode i
    (w.gap.project w.hull).allows i ↔
      (∀ a ∈ out.low, a ≤ l.eval x * r.eval x) ∧
      (∀ b ∈ out.high, l.eval x * r.eval x ≤ b) :=
  (rank _ i).trans (product_iff ..)

-- A product of two translated or reflected views has one finite
-- extremum even before either input has a finite endpoint.
def extremum (l r : View) : Domain :=
  let f := r.comp l.inverse
  let u := f.inverse.eval 0
  let cap := (u*u)/4
  if f.reflected then ⟨none,some cap,[]⟩ else ⟨some (-cap),none,[]⟩

theorem extremum_ok (l r : View) (x : Int) :
    (extremum l r).allows (l.eval x * r.eval x) := by
  have h := (r.comp l.inverse).product_bound (l.eval x)
  rw [View.comp_eval,View.cancel] at h
  cases f : (r.comp l.inverse).reflected <;>
    simp [extremum,Domain.allows,f] at h ⊢ <;> exact h

-- During propagation the interval hull suffices. The full gap remains
-- available for computing exact ranks on the original representative.
def factors (l r : View) (out : Domain) : Domain × Domain :=
  let d := (product l r out).hull
  (d.pull l.inverse,d.pull r.inverse)

theorem factors_ok (l r : View) (x : Int) {out : Domain}
    (ok : out.allows (l.eval x * r.eval x)) :
    (factors l r out).1.allows (l.eval x) ∧ (factors l r out).2.allows (r.eval x) := by
  have h := ((product_iff l r out x).mpr ⟨ok.1,ok.2.1⟩).1
  simp only [factors,Domain.transport,View.cancel]
  exact ⟨h,h⟩

#print axioms extremum_ok
#print axioms factors_ok

-- If the product is compared with another view of the same root, absorb
-- that view's slope into the second factor. The difference is preserved,
-- so the same operation works for strict and non-strict comparisons.
private theorem shift_delta (f : View) (x y : Int) :
    x * (y + (if f.reflected then 1 else -1)) - f.offset = x*y - f.eval x := by
  let d := x*y - f.eval x
  let g := { f with offset := f.offset + d }
  have h : x*y = g.eval x := by
    cases sign : f.reflected <;> simp [g,d,View.eval,sign] <;> omega
  have shifted := (g.shift_product x y).mp h
  change x * (y + (if f.reflected then 1 else -1)) = f.offset + d at shifted
  rw [shifted]
  omega

def relates (less neg left : Bool) (delta : Int) :=
  (if less then (if left then delta < 0 else 0 < delta) else delta ≠ 0) ↔ neg = false

def cutoff (less neg left : Bool) (c : Int) : Domain :=
  if less then
    if left == neg then ⟨some (if neg then c else c+1),none,[]⟩
    else ⟨none,some (if neg then c else c-1),[]⟩
  else if neg then ⟨some c,some c,[]⟩ else ⟨none,none,[c]⟩

theorem cutoff_ok {less neg left : Bool} {x c}
    (h : relates less neg left (x-c)) : (cutoff less neg left c).allows x := by
  cases less <;> cases neg <;> cases left <;>
    simp [cutoff,relates,Domain.allows] at * <;> omega

def shifted (l r out : View) (less neg left : Bool) :=
  let f := out.comp l.inverse
  let shift : View := ⟨false,if f.reflected then 1 else -1⟩
  (shift.comp r,cutoff less neg left f.offset)

theorem shifted_ok (l r out : View) (less neg left : Bool) (x y : Int)
    (ok : relates less neg left (l.eval x * r.eval y - out.eval x)) :
    let (s,d) := shifted l r out less neg left
    d.allows (l.eval x * s.eval y) := by
  let f := out.comp l.inverse
  have value : f.eval (l.eval x) = out.eval x := by simp [f]
  rw [← value,← shift_delta] at ok
  simp only [shifted,View.comp_eval]
  exact cutoff_ok ok

-- Undo the affine view around the entire product. A reflection
-- changes the sign of the difference and reverses the comparison.
theorem pull_comparison {f g : View} {less neg : Bool} {x z : Int}
    (ok : relates less neg true (f.eval x - g.eval z)) :
    relates less neg (!f.reflected) (x - (f.inverse.comp g).eval z) := by
  rw [View.comparison_delta] at ok
  cases left : f.reflected <;> cases right : (f.inverse.comp g).reflected <;>
    cases less <;> cases neg <;> simp [relates,left,right,View.eval] at ok ⊢ <;> omega

-- With independent roots, carry each prior interval to its factor
-- before division. A bound on one root can then constrain the other
-- even when the product alone would permit a much wider interval.
private def span (d : Domain) (f : View) : Window :=
  let a := d.pull f
  ⟨a.low,a.high,.none⟩

private theorem span_ok {d : Domain} {f : View} {x} (ok : d.allows (f.eval x)) :
    (span d f).allows x := by
  have h := (Domain.transport d f x).mpr ok
  exact ⟨⟨h.1,h.2.1,by simp [hull]⟩,Gap.none_allows _⟩

def apart (l r : View) (out left right : Domain) : Window × Window :=
  let (a,b) := ScalarBounds.inverse .mul false out (left.pull l.inverse) (right.pull r.inverse)
  (span a l,span b r)

theorem apart_ok (l r : View) (out : Domain) {x y : Int} {left right : Domain}
    (hx : left.allows x) (hy : right.allows y) (ok : out.allows (l.eval x * r.eval y)) :
    let (a,b) := apart l r out left right
    a.allows x ∧ b.allows y := by
  have lo : (left.pull l.inverse).allows (l.eval x) := by
    rwa [Domain.transport,View.cancel]
  have hi : (right.pull r.inverse).allows (r.eval y) := by
    rwa [Domain.transport,View.cancel]
  obtain ⟨p,q⟩ := ScalarBounds.inverse_ok .mul false lo hi (by simp) ok
  exact ⟨span_ok p,span_ok q⟩

#print axioms pull_comparison
#print axioms shifted_ok
#print axioms apart_ok
#print axioms transport
#print axioms inverse_iff
#print axioms product_iff
#print axioms ranked_iff
end Window
end No.AffineView
