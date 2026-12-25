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

private def cutoff (less neg left : Bool) (c : Int) : Domain :=
  if less then
    if left == neg then ⟨some (if neg then c else c+1),none,[]⟩
    else ⟨none,some (if neg then c else c-1),[]⟩
  else if neg then ⟨some c,some c,[]⟩ else ⟨none,none,[]⟩

private theorem cutoff_ok {less neg left : Bool} {x c}
    (h : relates less neg left (x-c)) : (cutoff less neg left c).allows x := by
  cases less <;> cases neg <;> cases left <;>
    simp [cutoff,relates,Domain.allows] at * <;> omega

private def shifted (l r out : View) (less neg left : Bool) :=
  let f := out.comp l.inverse
  let shift : View := ⟨false,if f.reflected then 1 else -1⟩
  (shift.comp r,cutoff less neg left f.offset)

private theorem shifted_ok (l r out : View) (less neg left : Bool) (x y : Int)
    (ok : relates less neg left (l.eval x * r.eval y - out.eval x)) :
    let (s,d) := shifted l r out less neg left
    d.allows (l.eval x * s.eval y) := by
  let f := out.comp l.inverse
  have value : f.eval (l.eval x) = out.eval x := by simp [f]
  rw [← value,← shift_delta] at ok
  simp only [shifted,View.comp_eval]
  exact cutoff_ok ok

def linked (l r out : View) (less neg left : Bool) :=
  let (s,d) := shifted l r out less neg left
  product l s d

theorem linked_ok (l r out : View) (less neg left : Bool) (x : Int)
    (ok : relates less neg left (l.eval x * r.eval x - out.eval x)) :
    (linked l r out less neg left).allows x := by
  have bound := shifted_ok l r out less neg left x x ok
  simp only [linked,product_iff]
  exact ⟨bound.1,bound.2.1⟩

-- If the second factor is independent, the same reduction instead
-- gives an ordinary inverse product. In particular x*y = ±x+b
-- constrains both coordinates when b cannot be zero.
private def any : Domain := ⟨none,none,[]⟩
private def span (d : Domain) (f : View) : Window :=
  let a := d.pull f
  ⟨a.low,a.high,.none⟩

private theorem span_ok {d : Domain} {f : View} {x} (ok : d.allows (f.eval x)) :
    (span d f).allows x := by
  have h := (Domain.transport d f x).mpr ok
  exact ⟨⟨h.1,h.2.1,by simp [hull]⟩,Gap.none_allows _⟩

def apart (l r out : View) (less neg left : Bool) : Window × Window :=
  let (s,d) := shifted l r out less neg left
  let (a,b) := ScalarBounds.inverse .mul false d any any
  (span a l,span b s)

theorem apart_ok (l r out : View) (less neg left : Bool) (x y : Int)
    (ok : relates less neg left (l.eval x * r.eval y - out.eval x)) :
    let (a,b) := apart l r out less neg left
    a.allows x ∧ b.allows y := by
  have bound := shifted_ok l r out less neg left x y ok
  have free (v) : any.allows v := by simp [any,Domain.allows]
  obtain ⟨p,q⟩ := ScalarBounds.inverse_ok .mul false (free (l.eval x))
    (free ((shifted l r out less neg left).1.eval y)) (by simp) bound
  exact ⟨span_ok p,span_ok q⟩

#print axioms linked_ok
#print axioms apart_ok
#print axioms transport
#print axioms inverse_iff
#print axioms product_iff
#print axioms ranked_iff
end Window
end No.AffineView
