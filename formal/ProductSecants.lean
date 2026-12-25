import ProductBounds

/- Observations of (r-u)*(s-v) at distinct offsets v share the same
   slope u-r. All comparisons below use exact integer cross products. -/
namespace No.ProductBounds.Secants

def sample (r u s v : Int) := (r-u)*(s-v)

theorem lower {r u s v w l h : Int} (lt : v < w)
    (a : l ≤ sample r u s v) (b : sample r u s w ≤ h) :
    u - (h-l)/(w-v) ≤ r := by
  have eq : (u-r)*(w-v) = sample r u s w - sample r u s v := by unfold sample; grind
  have slope : u-r ≤ (h-l)/(w-v) :=
    (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  omega

theorem upper {r u s v w l h : Int} (lt : v < w)
    (a : sample r u s v ≤ h) (b : l ≤ sample r u s w) :
    r ≤ u + (h-l)/(w-v) := by
  have eq : (r-u)*(w-v) = sample r u s v - sample r u s w := by unfold sample; grind
  have slope : r-u ≤ (h-l)/(w-v) :=
    (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  omega

-- Products observed in either source order have already been
-- transported to these signed root coordinates by observe_iff.
theorem common (a : AffineView.Assignment) {x y z : Axis} {l h : Int}
    (same : y.root = z.root) (ord : y.zero < z.zero)
    (left : l ≤ value (x,y) a) (right : value (x,z) a ≤ h) :
    x.zero - (h-l)/(z.zero-y.zero) ≤ a x.root := by
  apply lower (s := a y.root) ord
  · simpa [value,Axis.view,AffineView.View.eval,sample] using left
  · simpa [value,Axis.view,AffineView.View.eval,sample,same] using right

def above (v l w k t h : Int) := (k-l)*(t-v) ≤ (w-v)*(h-l)

-- Every proposed integral slope gives a line through the upper
-- observation, even when no assignment realizes the proposed slope.
def line (s q h x : Int) := h - s*(q-x)

-- A point below a segment adds no further restriction on any such line.
theorem redundant {s q h v l w k t m : Int} (vw : v < w) (wt : w < t)
    (turn : above v l w k t m)
    (left : l ≤ line s q h v) (right : m ≤ line s q h t) :
    k ≤ line s q h w := by
  unfold above at turn
  have a := Int.mul_le_mul_of_nonneg_left left (by omega : 0 ≤ t-w)
  have b := Int.mul_le_mul_of_nonneg_left right (by omega : 0 ≤ w-v)
  have i : (t-v)*k = (t-w)*l+(w-v)*m + ((k-l)*(t-v) - (w-v)*(m-l)) := by grind
  have e : (t-v)*line s q h w =
      (t-w)*line s q h v + (w-v)*line s q h t := by unfold line; grind
  exact Int.le_of_mul_le_mul_left (a := t-v) (by omega) (by omega)

-- The oriented area test compares adjacent slopes without division.
theorem tangent (v l w k q h : Int) :
    above v l w k q h ↔ (h-l)*(q-w) ≤ (h-k)*(q-v) := by
  have eq : (h-k)*(q-v) - (h-l)*(q-w) = (w-v)*(h-l) - (k-l)*(q-v) := by grind
  unfold above
  omega

-- Along an upper hull, once the slopes to the query stop decreasing
-- they never decrease again. The tangent can be located by bisection.
theorem monotone {v l w k t m q h : Int}
    (vw : v < w) (wt : w < t) (tq : t < q)
    (turn : ¬above v l w k t m) (within : above v l w k q h) :
    above w k t m q h := by
  unfold above at *
  have i : (w-v)*(m-k) - (t-w)*(k-l) = (w-v)*(m-l) - (k-l)*(t-v) := by grind
  have j : (w-v)*(h-k) - (q-w)*(k-l) = (w-v)*(h-l) - (k-l)*(q-v) := by grind
  have a := Int.mul_le_mul_of_nonneg_left
    (by omega : (w-v)*(m-k) ≤ (t-w)*(k-l)) (by omega : 0 ≤ q-w)
  have b := Int.mul_le_mul_of_nonneg_left
    (by omega : (q-w)*(k-l) ≤ (w-v)*(h-k)) (by omega : 0 ≤ t-w)
  apply Int.le_of_mul_le_mul_left (a := w-v) _ (by omega)
  grind

#print axioms lower
#print axioms upper
#print axioms common
#print axioms redundant
#print axioms tangent
#print axioms monotone
end No.ProductBounds.Secants
