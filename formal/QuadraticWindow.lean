import QuadraticBounds
import AffineProduct

/- One root may occur both linearly and squared. A finite upper
   constraint on a convex term bounds the exterior of the band. Its
   lower constraint removes the open middle, even without a cap. -/
namespace No.QuadraticBounds
open AffineView

private def endpoints (a b d : Int) : Int × Int :=
  if d < 0 then (1,0)
  else
    let r := ScalarBounds.radius d
    (-((r+b)/(2*a)), (r-b)/(2*a))

private theorem endpoints_iff (a b d x : Int) :
    let e := endpoints a b d
    e.1 ≤ x ∧ x ≤ e.2 ↔ window a b d x := by
  simp only [endpoints,window]
  split <;> simp_all <;> omega

private def convex (a b : Int) (low high : Option Int) : Window :=
  let cap := high.map fun h => endpoints a b (disc a b h)
  let gap := match low with
    | none => Gap.none
    | some l =>
      let e := endpoints a b (disc a b l - 1)
      Gap.mk (e.1 - 1) (e.2 + 1)
  ⟨cap.map Prod.fst,cap.map Prod.snd,gap⟩

private theorem convex_iff {a : Int} (pos : 0 < a) (b x : Int) (low high : Option Int) :
    (convex a b low high).allows x ↔
      (∀ l ∈ low, l ≤ term a b x) ∧ (∀ h ∈ high, term a b x ≤ h) := by
  have self := (band_iff pos b (term a b x) (term a b x) x).mp ⟨Int.le_refl _,Int.le_refl _⟩
  rw [Window.allows,and_comm]
  apply and_congr
  · cases low with
    | none => simp [convex]
    | some l =>
      have eq := band_iff pos b l (term a b x) x
      simp only [self.1,true_and,Int.le_refl,and_true,←endpoints_iff] at eq
      simp [convex,Gap.allows]
      omega
  · cases high with
    | none => simp [convex,Window.hull,Domain.allows]
    | some h =>
      have eq := band_iff pos b (term a b x) h x
      simp only [self.2,Int.le_refl,true_and,←endpoints_iff] at eq
      simpa [convex,Window.hull,Domain.allows] using eq.symm

private def point (k : Int) : Domain := ⟨some k,some k,[]⟩

private theorem point_ok (k : Int) : (point k).allows k := by simp [point,Domain.allows]

def restrict (a b : Int) (out : Domain) : Window :=
  if 0 < a then convex a b out.low out.high
  else if a < 0 then convex (-a) (-b) (out.high.map (-·)) (out.low.map (-·))
  else
    let d := (ScalarBounds.inverse .mul false out (point b) ⟨none,none,[]⟩).2
    ⟨d.low,d.high,.none⟩

theorem restrict_iff {a : Int} (nonzero : a ≠ 0) (b : Int) (out : Domain) (x : Int) :
    (restrict a b out).allows x ↔
      (∀ l ∈ out.low, l ≤ term a b x) ∧ (∀ h ∈ out.high, term a b x ≤ h) := by
  unfold restrict
  split
  · exact convex_iff (by omega) _ _ _ _
  · rw [if_pos (by omega),convex_iff (by omega),negative]
    cases lo : out.low <;> cases hi : out.high <;> simp <;> omega

theorem restrict_ok (a b x : Int) {out : Domain} (h : out.allows (term a b x)) :
    (restrict a b out).allows x := by
  by_cases nz : a ≠ 0
  · exact (restrict_iff nz b out x).mpr ⟨h.1,h.2.1⟩
  · obtain rfl : a = 0 := by omega
    have exactValue : out.allows (b*x) := by simpa [term] using h
    have ok := (ScalarBounds.inverse_ok .mul false (point_ok b)
      (l:=point b) (r:=⟨none,none,[]⟩) (y:=x) (by simp [Domain.allows])
      (by simp) exactValue).2
    simp only [restrict,Int.lt_irrefl,if_false,Window.allows,Window.hull,Domain.allows,
      Gap.none_allows,List.not_mem_nil,not_false_eq_true,and_true]
    exact ⟨ok.1,ok.2.1⟩

theorem ranked_iff {a : Int} (nonzero : a ≠ 0) (b : Int) (out : Domain) (i : Int) :
    let w := restrict a b out
    let x := w.gap.decode i
    (w.gap.project w.hull).allows i ↔
      (∀ l ∈ out.low, l ≤ term a b x) ∧ (∀ h ∈ out.high, term a b x ≤ h) :=
  (Window.rank _ i).trans (restrict_iff nonzero b out _)

private def scale (k : Int) (d : Domain) : Domain :=
  if k = 0 then point 0 else ScalarBounds.image .mul false (point k) d

private theorem scale_ok (k : Int) {d : Domain} {x : Int} (hx : d.allows x) :
    (scale k d).allows (k*x) := by
  unfold scale
  split
  · next h => simpa [h] using point_ok 0
  · exact ScalarBounds.image_ok .mul false (point_ok k) hx (by simp)

-- Rounding the value of the continuous minimum loses as much as
-- a/4 even though the input must be integral. Evaluate the two
-- integers on either side of the vertex instead.
def minimum (a b : Int) :=
  let k := (-b)/(2*a)
  min (term a b k) (term a b (k+1))

private theorem difference (a b x y : Int) :
    term a b x - term a b y = (x-y)*(a*(x+y)+b) := by
  unfold term
  grind

theorem minimum_le {a : Int} (pos : 0 < a) (b x : Int) : minimum a b ≤ term a b x := by
  let k := (-b)/(2*a)
  have positive : 0 < 2*a := by omega
  by_cases side : x ≤ k
  · have left : k*(2*a) ≤ -b := (Int.le_ediv_iff_mul_le positive).mp (Int.le_refl _)
    have edge := Int.mul_le_mul_of_nonneg_left (show x+k ≤ k+k by omega) (Int.le_of_lt pos)
    have same : a*(k+k) = k*(2*a) := by grind
    have sign : a*(x+k)+b ≤ 0 := by omega
    have diff := Int.mul_nonneg_of_nonpos_of_nonpos (show x-k ≤ 0 by omega) sign
    rw [← difference] at diff
    change min (term a b k) (term a b (k+1)) ≤ _
    omega
  · have right : -b < (k+1)*(2*a) :=
      (Int.ediv_lt_iff_lt_mul positive).mp (show k < k+1 by omega)
    have edge := Int.mul_le_mul_of_nonneg_left
      (show (k+1)+(k+1) ≤ x+(k+1) by omega) (Int.le_of_lt pos)
    have same : a*((k+1)+(k+1)) = (k+1)*(2*a) := by grind
    have sign : 0 ≤ a*(x+(k+1))+b := by omega
    have diff := Int.mul_nonneg (show 0 ≤ x-(k+1) by omega) sign
    rw [← difference] at diff
    change min (term a b k) (term a b (k+1)) ≤ _
    omega

theorem attained (a b : Int) : ∃ x, term a b x = minimum a b := by
  let k := (-b)/(2*a)
  change ∃ x, term a b x = min (term a b k) (term a b (k+1))
  rcases Int.le_total (term a b k) (term a b (k+1)) with l | r
  · exact ⟨k,by omega⟩
  · exact ⟨k+1,by omega⟩

#print axioms minimum_le
#print axioms attained

-- Retain the finite extremum even when one or both endpoints of the
-- input are unknown. Ordinary interval arithmetic can tighten it.
def image (a b : Int) (d : Domain) : Domain :=
  let square := ScalarBounds.image .mul true d d
  let sum := ScalarBounds.image .add false (scale a square) (scale b d)
  if 0 < a then
    let floor := minimum a b
    {sum with low := some (max floor (sum.low.getD floor))}
  else if a < 0 then
    let ceiling := -(minimum (-a) (-b))
    {sum with high := some (min ceiling (sum.high.getD ceiling))}
  else sum

theorem image_ok (a b : Int) {d : Domain} {x : Int} (hx : d.allows x) :
    (image a b d).allows (term a b x) := by
  let square := ScalarBounds.image .mul true d d
  let sum := ScalarBounds.image .add false (scale a square) (scale b d)
  have sq : square.allows (x*x) := ScalarBounds.image_ok .mul true hx hx (fun _ => rfl)
  have valid : sum.allows (term a b x) := by
    rw [term,Int.mul_assoc]
    exact ScalarBounds.image_ok .add false (scale_ok a sq) (scale_ok b hx) (by simp)
  change (if 0 < a then _ else if a < 0 then _ else sum).allows _
  split
  · rename_i pos
    have floor := minimum_le pos b x
    refine ⟨?_,valid.2⟩
    have lo := valid.1
    cases old : sum.low <;> simp [old] at lo ⊢ <;> omega
  · split
    · have ceiling := minimum_le (a:=-a) (by omega) (-b) x
      rw [negative] at ceiling
      refine ⟨valid.1,?_,valid.2.2⟩
      have hi := valid.2.1
      cases old : sum.high <;> simp [old] at hi ⊢ <;> omega
    · exact valid

#print axioms restrict_iff
#print axioms restrict_ok
#print axioms ranked_iff
#print axioms image_ok

end No.QuadraticBounds
