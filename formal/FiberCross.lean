import FiberLabels
import RunIntersection

/- If one result is reached through two independent pivot slopes,
   agreement can fail only on their equality locus. Test this locus
   as a signed view of one remaining coordinate. -/
namespace No.Fiber
open AffineView (Assignment View Domain)
open RankedRuns (separated separated_ok)
open ScaledObservation (exactQuotient quotient_iff)

variable {s : Data} {v w : Assignment} {i j input work : Nat}
  {a b c d : Int} {f : View} {l r : Label}

-- Disjoint legal runs rule out the identification immediately.
-- Otherwise keep the two symbolic variables independent.
def Data.rejectView (s : Data) (i j input : Nat) (f : View) (work : Nat) : Bool × Nat :=
  match s.runs i,s.runs j with
  | some xs,some ys =>
    let (apart,left) := separated f xs ys work
    if apart then (true,left) else ZeroProbe.diagonal s.index i j input f left
  | _,_ => (false,work)

theorem rejectView_ok (ok : Pair s v w)
    (hit : (s.rejectView i j input f work).1 = true) : v i ≠ f.eval (v j) := by
  unfold Data.rejectView at hit
  split at hit <;> try contradiction
  next xs ys first second =>
    obtain ⟨nx,hx⟩ := ok.covered _ _ first
    obtain ⟨ny,hy⟩ := ok.covered _ _ second
    cases test : separated f xs ys work with
    | mk apart remaining =>
      rw [test] at hit
      cases apart with
      | true => exact separated_ok (f:=f) (work:=work) nx ny (by simp [test]) _ hx _ hy
      | false => exact ZeroProbe.diagonal_ok (work:=remaining) (input:=input) ok.first hit

-- A run pair costs one unit. A successful overlap hands only the
-- unspent balance to the independent-input probe.
theorem cross_budget {snapshot xs ys} (indexed : s.index = ZeroProbe.prepare snapshot)
    (left : s.runs i = some xs) (right : s.runs j = some ys) (input f work) :
    let credit := (s.rejectView i j input f work).2
    credit ≤ work ∧ work ≤ credit + xs.length + ys.length + 3 + ZeroProbe.occurrences snapshot := by
  have used := RankedRuns.separated_work f xs ys work
  simp only [Data.rejectView,left,right,indexed]
  cases test : separated f xs ys work with
  | mk result remaining =>
    rw [test] at used
    cases result with
    | true => simp; omega
    | false =>
      have extra := ZeroProbe.diagonal_budget snapshot i j input f remaining
      simp only [Bool.false_eq_true,if_false] at *
      omega

-- a*r+b = c*t+d where c is a or -a. A nonintegral offset is
-- impossible even if both original coordinate domains are unbounded.
def Data.parallel (s : Data) (input work i j : Nat) (a b c d : Int) : Bool × Nat :=
  if a = 0 ∨ (a ≠ c ∧ a ≠ -c) ∨ (d-b).natAbs > s.index.source.limit then (false,work)
  else match exactQuotient (d-b) a with
    | none => (true,work)
    | some shift => s.rejectView i j input ⟨a != c,shift⟩ work

theorem parallel_ok (ok : Pair s v w)
    (hit : (s.parallel input work i j a b c d).1 = true) :
    a*v i+b ≠ c*v j+d := by
  intro equal
  unfold Data.parallel at hit
  split at hit <;> try contradiction
  next supported =>
    let offset := if a = c then v i - v j else v i + v j
    have exactOffset : a * offset = d-b := by
      unfold offset
      split
      · next same => rw [same] at equal ⊢; grind
      · have opposite : a = -c := by omega
        rw [opposite] at equal ⊢
        grind
    have quotient := (quotient_iff (show a ≠ 0 by omega)).mpr exactOffset
    rw [quotient] at hit
    have possible : v i = (View.mk (a != c) offset).eval (v j) := by
      by_cases same : a = c <;> simp [View.eval,offset,same] <;> omega
    exact rejectView_ok (input:=input) (f:=⟨a != c,offset⟩) (work:=work) ok hit possible

private instance (d : Domain) (x : Int) : Decidable (d.allows x) := by
  unfold Domain.allows
  infer_instance

def Data.cross (s : Data) (input work : Nat) (l r : Label) : Bool × Nat :=
  let bias := ScalarBounds.image .sub false l.offset r.offset
  if !(DirectedBounds.fits s.index.source.limit bias) then (false,work)
  else if bias.allows 0 then
    match l.slope,r.slope with
    | .affine i a b,.affine j c d => s.parallel input work i j a b c d
    | _,_ => (false,work)
  else (true,work)

theorem cross_ok (ok : Pair s v w)
    (left : l.valid v (v i) (w i) (v input) (w input))
    (right : r.valid v (v i) (w i) (v input) (w input))
    (hit : (s.cross input work l r).1 = true) : l.slope.eval v ≠ r.slope.eval v := by
  simp only [Data.cross] at hit
  split at hit <;> try contradiction
  split at hit
  · split at hit <;> try contradiction
    next x a b y c d lhs rhs =>
      rw [lhs,rhs,Delta.eval,Delta.eval]
      exact parallel_ok ok hit
  · next missed =>
    intro same
    have diff := ScalarBounds.image_ok .sub false left.2 right.2 (by simp)
    simp only [SignedText.Op.eval,same,Int.sub_self] at diff
    exact missed diff

#print axioms rejectView_ok
#print axioms parallel_ok
#print axioms cross_ok
#print axioms cross_budget
end No.Fiber
