import FiberLabels
import RunIntersection

/- If one result is reached through two independent pivot slopes,
   agreement can fail only where both slopes coincide. Parameterize
   every such pair by a single integer. -/
namespace No.Fiber
open AffineView (Assignment View Domain)
open ScaledObservation (exactQuotient quotient_iff)

variable {s : Data} {v w : Assignment} {i j input work : Nat}
  {a b c d : Int} {f : View} {l r : Label}

-- Translating both maps by the same parameter leaves every possible
-- pair available. Preserve signed unit probes unchanged.
private def probeOrigin (p q : Progression) (k : Int) :=
  if p.step.natAbs = q.step.natAbs then 0 else k

def Data.probeAt (s : Data) (i j input : Nat) (l r : Progression)
    (k : Int) (work : Nat) : Bool × Nat :=
  let t := probeOrigin l r k
  let p := l.rebase t
  let q := r.rebase t
  if p.fits s.index.source.limit && q.fits s.index.source.limit then
    ZeroProbe.excludeLines s.index i j input p q work
  else (false,work)

private theorem probeAt_ok {p q k} (ok : Pair s v w)
    (hit : (s.probeAt i j input p q k work).1 = true)
    (t : Int) (first : p.eval t = v i) : q.eval t ≠ v j := by
  intro second
  simp only [Data.probeAt] at hit
  split at hit <;> try contradiction
  obtain ⟨u,left,right⟩ := (Progression.rebase_iff p q (probeOrigin p q k) (v i) (v j)).mpr
    ⟨t,first,second⟩
  exact ZeroProbe.excludeLines_ok ok.first hit u left.symm right.symm

-- Both physical pivots follow integer progressions of a common
-- parameter. Their strides can differ in magnitude and orientation.
def Data.rejectLines (s : Data) (i j input : Nat) (l r : Progression) (work : Nat) : Bool × Nat :=
  match s.runs i,s.runs j with
  | some xs,some ys =>
    match RankedRuns.meetAlong l r xs ys work with
    | (none,left) => (false,left)
    | (some none,left) => (true,left)
    | (some (some k),left) => s.probeAt i j input l r k left
  | _,_ => (false,work)

theorem rejectLines_ok {p q : Progression} (ok : Pair s v w) (a : p.step ≠ 0) (b : q.step ≠ 0)
    (hit : (s.rejectLines i j input p q work).1 = true)
    (k : Int) (first : p.eval k = v i) : q.eval k ≠ v j := by
  unfold Data.rejectLines at hit
  split at hit <;> try contradiction
  next xs ys x y =>
    split at hit <;> try contradiction
    · next remaining test =>
      intro second
      obtain ⟨nx,hx⟩ := ok.covered _ _ x
      obtain ⟨ny,hy⟩ := ok.covered _ _ y
      exact RankedRuns.meetAlong_ok (work:=work) a b nx ny
        (by simp [test]) k (first.symm ▸ hx) (second.symm ▸ hy)
    · exact probeAt_ok ok hit k first

-- Only the unspent balance may be used for the symbolic input
-- when a common parameter is found.
theorem cross_budget {snapshot xs ys} (indexed : s.index = ZeroProbe.prepare snapshot)
    (left : s.runs i = some xs) (right : s.runs j = some ys) (input l r work) :
    let credit := (s.rejectLines i j input l r work).2
    credit ≤ work ∧ work ≤ credit + xs.length + ys.length + 3 + ZeroProbe.occurrences snapshot := by
  have used := RankedRuns.meetAlong_work l r xs ys work
  simp only [Data.rejectLines,left,right]
  split
  · next remaining hit => rw [hit] at used; simp only at *; omega
  · next remaining hit => rw [hit] at used; simp only at *; omega
  next k remaining hit =>
    rw [hit] at used
    have extra := ZeroProbe.lines_budget snapshot i j input
      (l.rebase (probeOrigin l r k)) (r.rebase (probeOrigin l r k)) remaining
    simp only [Data.probeAt,indexed]
    split <;> simp only at * <;> omega

-- Equal magnitudes keep the ordinary signed view. Other pairs
-- require a checked integer family before looking at either domain.
def Data.parallel (s : Data) (input work i j : Nat) (a b c d : Int) : Bool × Nat :=
  let limit := s.index.source.limit
  if !(Progression.admissible limit a b c d) then (false,work)
  else if a = c ∨ a = -c then
    match exactQuotient (d-b) a with
    | none => (true,work)
    | some shift => s.rejectLines i j input (RankedRuns.affine ⟨a != c,shift⟩)
        RankedRuns.identity work
  else
    match Progression.canonical limit work a c with
    | (none,left) => (false,left)
    | (some certificate,left) =>
      match Progression.solve limit a b c d certificate with
      | none => (false,left)
      | some none => (true,left)
      | some (some (l,r)) => s.rejectLines i j input l r left

theorem parallel_ok (ok : Pair s v w)
    (hit : (s.parallel input work i j a b c d).1 = true) :
    a*v i+b ≠ c*v j+d := by
  intro equal
  simp only [Data.parallel] at hit
  split at hit <;> try contradiction
  next supported =>
    split at hit
    · next orientation =>
      have nonzero : a ≠ 0 := by simp [Progression.admissible] at supported; exact supported.1
      let offset := if a = c then v i - v j else v i + v j
      have exactOffset : a * offset = d-b := by
        unfold offset
        split
        · next same => rw [same] at equal ⊢; grind
        · have opposite : a = -c := by omega
          rw [opposite] at equal ⊢
          grind
      have quotient := (quotient_iff nonzero).mpr exactOffset
      rw [quotient] at hit
      let view : View := ⟨a != c,offset⟩
      have possible : (RankedRuns.affine view).eval (v j) = v i := by
        by_cases same : a = c <;> simp [View.eval,view,offset,same] <;> omega
      exact rejectLines_ok (input:=input) (work:=work) (q:=RankedRuns.identity)
        ok (RankedRuns.affine_nonzero view) (by decide) hit _ possible (by simp)
    · split at hit <;> try contradiction
      next cert left _ =>
        split at hit <;> try contradiction
        · next no => exact Progression.solve_none no _ _ equal
        · next l r family =>
          obtain ⟨liveL,liveR,both⟩ := Progression.solve_ok family
          obtain ⟨t,first,second⟩ := (both _ _).mp equal
          exact rejectLines_ok (input:=input) (work:=left) ok liveL liveR hit t first second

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
    (left : l.valid v (v i) (w i) (v input - s.center) (w input - s.center))
    (right : r.valid v (v i) (w i) (v input - s.center) (w input - s.center))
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

#print axioms rejectLines_ok
#print axioms parallel_ok
#print axioms cross_ok
#print axioms cross_budget
end No.Fiber
