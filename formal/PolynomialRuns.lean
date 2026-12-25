import QuadraticExtension
import SpanCheck
import AffineProjection
import RunDifference

/- Intersect polynomial preimages in the original pivot coordinate.
   Each contributes a hull, at most one open gap, and the roots of
   its output exclusions. Normalize all blockers in a single sweep. -/
namespace No.PolynomialRuns
open AffineView RankedRuns

abbrev Constraint := FusedSweep.Line Int × Domain

private structure Region where
  hull : Domain
  gaps : List Span

private def Region.allows (r : Region) (x : Int) :=
  r.hull.allows x ∧ x ∉ values r.gaps

private def cut (g : Gap) (gs : List Span) :=
  if g.width = 0 then gs else Span.mk (g.left+1) (g.right-1) :: gs

private theorem cut_iff (g : Gap) (gs : List Span) (x : Int) :
    x ∉ values (cut g gs) ↔ g.allows x ∧ x ∉ values gs := by
  unfold cut Gap.width Gap.allows
  split
  · have : x ≤ g.left ∨ g.right ≤ x := by omega
    exact (and_iff_right this).symm
  · simp only [values,List.flatMap_cons,List.mem_append,Span.mem,Span.has,not_or]
    apply and_congr_left
    intro _
    omega

-- Place the new exclusions first so extending the hull never walks
-- the accumulated list of holes.
private def add (r : Region) (c : Constraint) : Region :=
  let p := c.1
  let (d,g) := QuadraticBounds.preimage p.y p.x p.bias c.2
  ⟨d.intersect r.hull,cut g r.gaps⟩

private theorem add_iff (r : Region) (c : Constraint) (x : Int) :
    (add r c).allows x ↔ r.allows x ∧ c.2.allows (SpanCheck.eval c.1 x) := by
  have rule := QuadraticBounds.preimage_iff c.1.y c.1.x c.1.bias x c.2
  simp only [add,Region.allows,Domain.intersect_iff,cut_iff,SpanCheck.eval,Int.add_comm c.1.bias]
  simp only at rule
  rw [← rule]
  grind

private def region (cs : List Constraint) := cs.foldl add ⟨.unrestricted,[]⟩

private theorem region_iff (cs : List Constraint) (x : Int) :
    (region cs).allows x ↔ ∀ c ∈ cs, c.2.allows (SpanCheck.eval c.1 x) := by
  have fold (xs : List Constraint) (r : Region) :
      (xs.foldl add r).allows x ↔ r.allows x ∧ ∀ c ∈ xs, c.2.allows (SpanCheck.eval c.1 x) := by
    induction xs generalizing r with
    | nil => simp
    | cons c cs ih =>
      rw [List.foldl_cons,ih,add_iff,List.forall_mem_cons,and_assoc]
  exact (fold cs _).trans (and_iff_right (by simp [Region.allows,values]))

def collect (cs : List Constraint) : Option (List Span) := do
  let r := region cs
  let lo ← r.hull.low
  let hi ← r.hull.high
  let holes := r.hull.excluded.map fun x => Span.mk x x
  return difference [⟨lo,hi⟩] (holes ++ r.gaps)

theorem collect_ok {cs rs} (ok : collect cs = some rs) :
    Normal rs ∧ ∀ x, x ∈ values rs ↔ ∀ c ∈ cs, c.2.allows (SpanCheck.eval c.1 x) := by
  simp [collect,Option.bind_eq_some_iff] at ok
  obtain ⟨lo,lower,hi,upper,rfl⟩ := ok
  refine ⟨difference_normal ..,fun x => ?_⟩
  rw [← region_iff,Region.allows,difference_mem]
  have append (hs gs : List Span) : values (hs ++ gs) = values hs ++ values gs := by
    simp [values]
  rw [append,List.mem_append,not_or,← and_assoc,← difference_mem]
  change (x ∈ values (exclude [⟨lo,hi⟩] (region cs).hull.excluded) ∧ _) ↔ _
  simp [exclude_mem,Span.has,Domain.allows,lower,upper,and_assoc]

-- A missing endpoint leaves an entire tail except for finitely many
-- blockers. A contradiction instead returns a successful empty list.
private theorem outside (xs : List Int) (a b : Int) :
    ∃ l h, l < a ∧ b < h ∧ l ∉ xs ∧ h ∉ xs := by
  induction xs generalizing a b with
  | nil => exact ⟨a-1,b+1,by omega,by omega,by simp⟩
  | cons x xs ih =>
    obtain ⟨l,h,lo,hi,left,right⟩ := ih (min a x) (max b x)
    exact ⟨l,h,by omega,by omega,
      fun m => left ((List.mem_cons.mp m).resolve_left (by omega)),
      fun m => right ((List.mem_cons.mp m).resolve_left (by omega))⟩

theorem collect_none {cs} (openEnd : collect cs = none) (a b : Int) :
    ∃ x, (x < a ∨ b < x) ∧ ∀ c ∈ cs, c.2.allows (SpanCheck.eval c.1 x) := by
  let r := region cs
  obtain ⟨l,h,lo,hi,left,right⟩ := outside (r.hull.excluded ++ values r.gaps)
    (min a (r.hull.high.getD a)) (max b (r.hull.low.getD b))
  simp only [List.mem_append,not_or] at left right
  have missing : r.hull.low = none ∨ r.hull.high = none := by
    unfold r
    cases low : (region cs).hull.low <;> cases high : (region cs).hull.high <;>
      simp [collect,low,high] at openEnd ⊢
  rcases missing with lower | upper
  · refine ⟨l,.inl (by omega),(region_iff cs l).mp ?_⟩
    change r.allows l
    refine ⟨⟨by simp [lower],?_⟩,left.2⟩
    refine ⟨?_,left.1⟩
    intro z hit
    simp [Option.mem_def.mp hit] at lo
    omega
  · refine ⟨h,.inr (by omega),(region_iff cs h).mp ?_⟩
    change r.allows h
    refine ⟨⟨?_,by simp [upper],right.1⟩,right.2⟩
    intro z hit
    simp [Option.mem_def.mp hit] at hi
    omega

-- Two overlapping gaps and an excluded level whose two preimages
-- survive on opposite sides. The nonsquare exclusion changes neither.
#guard collect [
  (⟨1,0,0⟩,⟨some (-5),none,[]⟩),
  (⟨1,0,0⟩,⟨none,some 8,[]⟩),
  (⟨0,1,0⟩,⟨some 4,none,[5]⟩),
  (⟨-4,1,4⟩,⟨some 9,none,[]⟩),
  (⟨-3,1,0⟩,⟨none,none,[18]⟩)] ==
  some [⟨-5,-4⟩,⟨-2,-2⟩,⟨5,5⟩,⟨7,8⟩]

#guard Id.run do
  let n : Int := 2^270
  let some rs := collect [(⟨0,1,0⟩,⟨some (n*n),some (n*n),[]⟩)] | return false
  return size rs == 2 && select rs 0 == some (-n) && rank rs n == some 1

#print axioms collect_ok
#print axioms collect_none
end No.PolynomialRuns
