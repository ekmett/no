import CellProfiles

/- Bisection across a vertex can discard a genuine interior profile.
   Split each cell on its own derivative, using only surviving ranks.
   Keep the first rank of both nonempty halves. -/
namespace No.QuadraticProfiles
open RankedRuns
open SpanCheck (eval)
open SpanRows (Poly)
open RunProfiles (atRank cuts cuts_iff)
open CellProfiles (shape)

def derivative (p : Poly) (x : Int) := 2*p.y*x + p.x

def right (p : Poly) (x : Int) :=
  if p.y = 0 then true
  else if p.y > 0 then decide (0 ≤ derivative p x) else decide (derivative p x ≤ 0)

theorem direction (p : Poly) (x : Int) :
    right p x = true ↔
      p.y = 0 ∨ derivative p x = 0 ∨ (derivative p x < 0 ↔ p.y < 0) := by
  unfold right
  split
  · next eq => simp [eq]
  split <;> simp only [decide_eq_true_eq] <;> omega

private theorem increasing (p : Poly) (x y : Int) (xy : x ≤ y)
    (h : right p x = true) : right p y = true := by
  unfold right derivative at *
  by_cases positive : 0 < p.y
  · have := Int.mul_le_mul_of_nonneg_left xy (by omega : 0 ≤ 2*p.y)
    simp [positive,Int.ne_of_gt positive] at h ⊢
    omega
  · have := Int.mul_le_mul_of_nonpos_left (by omega : 2*p.y ≤ 0) xy
    simp [positive] at h ⊢
    omega

-- Twice the secant increment is the distance times the sum of the
-- endpoint derivatives. No division or integral-vertex test is needed.
theorem secant (p : Poly) (a b : Int) :
    2 * (eval p b - eval p a) = (b-a)*(derivative p a + derivative p b) := by
  simp only [eval,QuadraticBounds.term,derivative]
  grind

private theorem rises {p : Poly} {a b : Int} (le : a ≤ b)
    (lo : 0 ≤ derivative p a) (hi : 0 ≤ derivative p b) : eval p a ≤ eval p b := by
  have h := Int.mul_nonneg (by omega : 0 ≤ b-a) (Int.add_nonneg lo hi)
  rw [← secant] at h
  omega

private theorem falls {p : Poly} {a b : Int} (le : a ≤ b)
    (lo : derivative p a ≤ 0) (hi : derivative p b ≤ 0) : eval p b ≤ eval p a := by
  have h := Int.mul_nonneg (by omega : 0 ≤ b-a) (by omega : 0 ≤ -(derivative p a + derivative p b))
  rw [Int.mul_neg,← secant] at h
  omega

theorem side {p : Poly} {a x b : Int} (l : a ≤ x) (r : x ≤ b)
    (same : right p a = right p b) :
    min (eval p a) (eval p b) ≤ eval p x ∧ eval p x ≤ max (eval p a) (eval p b) := by
  by_cases flat : p.y = 0
  · exact AffineEndpoints.between flat l r
  have all : right p x = right p b :=
    Bool.eq_iff_iff.mpr ⟨increasing p _ _ r,fun hit => increasing p _ _ l (same.trans hit)⟩
  have choice :
      (0 ≤ derivative p a ∧ 0 ≤ derivative p x ∧ 0 ≤ derivative p b) ∨
      (derivative p a ≤ 0 ∧ derivative p x ≤ 0 ∧ derivative p b ≤ 0) := by
    by_cases pos : 0 < p.y <;> simp [right,flat,pos] at same all <;> omega
  rcases choice with ⟨u,v,w⟩|⟨u,v,w⟩
  · have := rises l u v
    have := rises r v w
    omega
  · have := falls l u v
    have := falls r v w
    omega

def turn (runs : List Span) (p : Poly) :=
  if p.y = 0 then 0 else RunEnvelope.boundary runs (right p)

variable {runs : List Span}

theorem turn_le (normal : Normal runs) (p : Poly) : turn runs p ≤ size runs := by
  rw [turn,← length]
  split
  · exact Nat.zero_le _
  rw [RunEnvelope.boundary_eq normal (increasing p)]
  exact List.findIdx_le_length

theorem turn_at (normal : Normal runs) (p : Poly) {i : Nat}
    (legal : i < (values runs).length) :
    right p (values runs)[i] = true ↔ turn runs p ≤ i := by
  rw [turn]
  split
  · next h => simp [right,h]
  exact RunEnvelope.boundary_at normal (increasing p) legal

def observe (p : Poly) (input : Bool) := shape input ∘ eval p

private theorem steady (normal : Normal runs) (p : Poly) (input : Bool)
    {i j k : Nat} (l : i ≤ j) (r : j ≤ k) (bound : k < size runs)
    (half : k < turn runs p ∨ turn runs p ≤ i)
    (equal : atRank runs (observe p input) i = atRank runs (observe p input) k) :
    atRank runs (observe p input) i = atRank runs (observe p input) j := by
  have hk : k < (values runs).length := by rw [length]; exact bound
  have hj : j < (values runs).length := by omega
  have hi : i < (values runs).length := by omega
  have same : right p (values runs)[i] = right p (values runs)[k] := by
    rw [Bool.eq_iff_iff,turn_at normal p hi,turn_at normal p hk]
    omega
  obtain ⟨a,b⟩ := side (RunEnvelope.sorted_at normal hj l) (RunEnvelope.sorted_at normal hk r) same
  simp only [atRank,select_eq,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hk,Option.map_some,Option.some.injEq] at equal ⊢
  exact CellProfiles.stable a b equal

private def segment (view : Nat → Option (Bool × Nat)) (start stop : Nat) :=
  if start < stop then start :: cuts view start (stop-1) else []

private theorem segment_iff (normal : Normal runs) (p : Poly) (input : Bool) (start stop i : Nat)
    (within : stop ≤ size runs) (half : stop ≤ turn runs p ∨ turn runs p ≤ start) :
    let view := atRank runs (observe p input)
    i ∈ segment view start stop ↔
      start ≤ i ∧ i < stop ∧ (i = start ∨ view (i-1) ≠ view i) := by
  dsimp only
  rw [segment]
  split
  · rw [List.mem_cons,cuts_iff _ _ _ (by omega)]
    · rw [show i ≤ stop-1 ↔ i < stop by omega]
      by_cases eq : i = start
      · simp [*]
      · simp [eq,show start ≤ i ↔ start < i by omega]
    · intro a x b lower l r upper eq
      exact steady normal p input l r (by omega) (by omega) eq
  · simp; omega

def ranks (runs : List Span) (p : Poly) (input : Bool) :=
  let mid := turn runs p
  let view := atRank runs (observe p input)
  segment view 0 mid ++ segment view mid (size runs)

-- At an interior turn the second segment contributes its first
-- rank, even when its predecessor has the same sign and width.
theorem ranks_iff (normal : Normal runs) (p : Poly) (input : Bool) (i : Nat) :
    let view := atRank runs (observe p input)
    i ∈ ranks runs p input ↔
      i < size runs ∧ (i = 0 ∨ i = turn runs p ∨ view (i-1) ≠ view i) := by
  have bound := turn_le normal p
  dsimp only [ranks]
  have first := segment_iff normal p input 0 _ i bound (.inl (Nat.le_refl _))
  have last := segment_iff normal p input _ _ i (Nat.le_refl _) (.inr (Nat.le_refl _))
  dsimp only at first last
  rw [List.mem_append,first,last]
  by_cases lt : i < turn runs p
  · simp [lt,Nat.not_le.mpr lt,show i < size runs by omega,show i ≠ turn runs p by omega]
  · by_cases zero : i = 0
    · have hit : turn runs p = 0 := by omega
      simp [zero,hit]
    · simp [lt,Nat.le_of_not_gt lt,zero]

abbrev Cell := Poly × Bool

def probes (runs : List Span) (cells : List Cell) :=
  let tests := 0 :: (size runs-1) :: cells.flatMap (fun c => ranks runs c.1 c.2)
  (Std.HashSet.ofList (tests.filterMap (select runs))).toList

private theorem seen {cells : List Cell} {x : Int} :
    x ∈ probes runs cells ↔ ∃ i ∈ 0 :: (size runs-1) :: cells.flatMap
      (fun c => ranks runs c.1 c.2), select runs i = some x := by
  simp [probes,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.mem_filterMap]

theorem legal {x cells} (probe : x ∈ probes runs cells) : x ∈ values runs := by
  obtain ⟨_,_,hit⟩ := seen.mp probe
  rw [select_eq] at hit
  exact List.mem_of_getElem? hit

-- Different fields may turn at different points. Sharing their
-- probe ranks preserves the whole observation on one and the same
-- original witness, in the order supplied by the caller.
theorem representative {x} (normal : Normal runs) (inside : x ∈ values runs) (cells) :
    ∃ y ∈ probes runs cells, y ≤ x ∧
      ∀ c ∈ cells, observe c.1 c.2 x = observe c.1 c.2 y := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp inside
  rw [← select_eq] at hit
  induction i generalizing x with
  | zero => exact ⟨x,seen.mpr ⟨0,List.mem_cons_self,hit⟩,Int.le_refl _,fun _ _ => rfl⟩
  | succ i ih =>
    by_cases tested : i+1 ∈ cells.flatMap (fun c => ranks runs c.1 c.2)
    · exact ⟨x,seen.mpr ⟨i+1,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tested),hit⟩,
        Int.le_refl _,fun _ _ => rfl⟩
    rw [select_eq] at hit
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    have prev : i < (values runs).length := by omega
    have before : select runs i = some (values runs)[i] := by
      rw [select_eq,List.getElem?_eq_getElem prev]
    obtain ⟨y,probe,le,agree⟩ := ih (List.getElem_mem prev) before
    refine ⟨y,probe,Int.le_trans le (RunEnvelope.sorted_at normal h (by omega)),?_⟩
    intro c member
    have missed : i+1 ∉ ranks runs c.1 c.2 :=
      fun yes => tested (List.mem_flatMap.mpr ⟨c,member,yes⟩)
    have eq : atRank runs (observe c.1 c.2) i = atRank runs (observe c.1 c.2) (i+1) :=
      Classical.byContradiction fun change => missed
        ((ranks_iff normal c.1 c.2 _).mpr ⟨by rwa [← length],.inr (.inr change)⟩)
    simp only [atRank,before,select_eq,List.getElem?_eq_getElem h,Option.map_some,
      Option.some.injEq] at eq
    exact eq.symm.trans (agree c member)

#print axioms direction
#print axioms side
#print axioms turn_at
#print axioms ranks_iff
#print axioms representative
end No.QuadraticProfiles
