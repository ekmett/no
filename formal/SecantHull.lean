import ProductSecants

/- A minimum secant slope from a query to the right of an upper hull.
   We compare slopes without division, including negative numerators.
   Only the selected point contributes an integer division. -/
namespace No.ProductBounds.Secants

structure Point where
  x : Int
  y : Int
  deriving Inhabited

abbrev Hull := Array Point
def pt (a : Hull) (i : Nat) := a[i]?.getD default
def Turn (a b c : Point) := above a.x a.y b.x b.y c.x c.y
instance (a b c : Point) : Decidable (Turn a b c) := by unfold Turn above; infer_instance

def Under (s : Int) (q p : Point) := p.y ≤ line s q.x q.y p.x
def Below (a : Hull) (s : Int) (q : Point) := ∀ i < a.size, Under s q (pt a i)
def Before (a : Hull) (x : Int) := ∀ i < a.size, (pt a i).x < x

structure Convex (a : Hull) : Prop where
  next : ∀ i, i+1 < a.size → (pt a i).x < (pt a (i+1)).x
  bend : ∀ i, i+2 < a.size → ¬Turn (pt a i) (pt a (i+1)) (pt a (i+2))

variable {a : Hull} {p q : Point} {i j : Nat} {s : Int}

private theorem pushed (p : Point) (lt : i < a.size) : pt (a.push p) i = pt a i := by
  simp [pt,Array.getElem?_push,Nat.ne_of_lt lt]

private theorem last (a : Hull) (p : Point) : pt (a.push p) a.size = p := by
  simp [pt]

private theorem popped (lt : i < a.size-1) : pt a.pop i = pt a i := by
  simp only [pt,Array.getElem?_pop,if_pos lt]

-- The same point can remove arbitrarily many previous vertices.
-- Each removal preserves all lower constraints on affine lines.
def push (a : Hull) (p : Point) : Hull :=
  if 2 ≤ a.size ∧ Turn (pt a (a.size-2)) (pt a (a.size-1)) p then
    push a.pop p
  else a.push p
termination_by a.size
decreasing_by rw [Array.size_pop]; omega

theorem empty : Convex #[] :=
  ⟨by simp, by simp⟩

private theorem Convex.pop (ok : Convex a) : Convex a.pop := by
  constructor
  · intro i h
    rw [Array.size_pop] at h
    rw [popped (by omega),popped (by omega)]
    exact ok.next _ (by omega)
  · intro i h
    rw [Array.size_pop] at h
    rw [popped (by omega),popped (by omega),popped (by omega)]
    exact ok.bend _ (by omega)

private theorem Convex.append (ok : Convex a) (before : Before a p.x)
    (keep : ¬(2 ≤ a.size ∧ Turn (pt a (a.size-2)) (pt a (a.size-1)) p)) :
    Convex (a.push p) := by
  constructor
  · intro i h
    rw [Array.size_push] at h
    rw [pushed p (by omega)]
    by_cases tail : i+1 = a.size
    · rw [tail,last]; exact before _ (by omega)
    · rw [pushed p (by omega)]; exact ok.next _ (by omega)
  · intro i h
    rw [Array.size_push] at h
    rw [pushed p (by omega),pushed p (by omega)]
    by_cases tail : i+2 = a.size
    · rw [tail,last]
      intro bad
      exact keep ⟨by omega,by rw [show a.size-2 = i by omega,show a.size-1 = i+1 by omega]; exact bad⟩
    · rw [pushed p (by omega)]; exact ok.bend _ (by omega)

theorem push_ok {a : Hull} (ok : Convex a) (before : Before a p.x) :
    Convex (push a p) ∧ (∀ x, p.x < x → Before (push a p) x) ∧
    (∀ s q, Below (push a p) s q ↔ Below a s q ∧ Under s q p) := by
  rw [push]
  split
  · rename_i pop
    have prev : Before a.pop p.x := by
      intro i h; rw [Array.size_pop] at h
      rw [popped h]; exact before _ (by omega)
    obtain ⟨shape,bounds,lines⟩ := push_ok ok.pop prev
    refine ⟨shape,bounds,?_⟩
    intro s q
    rw [lines]
    constructor
    · rintro ⟨old,yes⟩
      refine ⟨?_,yes⟩
      intro i h
      by_cases tail : i = a.size-1
      · have first := old (a.size-2) (by rw [Array.size_pop]; omega)
        rw [popped (by omega)] at first
        have lt := ok.next (a.size-2) (by omega)
        rw [show a.size-2+1 = a.size-1 by omega] at lt
        rw [tail]
        exact redundant lt (before _ (by omega)) pop.2 first yes
      · rw [← popped (by omega : i < a.size-1)]
        exact old _ (by rw [Array.size_pop]; omega)
    · rintro ⟨old,yes⟩
      refine ⟨?_,yes⟩
      intro i h; rw [Array.size_pop] at h
      rw [popped h]; exact old _ (by omega)
  · rename_i keep
    refine ⟨ok.append before keep,?_,?_⟩
    · intro x gt i h; rw [Array.size_push] at h
      by_cases tail : i = a.size
      · rwa [tail,last]
      · rw [pushed p (by omega)]; exact Int.lt_trans (before _ (by omega)) gt
    · intro s q
      constructor
      · intro all
        exact ⟨fun i h => by rw [← pushed p h]; exact all _ (by simp; omega),
          by rw [← last a p]; exact all _ (by simp)⟩
      · rintro ⟨old,yes⟩ i h
        rw [Array.size_push] at h
        by_cases tail : i = a.size
        · rwa [tail,last]
        · rw [pushed p (by omega)]; exact old _ (by omega)
termination_by a.size
decreasing_by rw [Array.size_pop]; omega

-- Cross multiplying by positive distances from the query transports
-- the test on an arbitrary line, with no rounding at either endpoint.
private theorem pass {b : Point} (ap : p.x < q.x) (bp : b.x < q.x)
    (slope : (q.y-p.y)*(q.x-b.x) ≤ (q.y-b.y)*(q.x-p.x))
    (test : Under s q p) : Under s q b := by
  unfold Under line at *
  have yes : s*(q.x-p.x) ≤ q.y-p.y := by omega
  have h := Int.mul_le_mul_of_nonneg_right yes (by omega : 0 ≤ q.x-b.x)
  have eq : s*(q.x-p.x)*(q.x-b.x) = s*(q.x-b.x)*(q.x-p.x) := by grind
  have := Int.le_of_mul_le_mul_right (a:=q.x-p.x)
    (show s*(q.x-b.x)*(q.x-p.x) ≤ (q.y-b.y)*(q.x-p.x) by omega) (by omega)
  omega

def turn (a : Hull) (q : Point) (i : Nat) := Turn (pt a i) (pt a (i+1)) q
instance (a : Hull) (q : Point) (i : Nat) : Decidable (turn a q i) := by unfold turn; infer_instance

private theorem onwards (ok : Convex a) (before : Before a q.x)
    (inside : i+2 < a.size) (h : turn a q i) : turn a q (i+1) :=
  monotone (ok.next i (by omega)) (ok.next (i+1) inside) (before _ inside) (ok.bend i inside) h

private theorem right (ok : Convex a) (before : Before a q.x) (ij : i ≤ j) (lt : j < a.size)
    (h : turn a q i) (yes : Under s q (pt a i)) :
    Under s q (pt a j) ∧ (j+1 < a.size → turn a q j) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨yes,fun _ => h⟩
  | succ j ih =>
    by_cases same : i = j+1
    · subst i; exact ⟨yes,fun _ => h⟩
    obtain ⟨atJ,next⟩ := ih (by omega) (by omega)
    have rel := next lt
    exact ⟨pass (before j (by omega)) (before _ lt) ((tangent ..).mp rel) atJ,
      fun bound => onwards ok before bound rel⟩

private theorem left (ok : Convex a) (before : Before a q.x) (ji : j ≤ i) (lt : i+1 < a.size)
    (h : ¬turn a q i) (yes : Under s q (pt a (i+1))) : Under s q (pt a j) := by
  have step {k : Nat} (inside : k+1 < a.size) (no : ¬turn a q k) (ok : Under s q (pt a (k+1))) :
      Under s q (pt a k) :=
    pass (before _ inside) (before _ (by omega))
      (Int.le_of_lt (Int.lt_of_not_ge fun eq => no ((tangent ..).mpr eq))) ok
  induction i with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact step lt h yes
  | succ i ih =>
    have mid := step lt h yes
    by_cases same : j = i+1
    · rwa [same]
    exact ih (by omega) (by omega) (fun turn => h (onwards ok before lt turn)) mid

-- The first segment whose extension is below the query starts at a
-- minimum tangent. If no segment qualifies, use the final vertex.
def seek (a : Hull) (q : Point) (l r : Nat) : Nat :=
  if l < r then
    let i := l+(r-l)/2
    if turn a q i then seek a q l i else seek a q (i+1) r
  else l
termination_by r-l
decreasing_by all_goals omega

theorem seek_ok (ok : Convex a) (before : Before a q.x) (l r : Nat)
    (ordered : l ≤ r) (inside : r < a.size) :
    let n := seek a q l r
    l ≤ n ∧ n ≤ r ∧
      (Under s q (pt a n) ↔ ∀ i, l ≤ i → i ≤ r → Under s q (pt a i)) := by
  dsimp only
  rw [seek]
  split
  · let m := l+(r-l)/2
    have ml : l ≤ m := by unfold m; omega
    have mr : m < r := by unfold m; omega
    dsimp only
    split
    · rename_i yes
      obtain ⟨x,y,found⟩ := seek_ok ok before l m ml (by omega)
      refine ⟨x,Nat.le_trans y (Nat.le_of_lt mr),?_⟩
      rw [found]
      constructor
      · intro all i lo hi
        by_cases here : i ≤ m
        · exact all i lo here
        exact (right ok before (by omega : m ≤ i) (by omega) yes (all _ ml (Nat.le_refl _))).1
      · exact fun all i lo hi => all i lo (by omega)
    · rename_i no
      obtain ⟨x,y,found⟩ := seek_ok ok before (m+1) r mr inside
      refine ⟨Nat.le_trans (by omega) x,y,?_⟩
      rw [found]
      constructor
      · intro all i lo hi
        by_cases here : m+1 ≤ i
        · exact all i here hi
        exact left ok before (by omega : i ≤ m) (by omega) no (all _ (Nat.le_refl _) mr)
      · exact fun all i lo hi => all i (by omega) hi
  · have eq : l = r := by omega
    subst r
    exact ⟨Nat.le_refl _,Nat.le_refl _,⟨fun yes i x y => (Nat.le_antisymm x y) ▸ yes,
      fun all => all _ (Nat.le_refl _) (Nat.le_refl _)⟩⟩
termination_by r-l
decreasing_by all_goals omega

def permits (k : Option Int) (s : Int) := ∀ t ∈ k, s ≤ t

def slope (a : Hull) (q : Point) : Option Int :=
  if a.size = 0 then none
  else
    let p := pt a (seek a q 0 (a.size-1))
    some ((q.y-p.y)/(q.x-p.x))

theorem slope_iff (ok : Convex a) (before : Before a q.x) (s : Int) :
    permits (slope a q) s ↔ Below a s q := by
  rw [slope]
  split
  · rename_i zero; simp [permits,Below,zero]
  · rename_i pos
    let n := seek a q 0 (a.size-1)
    obtain ⟨_,hi,exactAt⟩ := seek_ok (s:=s) ok before 0 (a.size-1) (Nat.zero_le _) (by omega)
    have within : n < a.size := Nat.lt_of_le_of_lt hi (by omega)
    have right := before n within
    have div : permits (some ((q.y-(pt a n).y)/(q.x-(pt a n).x))) s ↔
        Under s q (pt a n) := by
      simp only [permits,Option.mem_def,Option.some.injEq,forall_eq']
      rw [Int.le_ediv_iff_mul_le (by omega),Under,line]
      omega
    rw [div,exactAt]
    exact ⟨fun all i lt => all i (Nat.zero_le _) (by omega),
      fun yes i _ le => yes i (by omega)⟩

#print axioms push_ok
#print axioms seek_ok
#print axioms slope_iff
end No.ProductBounds.Secants
