import RankedRuns
import AffineView

/- Intersect closed signed runs in the left coordinate. Reflections
   reverse both the order of runs and each pair of endpoints. Compare
   only the current heads, without expanding a single run. -/
namespace No.RankedRuns
open AffineView (View)

private def image (f : View) (s : Span) : Span :=
  if f.reflected then ⟨f.eval s.high,f.eval s.low⟩
  else ⟨f.eval s.low,f.eval s.high⟩

private def orient (f : View) (right : List Span) :=
  if f.reflected then right.reverse else right

private def walk (f : View) (left right : List Span) (work : Nat) : Bool × Nat :=
  match left,right with
  | [],_ | _,[] => (true,work)
  | x::xs,y::ys =>
    match work with
    | 0 | 1 => (false,0)
    | n+2 =>
      let current := image f y
      if x.high < current.low then walk f xs right (n+1)
      else if current.high < x.low then walk f left ys (n+1)
      else (false,n+1)
termination_by structural work

def separated (f : View) (left right : List Span) (work : Nat) :=
  walk f left (orient f right) work

variable {f : View} {left right : List Span} {work : Nat}

private theorem normal_image (f : View) (ok : Normal right) :
    Normal ((orient f right).map (image f)) := by
  constructor
  · intro s mem
    obtain ⟨t,inside,rfl⟩ := List.mem_map.mp mem
    have good := ok.1 t (by unfold orient at inside; split at inside <;> simpa using inside)
    cases sign : f.reflected <;> simp [image,View.eval,sign] <;> omega
  · rw [List.pairwise_map]
    unfold orient
    split
    · rename_i reflected
      rw [List.pairwise_reverse]
      apply ok.2.imp
      intro x y gap
      simp [image,View.eval,reflected]
      omega
    · rename_i direct
      apply ok.2.imp
      intro x y gap
      simp [image,View.eval,direct]
      omega

private theorem in_image (f : View) (s : Span) (x : Int) :
    (image f s).has (f.eval x) ↔ s.has x := by
  cases sign : f.reflected <;> simp [image,Span.has,View.eval,sign] <;> omega

private def Apart (xs ys : List Span) := ∀ x ∈ values xs, x ∉ values ys

private theorem transfer :
    Apart left ((orient f right).map (image f)) ↔
      ∀ x ∈ values left, ∀ y ∈ values right, x ≠ f.eval y := by
  have same (s : Span) : s ∈ orient f right ↔ s ∈ right := by
    unfold orient
    split <;> simp
  constructor
  · rintro disjoint _ l y r rfl
    apply disjoint _ l
    obtain ⟨s,member,hit⟩ := (mem_values ..).mp r
    exact (mem_values ..).mpr ⟨_,List.mem_map_of_mem ((same s).mpr member),(in_image f s y).mpr hit⟩
  · intro disjoint x l r
    obtain ⟨_,member,hit⟩ := (mem_values ..).mp r
    obtain ⟨s,r',rfl⟩ := List.mem_map.mp member
    have origin : s.has (f.inverse.eval x) := (in_image f s _).mp (by simpa using hit)
    exact disjoint x l _ ((mem_values ..).mpr ⟨s,(same s).mp r',origin⟩) (f.undo x).symm

private theorem apart_flip : Apart left right ↔ Apart right left :=
  ⟨fun ok x r l => ok x l r,fun ok x l r => ok x r l⟩

private theorem rest {x : Span} (ok : Normal (x::left)) : Normal left :=
  ⟨(List.forall_mem_cons.mp ok.1).2,(List.pairwise_cons.mp ok.2).2⟩

-- If one head lies strictly before the other, none of its points
-- occurs anywhere in the other list. This justifies advancing it.
private theorem drop {x y : Span} (ok : Normal (y::right)) (lt : x.high < y.low) :
    Apart (x::left) (y::right) ↔ Apart left (y::right) := by
  constructor
  · intro h n a
    exact h n (List.mem_append_right _ a)
  · intro h n a b
    rcases List.mem_append.mp a with first | tail
    · have upper := ((Span.mem x n).mp first).2
      obtain ⟨s,found,lower,_⟩ := (mem_values ..).mp b
      rcases List.mem_cons.mp found with rfl | later
      · omega
      have before := (List.pairwise_cons.mp ok.2).1 s later
      have := ok.1 y List.mem_cons_self
      omega
    · exact h n tail b

private theorem overlap {x y : Span} (l : Normal (x::left)) (r : Normal (y::right))
    (a : ¬x.high < y.low) (b : ¬y.high < x.low) : ¬ Apart (x::left) (y::right) := by
  intro h
  have wx := l.1 x List.mem_cons_self
  have wy := r.1 y List.mem_cons_self
  exact h (max x.low y.low)
    ((mem_values ..).mpr ⟨x,List.mem_cons_self,by simp [Span.has]; omega⟩)
    ((mem_values ..).mpr ⟨y,List.mem_cons_self,by simp [Span.has]; omega⟩)

-- A comparison retires at least one run, unless it terminates
-- immediately on a common point or exhausts the allowance.
private theorem cost (f : View) (left right : List Span) (work : Nat) :
    (walk f left right work).2 ≤ work ∧
    work - (walk f left right work).2 ≤ left.length + right.length := by
  fun_induction walk f left right work <;> simp_all <;> omega

private theorem correct (l : Normal left) (r : Normal (right.map (image f)))
    (live : (walk f left right work).1 = true ∨ left.length + right.length ≤ work) :
    (walk f left right work).1 = true ↔ Apart left (right.map (image f)) := by
  induction work using Nat.strongRecOn generalizing left right with
  | ind n ih =>
    cases left with
    | nil => simp [walk,Apart,values]
    | cons x xs =>
      cases right with
      | nil => simp [walk,Apart,values]
      | cons y ys =>
        match n with
        | 0 => simp [walk] at live
        | 1 => simp [walk] at live; omega
        | k+2 =>
          rw [walk] at live ⊢
          simp only [List.map_cons] at r ⊢
          by_cases first : x.high < (image f y).low
          · rw [if_pos first] at live ⊢
            rw [drop r first]
            apply ih (k+1) (by omega) (right := y :: ys) (rest l) r
            exact live.imp_right (by simp only [List.length_cons]; omega)
          rw [if_neg first] at live ⊢
          by_cases second : (image f y).high < x.low
          · rw [if_pos second] at live ⊢
            rw [apart_flip,drop l second,apart_flip]
            apply ih (k+1) (by omega) l (rest r)
            exact live.imp_right (by simp only [List.length_cons]; omega)
          rw [if_neg second]
          exact iff_of_false (by simp) (overlap l r first second)

theorem separated_work (f : View) (left right : List Span) (work : Nat) :
    (separated f left right work).2 ≤ work ∧
    work - (separated f left right work).2 ≤ left.length + right.length := by
  have used := cost f left (orient f right) work
  have size : (orient f right).length = right.length := by unfold orient; split <;> simp
  rw [size] at used
  exact used

theorem separated_ok (l : Normal left) (r : Normal right)
    (ok : (separated f left right work).1 = true) :
    ∀ x ∈ values left, ∀ y ∈ values right, x ≠ f.eval y :=
  transfer.mp ((correct l (normal_image f r) (.inl ok)).mp ok)

theorem separated_iff (l : Normal left) (r : Normal right)
    (enough : left.length + right.length ≤ work) :
    (separated f left right work).1 = true ↔
      ∀ x ∈ values left, ∀ y ∈ values right, x ≠ f.eval y := by
  have size : (orient f right).length = right.length := by unfold orient; split <;> simp
  exact (correct l (normal_image f r) (.inr (by rwa [size]))).trans transfer

#print axioms separated_work
#print axioms separated_ok
#print axioms separated_iff
end No.RankedRuns
