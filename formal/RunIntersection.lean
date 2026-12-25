import RankedRuns
import AffineView
import Progression

/- Intersect preimages in a common signed parameter. Compare only the
   two runs at the cursors. Empty preimages still cost a comparison. -/
namespace No.RankedRuns
open AffineView (View)

-- For nonzero steps, the lower endpoint rounds up even at negative
-- values. An empty integer preimage has its high endpoint below its low.
def preimage (p : Progression) (s : Span) : Span :=
  if p.step < 0 then
    ⟨-((s.high - p.offset) / -p.step),(p.offset - s.low) / -p.step⟩
  else
    ⟨-((p.offset - s.low) / p.step),(s.high - p.offset) / p.step⟩

private def orient (p : Progression) (runs : List Span) :=
  if p.step < 0 then runs.reverse else runs

private def flip (p : Progression) : Progression := ⟨-p.step,p.offset⟩

private def walk (l r : Progression) (left right : List Span) (work : Nat) : Option (Option Int) × Nat :=
  match left,right with
  | [],_ | _,[] => (some none,work)
  | x::xs,y::ys =>
    match work with
    | 0 | 1 => (none,0)
    | n+2 =>
      let a := preimage l x
      let b := preimage r y
      -- Empty left takes priority. For nonempty heads retire the
      -- interval that lies entirely before the other one.
      if a.high < a.low ∨ (b.low ≤ b.high ∧ a.high < b.low) then walk l r xs right (n+1)
      else if b.high < b.low ∨ b.high < a.low then walk l r left ys (n+1)
      else (some (some (max a.low b.low)),n+1)
termination_by structural work

-- Traverse the left physical runs in ascending order. A negative
-- left step changes the direction of the shared parameter on both sides.
def meetAlong (l r : Progression) (left right : List Span) (work : Nat) :=
  if l.step < 0 then
    let result := walk (flip l) (flip r) left (orient (flip r) right) work
    (result.1.map (Option.map Neg.neg),result.2)
  else walk l r left (orient r right) work

def disjointAlong (l r : Progression) (left right : List Span) (work : Nat) :=
  let result := meetAlong l r left right work
  (decide (result.1 = some none),result.2)

def identity : Progression := ⟨1,0⟩

def affine (f : View) : Progression := ⟨if f.reflected then -1 else 1,f.offset⟩

@[simp] theorem identity_eval (x : Int) : identity.eval x = x := by
  simp [identity,Progression.eval]

@[simp] theorem affine_eval (f : View) (x : Int) : (affine f).eval x = f.eval x := by
  cases h : f.reflected <;> simp [affine,View.eval,Progression.eval,h] <;> omega

def separated (f : View) (left right : List Span) (work : Nat) :=
  disjointAlong (affine f) identity left right work

variable {l r : Progression} {left right : List Span} {work : Nat}

theorem preimage_iff (a : l.step ≠ 0) (s : Span) (t : Int) :
    (preimage l s).has t ↔ s.has (l.eval t) := by
  simp only [preimage,Span.has,Progression.eval]
  split <;> dsimp only
  · have pos : 0 < -l.step := by omega
    have lo := Int.le_ediv_iff_mul_le (a := -t) (b := s.high - l.offset) pos
    have hi := Int.le_ediv_iff_mul_le (a := t) (b := l.offset - s.low) pos
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_comm] at lo
    rw [Int.mul_neg,Int.mul_comm] at hi
    omega
  · have pos : 0 < l.step := by omega
    have lo := Int.le_ediv_iff_mul_le (a := -t) (b := l.offset - s.low) pos
    have hi := Int.le_ediv_iff_mul_le (a := t) (b := s.high - l.offset) pos
    rw [Int.neg_mul,Int.mul_comm] at lo
    rw [Int.mul_comm] at hi
    omega

-- Preimages can touch even when the original runs are separated.
-- Monotone lower endpoints suffice to justify advancing either cursor.
private def Ordered (xs : List Span) := xs.Pairwise (fun a b => a.low ≤ b.low)

private theorem ordered (a : l.step ≠ 0) (x : Normal left) :
    Ordered ((orient l left).map (preimage l)) := by
  rw [Ordered,List.pairwise_map]
  unfold orient
  split
  · rename_i neg
    rw [List.pairwise_reverse]
    apply x.2.imp_of_mem
    intro s t _ ht gap
    simp only [preimage,if_pos neg]
    have := x.1 t ht
    exact Int.neg_le_neg (Int.ediv_le_ediv (by omega) (by omega))
  · rename_i pos
    apply x.2.imp_of_mem
    intro s t hs _ gap
    simp only [preimage,if_neg pos]
    have := x.1 s hs
    exact Int.neg_le_neg (Int.ediv_le_ediv (by omega) (by omega))

private def Apart (xs ys : List Span) := ∀ x ∈ values xs, x ∉ values ys

private theorem translated (a : l.step ≠ 0) (xs : List Span) (t : Int) :
    t ∈ values ((orient l xs).map (preimage l)) ↔ l.eval t ∈ values xs := by
  have mem (s : Span) : s ∈ orient l xs ↔ s ∈ xs := by
    unfold orient
    split <;> simp
  simp only [mem_values,List.mem_map,mem]
  constructor
  · rintro ⟨_,⟨s,hit,rfl⟩,live⟩
    exact ⟨s,hit,(preimage_iff a s t).mp live⟩
  · rintro ⟨s,hit,live⟩
    exact ⟨_,⟨s,hit,rfl⟩,(preimage_iff a s t).mpr live⟩

private theorem apart_flip : Apart left right ↔ Apart right left :=
  ⟨fun ok x r l => ok x l r,fun ok x l r => ok x r l⟩

private theorem drop {x y : Span} (ok : Ordered (y::right))
    (skip : x.high < x.low ∨ x.high < y.low) :
    Apart (x::left) (y::right) ↔ Apart left (y::right) := by
  constructor
  · intro h n a
    exact h n (List.mem_append_right _ a)
  · intro h n a b
    rcases List.mem_append.mp a with first | tail
    · have ⟨_,_⟩ := (x.mem n).mp first
      obtain ⟨s,found,lower,_⟩ := (mem_values ..).mp b
      rcases List.mem_cons.mp found with rfl | later
      · omega
      have := (List.pairwise_cons.mp ok).1 s later
      omega
    · exact h n tail b

private theorem overlap {x y : Span} (l : ¬x.high < x.low) (r : ¬y.high < y.low)
    (a : ¬x.high < y.low) (b : ¬y.high < x.low) : ¬ Apart (x::left) (y::right) := by
  intro h
  exact h (max x.low y.low)
    ((mem_values ..).mpr ⟨x,List.mem_cons_self,by simp [Span.has]; omega⟩)
    ((mem_values ..).mpr ⟨y,List.mem_cons_self,by simp [Span.has]; omega⟩)

-- A comparison retires at least one run, unless it terminates
-- immediately on a common point or exhausts the allowance.
private theorem cost (l r : Progression) (left right : List Span) (work : Nat) :
    (walk l r left right work).2 ≤ work ∧
    work - (walk l r left right work).2 ≤ left.length + right.length := by
  fun_induction walk l r left right work <;> simp_all <;> omega

private theorem correct
    (x : Ordered (left.map (preimage l))) (y : Ordered (right.map (preimage r)))
    (live : (walk l r left right work).1 = some none ∨ left.length + right.length ≤ work) :
    (walk l r left right work).1 = some none ↔
      Apart (left.map (preimage l)) (right.map (preimage r)) := by
  induction work using Nat.strongRecOn generalizing left right with
  | ind n ih =>
    cases left with
    | nil => simp [walk,Apart,values]
    | cons a as =>
      cases right with
      | nil => simp [walk,Apart,values]
      | cons b bs =>
        match n with
        | 0 => simp [walk] at live
        | 1 => simp [walk] at live; omega
        | k+2 =>
          rw [walk] at live ⊢
          simp only [List.map_cons] at x y ⊢
          split at live
          · rename_i first
            rw [if_pos first,drop y (Or.imp_right And.right first)]
            apply ih (k+1) (by omega) (left := as) (right := b::bs)
              (List.pairwise_cons.mp x).2 y
            exact live.imp_right (by simp only [List.length_cons]; omega)
          rename_i first
          rw [if_neg first]
          split at live
          · rename_i second
            rw [if_pos second,apart_flip,drop x second,apart_flip]
            apply ih (k+1) (by omega) (left := a::as) (right := bs)
              x (List.pairwise_cons.mp y).2
            exact live.imp_right (by simp only [List.length_cons]; omega)
          rename_i second
          rw [if_neg second]
          exact iff_of_false (by simp) (overlap (by omega) (by omega) (by omega) (by omega))

private theorem orient_length (p : Progression) (runs : List Span) :
    (orient p runs).length = runs.length := by unfold orient; split <;> simp

theorem meetAlong_work (l r : Progression) (left right : List Span) (work : Nat) :
    (meetAlong l r left right work).2 ≤ work ∧
    work - (meetAlong l r left right work).2 ≤ left.length + right.length := by
  unfold meetAlong
  split
  · simpa only [orient_length] using cost (flip l) (flip r) left (orient (flip r) right) work
  · simpa only [orient_length] using cost l r left (orient r right) work

private theorem forward (a : 0 < l.step) (b : r.step ≠ 0) (x : Normal left) (y : Normal right)
    (live : (walk l r left (orient r right) work).1 = some none ∨ left.length + right.length ≤ work) :
    (walk l r left (orient r right) work).1 = some none ↔
      ∀ t, l.eval t ∈ values left → r.eval t ∉ values right := by
  have nz : l.step ≠ 0 := by omega
  have direct : orient l left = left := by simp [orient,show ¬l.step < 0 by omega]
  have sorted := ordered nz x
  rw [direct] at sorted
  rw [correct sorted (ordered b y) (by rwa [orient_length])]
  have iff' := translated nz left
  rw [direct] at iff'
  simp only [Apart,iff',translated b]

private theorem neg_empty (s : Option (Option Int)) :
    s.map (Option.map Neg.neg) = some none ↔ s = some none := by
  rcases s with _ | _ | k <;> simp

private theorem along (a : l.step ≠ 0) (b : r.step ≠ 0) (x : Normal left) (y : Normal right)
    (live : (meetAlong l r left right work).1 = some none ∨ left.length + right.length ≤ work) :
    (meetAlong l r left right work).1 = some none ↔
      ∀ t, l.eval t ∈ values left → r.eval t ∉ values right := by
  unfold meetAlong at live ⊢
  split at live
  · rename_i neg
    simp only [if_pos neg,neg_empty] at live ⊢
    rw [forward (by simp [flip,neg]) (by simpa [flip] using b) x y live]
    have eq (p : Progression) (t : Int) : (flip p).eval t = p.eval (-t) := by
      simp [flip,Progression.eval,Int.mul_neg,Int.neg_mul]
    constructor
    · intro h t
      simpa only [eq,Int.neg_neg] using h (-t)
    · intro h t
      simp only [eq]
      exact h (-t)
  · rename_i pos
    rw [if_neg pos]
    exact forward (by omega) b x y live

theorem meetAlong_ok (a : l.step ≠ 0) (b : r.step ≠ 0) (x : Normal left) (y : Normal right)
    (ok : (meetAlong l r left right work).1 = some none) :
    ∀ t, l.eval t ∈ values left → r.eval t ∉ values right :=
  (along a b x y (.inl ok)).mp ok

private theorem walk_at {k : Int} (a : l.step ≠ 0) (b : r.step ≠ 0)
    (ok : (walk l r left right work).1 = some (some k)) :
    l.eval k ∈ values left ∧ r.eval k ∈ values right := by
  fun_induction walk l r left right work <;> try simp at ok
  · rename_i ih
    exact ⟨List.mem_append_right _ (ih ok).1,(ih ok).2⟩
  · rename_i ih
    exact ⟨(ih ok).1,List.mem_append_right _ (ih ok).2⟩
  · rename_i x xs y ys n p q first second
    refine ⟨(mem_values ..).mpr ⟨x,List.mem_cons_self,(preimage_iff a x k).mp ?_⟩,
      (mem_values ..).mpr ⟨y,List.mem_cons_self,(preimage_iff b y k).mp ?_⟩⟩
    · change p.has k
      unfold Span.has
      omega
    · change q.has k
      unfold Span.has
      omega

theorem meetAlong_at {t : Int} (a : l.step ≠ 0) (b : r.step ≠ 0)
    (ok : (meetAlong l r left right work).1 = some (some t)) :
    l.eval t ∈ values left ∧ r.eval t ∈ values right := by
  unfold meetAlong at ok
  split at ok
  · simp [Option.map_eq_some_iff] at ok
    obtain ⟨_,h,k,rfl,rfl⟩ := ok
    have hit := walk_at (l := flip l) (r := flip r) (by simpa [flip] using a)
      (by simpa [flip] using b) h
    unfold orient at hit
    split at hit <;> simpa [mem_values,flip,Progression.eval,Int.neg_mul,Int.mul_neg] using hit
  · have hit := walk_at a b ok
    unfold orient at hit
    split at hit <;> simpa [mem_values] using hit

theorem disjointAlong_work (l r : Progression) (left right : List Span) (work : Nat) :
    (disjointAlong l r left right work).2 ≤ work ∧
    work - (disjointAlong l r left right work).2 ≤ left.length + right.length :=
  meetAlong_work l r left right work

theorem disjointAlong_ok (a : l.step ≠ 0) (b : r.step ≠ 0) (x : Normal left) (y : Normal right)
    (ok : (disjointAlong l r left right work).1 = true) :
    ∀ t, l.eval t ∈ values left → r.eval t ∉ values right :=
  meetAlong_ok a b x y (of_decide_eq_true ok)

theorem disjointAlong_iff (a : l.step ≠ 0) (b : r.step ≠ 0) (x : Normal left) (y : Normal right)
    (enough : left.length + right.length ≤ work) :
    (disjointAlong l r left right work).1 = true ↔
      ∀ t, l.eval t ∈ values left → r.eval t ∉ values right :=
  decide_eq_true_iff.trans (along a b x y (.inr enough))

variable {f : View}

theorem affine_nonzero (f : View) : (affine f).step ≠ 0 := by
  simp only [affine]
  split <;> decide

private theorem transfer :
    (∀ t, (affine f).eval t ∈ values left → identity.eval t ∉ values right) ↔
      ∀ x ∈ values left, ∀ y ∈ values right, x ≠ f.eval y := by
  simp only [identity_eval,affine_eval]
  constructor
  · rintro disjoint _ x y hit rfl
    exact disjoint y x hit
  · exact fun apart y leftHit rightHit => apart _ leftHit y rightHit rfl

theorem separated_work (f : View) (left right : List Span) (work : Nat) :
    (separated f left right work).2 ≤ work ∧
    work - (separated f left right work).2 ≤ left.length + right.length :=
  disjointAlong_work (affine f) identity left right work

theorem separated_ok (l : Normal left) (r : Normal right)
    (ok : (separated f left right work).1 = true) :
    ∀ x ∈ values left, ∀ y ∈ values right, x ≠ f.eval y :=
  transfer.mp (disjointAlong_ok (r := identity) (affine_nonzero f) (by decide) l r ok)

theorem separated_iff (l : Normal left) (r : Normal right)
    (enough : left.length + right.length ≤ work) :
    (separated f left right work).1 = true ↔
      ∀ x ∈ values left, ∀ y ∈ values right, x ≠ f.eval y :=
  (disjointAlong_iff (r := identity) (affine_nonzero f) (by decide) l r enough).trans transfer

#print axioms preimage_iff
#print axioms meetAlong_work
#print axioms meetAlong_at
#print axioms meetAlong_ok
#print axioms disjointAlong_work
#print axioms disjointAlong_ok
#print axioms disjointAlong_iff
#print axioms separated_work
#print axioms separated_ok
#print axioms separated_iff
end No.RankedRuns
