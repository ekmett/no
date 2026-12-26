import BalancedSum
import FlowBound

/- Transfer local width estimates through a balanced reduction. The
   honest profile allows both directions of a valid addition. Replay
   uses only retained capacities and forward affine definitions. -/
namespace No.BalancedSum
set_option autoImplicit false
open FlowBound (Closed Simple Span Driven Origin)

variable {lo mid hi x y t aux d B R : Nat} {xs : List Nat} {gs : List Gate}
    {h r : Nat → Nat} {free : Nat → Prop}

private theorem Branch.range (p : Branch lo hi x xs d gs) : lo ≤ hi := by
  induction p <;> omega

private theorem Branch.output (p : Branch lo hi x xs d gs) :
    x ∈ xs ∨ lo ≤ x ∧ x < hi := by
  cases p with
  | leaf => simp
  | join left right =>
    have := left.range
    have := right.range
    exact .inr (by omega)

private theorem Branch.dest (p : Branch lo hi x xs d gs) {a b z : Nat}
    (mem : Gate.add a b z ∈ gs) : lo ≤ z ∧ z < hi := by
  induction p with
  | leaf => contradiction
  | join left right hl hr =>
    have := left.range
    have := right.range
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with (hit|hit)|eq
    · have := hl hit; omega
    · have := hr hit; omega
    · cases eq; omega

private theorem Branch.simple (p : Branch lo hi x xs d gs) : Simple gs := by
  induction p with
  | leaf => simp [Simple]
  | join _ _ hl hr =>
    exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨hl,hr⟩,
      by simp [FlowBound.simple]⟩

theorem shape (t aux : Nat) (xs : List Nat) : Simple (equation t aux xs) := by
  suffices ∀ {hi d xs gs}, Row t aux hi xs d gs → Simple gs from this (layout t aux xs)
  intro hi d xs gs row
  cases row with
  | empty | single => simp [Simple,FlowBound.simple]
  | join left right =>
    exact List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨left.simple,right.simple⟩,by simp [FlowBound.simple]⟩

theorem destination {z : Nat} (mem : Gate.add x y z ∈ equation t aux xs) :
    z = t ∨ aux ≤ z ∧ z < aux+(xs.length-2) := by
  suffices ∀ {hi d xs gs}, Row t aux hi xs d gs → Gate.add x y z ∈ gs →
      z = t ∨ aux ≤ z ∧ z < hi from this (layout t aux xs) mem
  intro hi d xs gs row hit
  cases row with
  | empty => simp at hit; exact .inl hit.2.2
  | single => simp at hit
  | join left right =>
    have := left.range
    have := right.range
    simp only [List.mem_append,List.mem_singleton] at hit
    rcases hit with (here|here)|eq
    · have := left.dest here; omega
    · have := right.dest here; omega
    · cases eq; exact .inl rfl

#print axioms shape
#print axioms destination

-- A retained cell may restart at the base width. A computed cell
-- gains at most one bit beyond the larger of its two inputs.
private def Forward (gs : List Gate) (f : Nat → Nat) (base : Nat) :=
  ∀ a b z, Gate.add a b z ∈ gs → f z ≤ max base (max (f a) (f b) + 1)

private theorem Forward.mono {hs : List Gate}
    (step : Forward gs h B) (sub : hs ⊆ gs) : Forward hs h B :=
  fun a b z hit => step a b z (sub hit)

private theorem forward_join {a b : Nat} {hs : List Gate}
    (left : h x ≤ B+a ∧ Span h lo mid (B+a) ∧ Driven gs h (B+a))
    (right : h y ≤ B+b ∧ Span h mid hi (B+b) ∧ Driven hs h (B+b)) (z : Nat) :
    let cap := B+(max a b+1)
    max (h x) (h y)+1 ≤ cap ∧ Span h lo hi cap ∧ Driven (gs ++ hs ++ [.add x y z]) h cap := by
  obtain ⟨l,ls,ld⟩ := left
  obtain ⟨r,rs,rd⟩ := right
  have top : max (h x) (h y)+1 ≤ B+(max a b+1) := by omega
  refine ⟨top,?_,?_⟩
  · intro j lower upper
    by_cases low : j < mid
    · have := ls j lower low; omega
    · have := rs j (by omega) upper; omega
  · intro i j k mem ne neq
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with (hit|hit)|eq
    · have := ld i j k hit ne neq; omega
    · have := rd i j k hit ne neq; omega
    · cases eq; exact top

private theorem Branch.forward (p : Branch lo hi x xs d gs) (step : Forward gs h B)
    (leaves : ∀ i ∈ xs, h i ≤ B) :
    h x ≤ B+d ∧ Span h lo hi (B+d) ∧ Driven gs h (B+d) := by
  induction p with
  | leaf => exact ⟨leaves _ List.mem_cons_self,by intro j a b; omega,by simp [Driven]⟩
  | @join lo mid z x y l r a b gs hs left right hl hr =>
    obtain ⟨largs,rargs⟩ := List.forall_mem_append.mp leaves
    have lower := hl (step.mono fun _ m => List.mem_append_left _ (List.mem_append_left _ m)) largs
    have upper := hr (step.mono fun _ m => List.mem_append_left _ (List.mem_append_right _ m)) rargs
    obtain ⟨top,span,driven⟩ := forward_join lower upper z
    have last := step x y z (by simp)
    refine ⟨by omega,?_,driven⟩
    intro j first bound
    by_cases eq : j = z
    · subst j; omega
    · exact span j first (by omega)

private theorem Row.up (p : Row t aux hi xs d gs) (closed : Closed gs h free)
    (leaves : ∀ i ∈ xs, h i ≤ B)
    (scratch : ∀ j, aux ≤ j → j < hi → free j) (target : free t) :
    h t ≤ B + d ∧ Span h aux hi (B + d) := by
  cases p with
  | empty => exact ⟨by rw [closed.zero t (by simp) target]; omega,by intro j l u; omega⟩
  | single x =>
    exact ⟨Nat.le_trans (closed.eqR x t (by simp) target) (leaves x (by simp)),
      by intro j l u; omega⟩
  | @join mid hi x y l r a b left right hl hr =>
    have lbound := hl.range
    have rbound := hr.range
    have step : Forward (left++right) h B := by
      intro i j z hit
      have pos : aux ≤ z ∧ z < hi := by
        rcases List.mem_append.mp hit with row | row
        · have := hl.dest row; omega
        · have := hr.dest row; omega
      exact Nat.le_trans (closed.add i j z (List.mem_append_left _ hit)
        (scratch z pos.1 pos.2)) (Nat.le_max_right ..)
    obtain ⟨largs,rargs⟩ := List.forall_mem_append.mp leaves
    obtain ⟨top,span,_⟩ := forward_join (hl.forward (step.mono (List.subset_append_left ..)) largs)
      (hr.forward (step.mono (List.subset_append_right ..)) rargs) t
    exact ⟨Nat.le_trans (closed.add x y t (by simp) target) top,span⟩

theorem up (closed : Closed (equation t aux xs) h free) (leaves : ∀ i ∈ xs, h i ≤ B)
    (scratch : ∀ j, aux ≤ j → j < aux+(xs.length-2) → free j) (target : free t) :
    h t ≤ B + depth xs ∧ Span h aux (aux+(xs.length-2)) (B + depth xs) :=
  (layout t aux xs).up closed leaves scratch target

#print axioms up

private theorem Branch.writable (p : Branch lo hi x xs d gs)
    (scratch : ∀ j, lo ≤ j → j < hi → free j) (leaves : ∀ i ∈ xs, free i) : free x :=
  p.output.elim (leaves x) (fun h => scratch _ h.1 h.2)

private theorem Branch.down (p : Branch lo hi x xs d gs) (closed : Closed gs h free)
    (target : h x ≤ B) (scratch : ∀ j, lo ≤ j → j < hi → free j)
    (leaves : ∀ i ∈ xs, free i) :
    (∀ i ∈ xs, h i ≤ B) ∧ Span h lo hi B := by
  induction p with
  | leaf => exact ⟨by simpa using target,by intro j l u; omega⟩
  | @join lo mid z x y l r a b gs hs left right hl hr =>
    have := left.range
    have := right.range
    obtain ⟨largs,rargs⟩ := List.forall_mem_append.mp leaves
    have fs : ∀ j, lo ≤ j → j < mid → free j := fun j a b => scratch j a (by omega)
    have ft : ∀ j, mid ≤ j → j < z → free j := fun j a b => scratch j (by omega) (by omega)
    have lx := closed.addL x y z (by simp) (left.writable fs largs)
    have ry := closed.addR x y z (by simp) (right.writable ft rargs)
    obtain ⟨lv,ls⟩ := hl (closed.mono fun _ m => List.mem_append_left _ (List.mem_append_left _ m))
      (Nat.le_trans lx target) fs largs
    obtain ⟨rv,rs⟩ := hr (closed.mono fun _ m => List.mem_append_left _ (List.mem_append_right _ m))
      (Nat.le_trans ry target) ft rargs
    refine ⟨List.forall_mem_append.mpr ⟨lv,rv⟩,?_⟩
    intro j lower upper
    by_cases eq : j = z
    · exact eq.symm ▸ target
    by_cases low : j < mid
    · exact ls j lower low
    · exact rs j (by omega) (by omega)

private theorem Row.down (p : Row t aux hi xs d gs) (closed : Closed gs h free)
    (target : h t ≤ B) (scratch : ∀ j, aux ≤ j → j < hi → free j)
    (leaves : ∀ i ∈ xs, free i) :
    (∀ i ∈ xs, h i ≤ B) ∧ Span h aux hi B := by
  cases p with
  | empty => exact ⟨by simp,by intro j l u; omega⟩
  | single x =>
    have small := closed.eqL x t (by simp) (leaves x (by simp))
    exact ⟨by simpa using Nat.le_trans small target,by intro j l u; omega⟩
  | @join mid hi x y l r a b gs hs left right =>
    have := left.range
    have := right.range
    obtain ⟨largs,rargs⟩ := List.forall_mem_append.mp leaves
    have fs : ∀ j, aux ≤ j → j < mid → free j := fun j a b => scratch j a (by omega)
    have ft : ∀ j, mid ≤ j → j < hi → free j := fun j a b => scratch j (by omega) b
    have lx := closed.addL x y t (by simp) (left.writable fs largs)
    have ry := closed.addR x y t (by simp) (right.writable ft rargs)
    obtain ⟨lv,ls⟩ := left.down (closed.mono fun _ m => List.mem_append_left _ (List.mem_append_left _ m))
      (Nat.le_trans lx target) fs largs
    obtain ⟨rv,rs⟩ := right.down (closed.mono fun _ m => List.mem_append_left _ (List.mem_append_right _ m))
      (Nat.le_trans ry target) ft rargs
    refine ⟨List.forall_mem_append.mpr ⟨lv,rv⟩,?_⟩
    intro j lower upper
    by_cases low : j < mid
    · exact ls j lower low
    · exact rs j (by omega) upper

theorem down (closed : Closed (equation t aux xs) h free) (target : h t ≤ B)
    (scratch : ∀ j, aux ≤ j → j < aux+(xs.length-2) → free j)
    (leaves : ∀ i ∈ xs, free i) :
    (∀ i ∈ xs, h i ≤ B) ∧ Span h aux (aux+(xs.length-2)) B :=
  (layout t aux xs).down closed target scratch leaves

#print axioms down

-- Every scratch address has just one defining addition. In particular
-- an Origin witness for it cannot come from an adjacent subtree.
private def Unique (gs : List Gate) := ∀ {a b c d z},
  Gate.add a b z ∈ gs → Gate.add c d z ∈ gs → a = c ∧ b = d

private theorem unique_join {ys hs a b}
    (left : Branch lo mid x xs a gs) (right : Branch mid hi y ys b hs)
    (hl : Unique gs) (hr : Unique hs) (out : t < lo ∨ hi ≤ t) :
    Unique (gs ++ hs ++ [.add x y t]) := by
  intro i j k l z first last
  have := left.range
  have := right.range
  simp only [List.mem_append,List.mem_singleton,Gate.add.injEq] at first last
  rcases first with (f|f)|f
  · have := left.dest f
    rcases last with (g|g)|g
    · exact hl f g
    · have := right.dest g; omega
    · omega
  · have := right.dest f
    rcases last with (g|g)|g
    · have := left.dest g; omega
    · exact hr f g
    · omega
  · rcases last with (g|g)|g
    · have := left.dest g; omega
    · have := right.dest g; omega
    · omega

private theorem Branch.unique (p : Branch lo hi x xs d gs) : Unique gs := by
  induction p with
  | leaf => simp [Unique]
  | join left right hl hr => exact unique_join left right hl hr (.inr (Nat.le_refl _))

private theorem Row.driven (p : Row t aux hi xs d gs)
    (leaves : ∀ i ∈ xs, r i ≤ R) (small : ∀ j, aux ≤ j → j < hi → h j + 7 ≤ R)
    (origin : Origin gs h r aux hi) (target : t < aux) :
    Driven gs r (R+d) ∧ Span r aux hi (R+d) := by
  cases p with
  | empty => exact ⟨by simp [Driven]; grind,by intro j l u; omega⟩
  | single x => exact ⟨by simp [Driven],by intro j l u; omega⟩
  | @join mid hi x y l u a b gl gr left right =>
    have lh := left.range
    have rh := right.range
    have same : Unique (gl++gr++[.add x y t]) := unique_join left right left.unique right.unique (Or.inl target)
    have step : Forward (gl++gr) r R := by
      intro i j z hit
      have pos : aux ≤ z ∧ z < hi := by
        rcases List.mem_append.mp hit with row | row
        · have := left.dest row; omega
        · have := right.dest row; omega
      rcases origin z pos.1 pos.2 with leaf | ⟨i',j',op,_,_,bound⟩
      · have := small z pos.1 pos.2; omega
      · obtain ⟨rfl,rfl⟩ := same (List.mem_append_left _ hit) op
        exact Nat.le_trans bound (Nat.le_max_right ..)
    obtain ⟨largs,rargs⟩ := List.forall_mem_append.mp leaves
    obtain ⟨_,span,result⟩ := forward_join
      (left.forward (step.mono (List.subset_append_left ..)) largs)
      (right.forward (step.mono (List.subset_append_right ..)) rargs) t
    exact ⟨result,span⟩

theorem driven (leaves : ∀ i ∈ xs, r i ≤ R)
    (small : ∀ j, aux ≤ j → j < aux+(xs.length-2) → h j + 7 ≤ R)
    (origin : Origin (equation t aux xs) h r aux (aux+(xs.length-2))) (target : t < aux) :
    Driven (equation t aux xs) r (R + depth xs) ∧ Span r aux (aux+(xs.length-2)) (R + depth xs) :=
  (layout t aux xs).driven leaves small origin target

#print axioms driven

-- A sharpened incoming sum. Only internal scratch requires a unique
-- defining gate. No uniqueness or freshness of its final target is used
-- beyond disjointness of that target from the row's scratch interval.
theorem Row.joint {t aux hi d B : Nat} {xs : List Nat} {gs : List Gate}
    {h r : Nat → Nat} {free : Nat → Prop} (p : Row t aux hi xs d gs)
    (closed : Closed gs h free)
    (scratch : ∀ j, aux ≤ j → j < hi → free j)
    (origin : Origin gs h r aux hi) (target : t < aux)
    (seed : ∀ i ∈ xs, h i + 7 ≤ B ∧ r i ≤ B) :
    Driven gs r (B+d) ∧ Span r aux hi (B+d) := by
  let g i := max (h i + 7) (r i)
  have leaves : ∀ i ∈ xs, g i ≤ B := fun i hi => Nat.max_le.mpr (seed i hi)
  cases p with
  | empty => exact ⟨by simp [Driven]; grind, by intro j l u; omega⟩
  | single x => exact ⟨by simp [Driven], by intro j l u; omega⟩
  | @join mid hi x y l u a b gl gr left right =>
    have lh := left.range
    have rh := right.range
    have same : Unique (gl++gr++[.add x y t]) :=
      unique_join left right left.unique right.unique (Or.inl target)
    have step : Forward (gl++gr) g B := by
      intro i j z hit
      have pos : aux ≤ z ∧ z < hi := by
        rcases List.mem_append.mp hit with row | row
        · have := left.dest row; omega
        · have := right.dest row; omega
      have upper := closed.add i j z (List.mem_append_left _ hit) (scratch z pos.1 pos.2)
      unfold g
      rcases origin z pos.1 pos.2 with leaf | ⟨i',j',op,_,_,bound⟩
      · omega
      · obtain ⟨rfl,rfl⟩ := same (List.mem_append_left _ hit) op
        omega
    obtain ⟨largs,rargs⟩ := List.forall_mem_append.mp leaves
    obtain ⟨_,span,result⟩ := forward_join
      (left.forward (step.mono (List.subset_append_left ..)) largs)
      (right.forward (step.mono (List.subset_append_right ..)) rargs) t
    constructor
    · intro i j z mem ne neq
      have := result i j z mem ne neq
      unfold g at this
      omega
    · intro j lo top
      exact Nat.le_trans (Nat.le_max_right ..) (span j lo top)

#print axioms Row.joint
end No.BalancedSum
