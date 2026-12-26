import ModuleClassTransitions
import PathTape

/- A high-degree state needs internal additions in every real layer.
   Use the actual slot budget to trade branching against path length. -/
namespace No.ModuleClassTransitions.Inventory
set_option autoImplicit false
open UnitFlow (Edge)
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)

-- These witnesses budget one binary sum depth per layer and one
-- extra depth in the final bound. Larger state counts leave fewer
-- slots for each row. The first two ranges use edge counts alone,
-- and the last two also charge repeated partial sums.
private def levels (n : Nat) :=
  if n ≤ 18 then 12 else if n ≤ 28 then 8 else if n ≤ 38 then 6 else 5

private theorem width {n len : Nat} (total : n ≤ len)
    (bound : (n+2)*(n+1) + n*len + 2*n ≤ 4096) : n ≤ 44 := by
  apply Nat.le_of_not_gt
  intro over
  have lo : 45 ≤ n := by omega
  have base := Nat.mul_le_mul (show 47 ≤ n+2 by omega) (show 46 ≤ n+1 by omega)
  have arcs := Nat.mul_le_mul lo (Nat.le_trans lo total)
  omega

-- Two extra edges suffice for both padding sources and the sink.
private theorem row {n len d : Nat} (pos : 0 < n) (total : n ≤ len) (degree : d ≤ len)
    (bound : (n+2)*(n+1) + n*len + 2*n + n*(d-2) ≤ 4096) :
    d+2 ≤ 2^(levels n) := by
  unfold levels
  split
  · have base := Nat.mul_le_mul (show 3 ≤ n+2 by omega) (show 2 ≤ n+1 by omega)
    have arcs := Nat.le_mul_of_pos_left len pos
    omega
  split
  · have arcs := Nat.mul_le_mul_right len (show 19 ≤ n by omega)
    omega
  split
  · have lo : 29 ≤ n := by omega
    have base := Nat.mul_le_mul (show 31 ≤ n+2 by omega) (show 30 ≤ n+1 by omega)
    have arcs := Nat.mul_le_mul lo degree
    have scratch := Nat.mul_le_mul_right (d-2) lo
    omega
  · have lo : 39 ≤ n := by omega
    have base := Nat.mul_le_mul (show 41 ≤ n+2 by omega) (show 40 ≤ n+1 by omega)
    have arcs := Nat.mul_le_mul lo (Nat.le_trans lo total)
    have scratch := Nat.mul_le_mul_right (d-2) lo
    omega

private theorem levels_ok {n : Nat} (bound : n ≤ 44) :
    1 ≤ levels n ∧ 1+(n+1)*levels n+7+levels n+1 ≤ 253 := by
  unfold levels
  repeat' first | split | omega

variable {a : Assembly} {c : Certificate a.probe}

theorem depth (inv : Inventory a c) {s t : Nat} {b : PathTape.FormBlock}
    (built : PathTape.buildForm inv.d.ctors.length s t inv.edges 0 = some b) :
    ∃ D : Nat, 1 ≤ D ∧
      (∀ k, (inv.edges.map Edge.src).count k + 2 ≤ 2^D) ∧
      (∀ k, (inv.edges.map Edge.dst).count k + 2 ≤ 2^D) ∧
      1+(inv.d.ctors.length+1)*D+7+D+1 ≤ 253 := by
  have pos := inv.states
  have total : inv.d.ctors.length ≤ inv.edges.length := by
    rw [inv.edge_count]
    exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr inv.active)
  have size := inv.size
  rw [← inv.edge_count] at size
  obtain ⟨positive,small⟩ := levels_ok (width total size)
  have side (f : Edge → Nat) (which : f = Edge.src ∨ f = Edge.dst) (k : Nat) :
      (inv.edges.map f).count k + 2 ≤ 2^(levels inv.d.ctors.length) := by
    apply row pos total (by simpa only [List.length_map] using
      (List.count_le_length (l:=inv.edges.map f) (a:=k)))
    by_cases inside : k < inv.d.ctors.length
    · exact PathTape.form_cost built f which k inside
    have absent : k ∉ inv.edges.map f := by
      intro hit
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
      rcases which with rfl | rfl
      · exact inside (inv.bounds e mem).1
      · exact inside (inv.bounds e mem).2
    simpa [List.count_eq_zero_of_not_mem absent] using size
  exact ⟨_,positive,side _ (.inl rfl),side _ (.inr rfl),small⟩

#print axioms depth

-- The source and destination equations are repeated for every lane.
-- One additional sum for each label connects their choices at every step.
private def minimum (p h n m : Nat) :=
  p*((h+2)*(n+1)+h*(n*m)+2*h) + h*m*(1+p*(n-2)) + 2

private theorem excludes {p h n m : Nat} (fit : minimum p h n m ≤ 4096)
    {p' h' n' m' : Nat} (lanes : p' ≤ p) (layers : h' ≤ h) (states : n' ≤ n)
    (labels : m' ≤ m) (large : 4096 < minimum p' h' n' m') : False := by
  apply Nat.not_lt_of_ge (Nat.le_trans _ fit) large
  unfold minimum
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul lanes ?_)
    (Nat.mul_le_mul (Nat.mul_le_mul layers labels) ?_)) _
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right layers _)
      (Nat.add_le_add_right states _)) (Nat.mul_le_mul layers (Nat.mul_le_mul states labels)))
      (Nat.mul_le_mul_left _ layers)
  · exact Nat.add_le_add_left (Nat.mul_le_mul lanes (Nat.sub_le_sub_right states _)) _

private theorem lower_pow {d n r k : Nat} (hn : r ≤ n) (hd : k ≤ d) (pos : 0 < n) :
    r^k ≤ n^d :=
  Nat.le_trans (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_right pos hd)

open ObservationHorizon (falling falling_le)

private theorem falling_mono {r b n d : Nat} (low : r ≤ n) (many : b ≤ d) (size : d ≤ n) :
    falling r b ≤ falling n d := by
  induction d generalizing r b n with
  | zero => simp [show b = 0 by omega,falling]
  | succ d ih =>
    rw [falling]
    cases b with
    | zero =>
      have pos := ih (r:=0) (n:=n-1) (b:=0) (by omega) (by omega) (by omega)
      rw [falling] at pos ⊢
      exact Nat.le_trans pos (Nat.le_mul_of_pos_left _ (by omega))
    | succ b =>
      rw [falling]
      exact Nat.mul_le_mul low (ih (Nat.sub_le_sub_right low 1) (by omega) (by omega))

-- The full horizon has k=0. Requiring k distinguished coordinates to
-- remain distinct replaces k factors of n by the falling product.
private theorem distinguished {n d k : Nat} (within : k ≤ d) :
    falling n d ≤ n^(d-k) * falling n k := by
  induction k generalizing n d with
  | zero => simpa [falling] using falling_le n d
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [falling,falling,Nat.succ_sub_succ_eq_sub,Nat.mul_left_comm _ n]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (ih (by omega))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))

private theorem falling_bounds {n d k h : Nat} (within : k ≤ d)
    (height : h = n^(d-k) * falling n k) :
    falling n d ≤ h ∧ h ≤ n^d ∧ (h = falling n d ∨ n * falling n (d-1) ≤ h) := by
  subst h
  refine ⟨distinguished within,?_,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (falling_le n k))
      (by rw [← Nat.pow_add,Nat.sub_add_cancel within]; exact Nat.le_refl _)
  by_cases all : k = d
  · exact .inl (by simp [all])
  right
  rw [show d-k = (d-1-k)+1 by omega,Nat.pow_succ',Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (distinguished (by omega))

-- For a long path, count the physical lanes and shared label sums.
-- The discrete gap rules out intermediate heights at four and five
-- states that would otherwise waste an entire depth level.
private theorem long {p d n m h : Nat} (pp : 2 ≤ p) (valid : d ≤ n) (lanes : d ≤ p)
    (states : 0 < n) (labels : 0 < m) (fit : minimum p h n m ≤ 4096)
    (low : falling n d ≤ h) (high : h ≤ n^d)
    (gap : h = falling n d ∨ n * falling n (d-1) ≤ h) (large : 38 ≤ h) :
    (h ≤ 45 ∧ n*m ≤ 32) ∨ (h ≤ 58 ∧ n*m ≤ 16) ∨ (h ≤ 78 ∧ n*m ≤ 8) := by
  have upper (k r : Nat) (a : d ≤ k) (b : n ≤ r) :
      h ≤ r^k := Nat.le_trans high (lower_pow b a (Nat.le_trans states b))
  have lower (k r : Nat) (a : k ≤ d) (b : r ≤ n) :
      falling r k ≤ h := Nat.le_trans (falling_mono b a valid) low
  by_cases many : 3 ≤ d
  · have lp : 3 ≤ p := by omega
    have lo : 4 ≤ n := by
      apply Nat.le_of_not_gt
      intro small
      have := upper 3 3 (by omega) (by omega)
      omega
    have hi : n ≤ 5 := by
      apply Nat.le_of_not_gt
      intro gt
      exact excludes fit lp (lower 3 6 many gt) gt labels (by decide)
    by_cases five : n = 5
    · subst n
      have bound : d ≤ 3 := by
        apply Nat.le_of_not_gt
        intro gt
        exact excludes fit lp (lower 4 5 gt (by decide)) (Nat.le_refl _) labels (by decide)
      have three : d = 3 := by omega
      subst d
      have few : m ≤ 1 := by
        apply Nat.le_of_not_gt
        intro gt
        exact excludes fit lp low (Nat.le_refl _) gt (by decide)
      rcases gap with eq|big
      · have size : h = 60 := eq
        exact .inr (.inr ⟨by omega,by omega⟩)
      · exact False.elim (excludes fit lp big (Nat.le_refl _) labels (by decide))
    have four : n = 4 := by omega
    subst n
    have small : h ≤ 64 := by
      by_cases three : d ≤ 3
      · exact upper 3 4 three (by decide)
      rw [show d = 4 by omega] at gap
      rcases gap with eq|big
      · rw [eq]; decide
      · exact False.elim (excludes fit (show 4 ≤ p by omega) big (Nat.le_refl _) labels (by decide))
    by_cases mid : h ≤ 58
    · have few : m ≤ 4 := by
        apply Nat.le_of_not_gt
        intro gt
        exact excludes fit lp large (Nat.le_refl _) gt (by decide)
      exact .inr (.inl ⟨mid,by omega⟩)
    have few : m ≤ 2 := by
      apply Nat.le_of_not_gt
      intro gt
      exact excludes fit lp (show 59 ≤ h by omega) (Nat.le_refl _) gt (by decide)
    exact .inr (.inr ⟨by omega,by omega⟩)
  by_cases tiny : d ≤ 1
  · have many : 38 ≤ n := by simpa using Nat.le_trans large (upper 1 n tiny (Nat.le_refl _))
    exact False.elim (excludes fit pp large many labels (by decide))
  have two : d = 2 := by omega
  subst d
  have lo : 7 ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    have := upper 2 6 (by decide) (by omega)
    omega
  have hi : n ≤ 8 := by
    apply Nat.le_of_not_gt
    intro gt
    exact excludes fit pp (lower 2 9 (by decide) gt) gt labels (by decide)
  by_cases seven : n = 7
  · subst n
    by_cases short : h ≤ 45
    · have few : m ≤ 3 := by
        apply Nat.le_of_not_gt
        intro gt
        exact excludes fit pp low (Nat.le_refl _) gt (by decide)
      exact .inl ⟨short,by omega⟩
    have few : m ≤ 2 := by
      apply Nat.le_of_not_gt
      intro gt
      exact excludes fit pp (show 46 ≤ h by omega) (Nat.le_refl _) gt (by decide)
    exact .inr (.inl ⟨by omega,by omega⟩)
  have eight : n = 8 := by omega
  subst n
  have few : m ≤ 1 := by
    apply Nat.le_of_not_gt
    intro gt
    exact excludes fit pp low (Nat.le_refl _) gt (by decide)
  exact .inr (.inr ⟨by omega,by omega⟩)

private theorem multi {p h n m d : Nat} (pp : 2 ≤ p) (valid : d ≤ n) (lanes : d ≤ p)
    (states : 0 < n) (labels : 0 < m) (pos : 0 < h)
    (choice : ∃ k, k ≤ d ∧ h = n^(d-k) * falling n k) (fit : minimum p h n m ≤ 4096) :
    ∃ D : Nat, 1 ≤ D ∧ m + 1 ≤ 2^D ∧ n*m ≤ 2^D ∧ n ≤ 2^D ∧
      1+(h+1)*D+D+7+D+1 ≤ 253 := by
  obtain ⟨k,within,height⟩ := choice
  obtain ⟨bottom,top,gap⟩ := falling_bounds within height
  have m_le := Nat.le_mul_of_pos_left m states
  have n_le := Nat.le_mul_of_pos_right n labels
  have base : p*(h*(n*m)) + h*m*(1+p*(n-2)) ≤ 4096 := by
    refine Nat.le_trans ?_ fit
    unfold minimum
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left p
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) _) (Nat.le_add_right ..)
  have first := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left (n*m) pos)
  have second := Nat.mul_le_mul_right (h*(n*m)) pp
  by_cases tiny : h ≤ 17
  · exact ⟨12,by decide,by omega,by omega,by omega,by omega⟩
  have low : 18 ≤ h := by omega
  have count := Nat.mul_le_mul_right (n*m) low
  by_cases small : h ≤ 27
  · exact ⟨8,by decide,by omega,by omega,by omega,by omega⟩
  by_cases medium : h ≤ 37
  · have atLeast : 3 ≤ n := by
      apply Nat.le_of_not_gt
      intro lt
      have high : n^d ≤ 2^2 := lower_pow (by omega) (by omega) (by decide)
      omega
    have factor : n ≤ 1+p*(n-2) := by
      have enough := Nat.mul_le_mul_right (n-2) pp
      omega
    have extra := Nat.mul_le_mul_left (h*m) factor
    rw [Nat.mul_assoc h m n,Nat.mul_comm m n] at extra
    have count := Nat.mul_le_mul_right (n*m) (show 28 ≤ h by omega)
    exact ⟨6,by decide,by omega,by omega,by omega,by omega⟩
  have two : 2 ≤ n := by
    by_cases one : n = 1
    · simp [one] at top
      omega
    omega
  have atLeast := Nat.mul_le_mul_right m two
  rcases long pp valid lanes states labels fit bottom top gap (by omega) with
    ⟨len,few⟩ | ⟨len,few⟩ | ⟨len,few⟩
  · exact ⟨5,by decide,by omega,by omega,by omega,by omega⟩
  · exact ⟨4,by decide,by omega,by omega,by omega,by omega⟩
  · exact ⟨3,by decide,by omega,by omega,by omega,by omega⟩

-- The number of physical lanes can be smaller than the number of
-- written samples. Either exact horizon obeys the same replay budget.
theorem multi_depth (inv : Inventory a c) {p : Nat} (pp : 2 ≤ p)
    (fit : p*((inv.horizon+2)*(inv.d.ctors.length+1) + inv.horizon*inv.edges.length +
        2*inv.horizon) +
      inv.horizon*inv.labels.length*(1+p*(inv.d.ctors.length-2))+2 ≤ 4096)
    (lanes : (ObservationHorizon.inputs inv.d.ctors.length inv.samples.pairs).length ≤ p) :
    ∃ D : Nat, 1 ≤ D ∧ (∀ k, (inv.edges.map Edge.src).count k + 1 ≤ 2^D) ∧
      (∀ k, (inv.edges.map Edge.dst).count k ≤ 2^D) ∧ inv.d.ctors.length ≤ 2^D ∧
      1+(inv.horizon+1)*D+D+7+D+1 ≤ 253 := by
  have valid : (ObservationHorizon.inputs inv.d.ctors.length inv.samples.pairs).length ≤
      inv.d.ctors.length := by
    unfold ObservationHorizon.inputs
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  rw [inv.edge_count] at fit
  obtain ⟨D,pos,labels,edges,states,budget⟩ :=
    multi pp valid lanes inv.states (List.length_pos_iff.mpr inv.active)
      inv.positive inv.horizon_formula fit
  refine ⟨D,pos,fun k => Nat.le_trans (Nat.succ_le_succ (inv.source_count k)) labels,?_,
    states,budget⟩
  intro k
  rw [← inv.edge_count] at edges
  exact Nat.le_trans List.count_le_length (by simpa using edges)

#print axioms multi_depth
end No.ModuleClassTransitions.Inventory
