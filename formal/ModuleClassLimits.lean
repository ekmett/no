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

-- Beyond the short horizons, the power law leaves only three possible
-- state counts. Bound these by monotonicity of the physical slot cost.
private theorem long {p d n m : Nat} (pp : 2 ≤ p) (valid : d ≤ n) (lanes : d ≤ p)
    (states : 0 < n) (labels : 0 < m) (fit : minimum p (n^d) n m ≤ 4096)
    (large : 38 ≤ n^d) :
    (n = 7 ∧ n^d = 49 ∧ m ≤ 2) ∨ (n^d = 64 ∧ n*m ≤ 8) := by
  have powers (k r : Nat) (a : k ≤ d) (b : r ≤ n) := lower_pow b a states
  have small (k r : Nat) (a : d ≤ k) (b : n ≤ r) :
      38 ≤ r^k := Nat.le_trans large (lower_pow b a (Nat.le_trans states b))
  by_cases four : 4 ≤ d
  · have base := Nat.le_trans four valid
    exact False.elim (excludes fit pp (powers 4 4 four base) base labels (by decide))
  by_cases three : d = 3
  · by_cases many : 5 ≤ n
    · have lp : 3 ≤ p := by omega
      exact False.elim (excludes fit lp (powers 3 5 (by omega) many) many labels (by decide))
    have lo : 4 ≤ n := by
      apply Nat.le_of_not_gt
      intro lt
      exact absurd (small 3 3 (by omega) (by omega)) (by decide)
    have few : m ≤ 2 := by
      apply Nat.le_of_not_gt
      intro gt
      exact excludes fit (show 3 ≤ p by omega) (powers 3 4 (by omega) lo) lo
        (show 3 ≤ m by omega) (by decide)
    subst d
    rw [show n = 4 by omega]
    exact .inr ⟨rfl,by omega⟩
  by_cases tiny : d ≤ 1
  · have many : 38 ≤ n := by simpa using small 1 n tiny (Nat.le_refl _)
    exact False.elim (excludes fit pp large many labels (by decide))
  have two : d = 2 := by omega
  have low : 7 ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    exact absurd (small 2 6 (by omega) (by omega)) (by decide)
  have high : n ≤ 8 := by
    apply Nat.le_of_not_gt
    intro gt
    have many : 9 ≤ n := by omega
    exact excludes fit pp (powers 2 9 (by omega) many) many labels (by decide)
  by_cases least : n = 7
  · have few : m ≤ 2 := by
      apply Nat.le_of_not_gt
      intro gt
      exact excludes fit pp (powers 2 7 (by omega) low) low (show 3 ≤ m by omega) (by decide)
    exact .inl ⟨least,by rw [least,two],few⟩
  have eight : 8 ≤ n := by omega
  have few : m ≤ 1 := by
    apply Nat.le_of_not_gt
    intro gt
    exact excludes fit pp (powers 2 8 (by omega) eight) eight (show 2 ≤ m by omega) (by decide)
  rw [show n = 8 by omega,two]
  exact .inr ⟨rfl,by omega⟩

private theorem multi {p h n m d : Nat} (pp : 2 ≤ p) (valid : d ≤ n) (lanes : d ≤ p)
    (states : 0 < n) (labels : 0 < m) (power : h = n^d) (fit : minimum p h n m ≤ 4096) :
    ∃ D : Nat, 1 ≤ D ∧ m + 1 ≤ 2^D ∧ n*m ≤ 2^D ∧ n ≤ 2^D ∧
      1+(h+1)*D+D+7+D+1 ≤ 253 := by
  have pos : 0 < h := by rw [power]; exact Nat.pow_pos states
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
  subst h
  rcases long pp valid lanes states labels fit (by omega) with
    ⟨seven,height,few⟩ | ⟨height,few⟩
  · subst n
    exact ⟨4,by decide,by omega,by omega,by omega,by omega⟩
  · have two : 2 ≤ n := by
      by_cases one : n = 1
      · simp [one] at height
      omega
    have atLeast := Nat.mul_le_mul_right m two
    exact ⟨3,by decide,by omega,by omega,by omega,by omega⟩

-- The number of physical lanes can be smaller than the number of
-- written samples. Only distinct starting states contribute to H.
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
      (show inv.horizon = _ from rfl) fit
  refine ⟨D,pos,fun k => Nat.le_trans (Nat.succ_le_succ (inv.source_count k)) labels,?_,
    states,budget⟩
  intro k
  rw [← inv.edge_count] at edges
  exact Nat.le_trans List.count_le_length (by simpa using edges)

#print axioms multi_depth
end No.ModuleClassTransitions.Inventory
