import AdaptiveBatch

/- Condition on one complete tape of ideal occupied-site labels.
   Within this branch every root is fixed. The arithmetic populations
   may have different types and sizes on a different label branch. -/
namespace No.SaltedBatch.Schedule
open GoldView.Script (groups)
noncomputable section
set_option exponentiation.threshold 520
variable {X Y A V : Type} {k q n : Nat} (s : Schedule)
    (labels : Site → Word) (background : Key → Word) (node : Parents)
    (xs : List X) (ys : List Y) (commitRows : X → Rows)
    (view : Roots → X → V) (sim : Roots → Y → V) (read : V → Rows)
    (see : Roots → Observer V A n) (pick : Roots → V → s.Choice)

def branchCoins := s.independent.map fun opened => Coins.mk opened labels background node

def branchReal :=
  xs.flatMap fun x => s.independent.flatMap fun salts =>
    let c := Coins.mk salts labels background node
    let roots := s.commit c (commitRows x) salts
    let v := view roots x
    let t := s.select (pick roots v)
    s.independent.map fun _ => t.actual c (commitRows x) salts (see roots) v

def branchModel :=
  s.adaptive_model (s.branchCoins labels background node) ys sim read see pick

theorem branch_perm :
    (s.adaptive_execution (s.branchCoins labels background node) xs commitRows view see pick).Perm
      (s.branchReal labels background node xs commitRows view see pick) := by
  simp only [adaptive_execution,branchCoins,FrameView.withMask,List.flatMap_assoc,List.flatMap_map,
    branchReal,commit_eq]
  let r := s.roots labels node
  let t := fun x => s.select (pick r (view r x))
  let f := fun opened x => s.independent.map fun hidden =>
    (t x).actual ⟨opened,labels,background,node⟩ (commitRows x) hidden (see r) (view r x)
  have swap := (MaskedView.swap s.independent xs f).flatten
  simp only [List.flatMap_def,List.flatten_flatten,List.map_map,Function.comp_def] at swap
  apply List.Perm.trans (l₂:=xs.flatMap fun x => s.independent.flatMap fun u => f u x)
  · simpa only [List.flatMap_def] using swap
  apply groups
  intro x _
  let run := fun u => (t x).actual ⟨u,labels,background,node⟩ (commitRows x) u (see r) (view r x)
  apply List.Perm.trans _ ((t x).allocation run)
  apply groups
  intro u _
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro a _
  exact (t x).actual_salt ⟨u,labels,background,node⟩ (commitRows x) a (see r) (view r x)

theorem branch (near : ∀ r, LateMask.Close k q (xs.map (view r)) (ys.map (sim r)))
    (cover : ∀ r x, x ∈ xs →
      (s.select (pick r (view r x))).Covers (commitRows x) (read (view r x))) :
    LateMask.Close 1 (k*q + 2^256*n)
      (s.branchReal labels background node xs commitRows view see pick)
      (s.branchModel labels background node ys sim read see pick) := by
  have law := s.adaptive_initialized (s.branchCoins labels background node)
    xs ys commitRows view sim read see pick near cover
  exact (FrameView.permute law.symm
    (s.branch_perm labels background node xs commitRows view see pick)).symm

theorem positive_flat {T : Type} {zs : List T} {f : T → List A}
    (pos : 0 < zs.length) (each : ∀ z, 0 < (f z).length) :
    0 < (zs.flatMap f).length := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil zs (List.length_pos_iff.mp pos)
  exact List.length_pos_iff.mpr fun h =>
    List.length_pos_iff.mp (each z) (List.flatMap_eq_nil_iff.mp h z hz)

theorem live_salts : 0 < s.independent.length := by
  rw [independent_size]
  exact Nat.pow_pos (Nat.two_pow_pos _)

theorem branch_positive (x : 0 < xs.length) (y : 0 < ys.length) :
    0 < (s.branchReal labels background node xs commitRows view see pick).length ∧
    0 < (s.branchModel labels background node ys sim read see pick).length := by
  constructor
  · apply positive_flat x
    intro a
    apply positive_flat s.live_salts
    intro b
    rw [List.length_map]
    exact s.live_salts
  · unfold branchModel adaptive_model FrameView.withMask
    rw [List.length_map]
    apply positive_flat
    · rw [branchCoins,List.length_map]
      exact s.live_salts
    intro a
    rw [List.length_map]
    exact y

#print axioms branch_perm
#print axioms branch
#print axioms branch_positive
end
end No.SaltedBatch.Schedule
