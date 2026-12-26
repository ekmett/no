import ProtectedCounts
import BatchHybrid

/- Regroup conditional choices without assuming equally large fibers.
   The two symbolic populations may have different lengths. Their
   event fractions agree, including multiplicities of repeated rows. -/
namespace No.SimulationBatch
set_option autoImplicit false
open DependentMixture (mix width pad fiber positive size)
open ProtectedCounts (uniform_mix close_copies lift_copies length_copies)
open LateMask (Close)
open ProverBytes.Draw (copiesOf)

variable {I A X : Type}

private theorem repetitions {is : List I} {i : I} {rows : I → List A}
    (full : 0 < width is rows) (hit : i ∈ is) :
    0 < width is rows / (rows i).length := by
  have len := (fiber rows hit).1
  rw [show pad (width is rows) (rows i) =
    copiesOf (width is rows / (rows i).length) (rows i) from rfl,length_copies] at len
  exact Nat.pos_of_mul_pos_right (len.symm ▸ full)

theorem associate (is : List I) (rows : I → List A) (g : A → List X)
    (base : 0 < is.length) (good : ∀ i ∈ is, 0 < (rows i).length)
    (all : ∀ x ∈ mix is rows, 0 < (g x).length) :
    Close 1 0 (mix (mix is rows) g) (mix is (fun i => mix (rows i) g)) := by
  have live := positive base good
  have final := positive live all
  rw [size] at live final
  have w := Nat.pos_of_mul_pos_left live
  have u := Nat.pos_of_mul_pos_left final
  let padded := fun x => pad (width (mix is rows) g) (g x)
  let block := fun i => pad (width is rows) (rows i)
  have present (i) (hi : i ∈ is) (x) (hx : x ∈ rows i) : x ∈ mix is rows := by
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatten.mpr
      ⟨rows i,List.mem_replicate.mpr ⟨Nat.ne_of_gt (repetitions w hi),rfl⟩,hx⟩⟩
  have fixed (i) (hi : i ∈ is) :
      ((block i).flatMap padded).length = width is rows * width (mix is rows) g := by
    rw [List.length_flatMap]
    have h (x) (hx : x ∈ block i) : (padded x).length = width (mix is rows) g :=
      (fiber g (List.mem_flatMap.mpr ⟨i,hi,hx⟩)).1
    rw [List.map_congr_left (g:=fun _ => width (mix is rows) g) h,
      List.map_const',List.sum_replicate_nat]
    exact congrArg (· * width (mix is rows) g) (fiber rows hi).1
  change Close 1 0 ((is.flatMap block).flatMap padded) _
  rw [List.flatMap_assoc]
  apply uniform_mix is _ _ _ fixed
  · intro i hi
    have perm : (block i).Perm (copiesOf (width is rows / (rows i).length) (rows i)) :=
      List.Perm.refl _
    apply close_copies _ (repetitions w hi) (lift_copies padded perm)
    apply uniform_mix (rows i) padded g (m:=width (mix is rows) g)
    · intro x hx
      have mem := present i hi x hx
      exact ⟨(fiber g mem).1.symm ▸ u,all x mem⟩
    · exact fun x hx => (fiber g (present i hi x hx)).1
    · intro x hx
      apply close_copies (xs:=g x) _ (repetitions u (present i hi x hx)) (List.Perm.refl _)
      intro event
      simp
  · intro i hi
    exact ⟨(fixed i hi).symm ▸ Nat.mul_pos w u,
      positive (good i hi) fun x hx => all x (present i hi x hx)⟩

open BatchHybrid (product)

private theorem through_rows {Y : Type} (xs : List A) (f g : A → List Y)
    (same : ∀ x, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact (same x).append ih

-- Reorder the independent picks to choose all positions first.
theorem reorder (xs : I → List A) (f : A → List X) (is : List I) :
    (product (is.map fun i => (xs i).flatMap f)).Perm
      ((product (is.map xs)).flatMap fun vs => product (vs.map f)) := by
  induction is with
  | nil => exact List.Perm.refl _
  | cons i is ih =>
    simp only [List.map_cons,product,List.flatMap_assoc,List.flatMap_map]
    apply through_rows
    intro x
    apply List.Perm.trans (l₂ := (f x).flatMap fun a =>
      ((product (is.map xs)).flatMap fun vs => product (vs.map f)).map (a :: ·))
    · exact through_rows _ _ _ (fun a => ih.map (a :: ·))
    have flip := (MaskedView.swap (f x) (product (is.map xs))
      (fun a vs => (product (vs.map f)).map (a :: ·))).flatMap_right id
    simpa only [List.flatMap_assoc,List.flatMap_map,id_eq,List.map_flatMap] using flip

private theorem length_fixed {vs : List A} (f : A → List X) (w : Nat)
    (same : ∀ x ∈ vs, (f x).length = w) : (product (vs.map f)).length = w^vs.length := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp same
    simp only [List.map_cons,product,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,one,ih rest,List.length_cons,Nat.pow_succ,Nat.mul_comm]

private theorem entries (xs : List A) (is : List I) (vs : List A)
    (hit : vs ∈ product (is.map fun _ => xs)) : vs.length = is.length ∧ vs ⊆ xs := by
  induction is generalizing vs with
  | nil =>
    cases List.mem_singleton.mp hit
    exact ⟨rfl,List.nil_subset xs⟩
  | cons _ is ih =>
    obtain ⟨a,ha,found⟩ := List.mem_flatMap.mp hit
    obtain ⟨tail,rest,rfl⟩ := List.mem_map.mp found
    obtain ⟨len,inside⟩ := ih tail rest
    exact ⟨by simp [len],List.cons_subset.mpr ⟨ha,inside⟩⟩

-- Padding each position before taking the product gives the same
-- distribution as normalizing each complete tuple of positions.
theorem independent {X Y : Type} (xs : List X) (f : X → List Y) (is : List Nat)
    (input : 0 < xs.length) (live : ∀ x, 0 < (f x).length) :
    Close 1 0 (mix (product (is.map fun _ => xs)) (fun vs => product (vs.map f)))
      (product (is.map fun _ => mix xs f)) := by
  have p := positive (r:=f) input (fun x _ => live x)
  rw [size] at p
  have w := Nat.pos_of_mul_pos_left p
  let padded := fun x => pad (width xs f) (f x)
  have fixed (vs : List X) (hit : vs ∈ product (is.map fun _ => xs)) :
      (product (vs.map padded)).length = (width xs f)^is.length := by
    obtain ⟨len,inside⟩ := entries xs is vs hit
    rw [length_fixed padded (width xs f) (fun _ h => (fiber f (inside h)).1),len]
  apply FrameView.permute _ (reorder (fun _ => xs) padded is).symm
  apply LateMask.Close.symm
  apply uniform_mix _ _ _ _ fixed
  · intro vs hit
    have inside := (entries xs is vs hit).2
    have pos (x) (h : x ∈ vs) : 0 < (padded x).length ∧ 0 < (f x).length :=
      ⟨(fiber f (inside h)).1.symm ▸ w,live x⟩
    have localLaw (x) (h : x ∈ vs) : Close 1 0 (padded x) (f x) := by
      apply close_copies (xs:=f x) _ (repetitions w (inside h)) (List.Perm.refl _)
      intro event
      simp
    have together := BatchHybrid.hybrid vs padded f id (q:=0) pos
      (fun before x after eq _ _ _ _ =>
        (localLaw x (eq ▸ List.mem_append_right _ List.mem_cons_self)).map _)
    simpa only [List.map_id,Nat.mul_zero] using together
  · intro vs hit
    exact ⟨(fixed vs hit).symm ▸ Nat.pow_pos w,
      BatchHybrid.positive_map (fun x _ => live x)⟩

#print axioms associate
#print axioms reorder
#print axioms independent
end No.SimulationBatch
