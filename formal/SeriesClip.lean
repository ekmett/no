import SeriesGroup
import BatchNonce

/- Restore clipped outcomes on only the left of an event inequality.
   On the right, restoring an outcome can only add to an event that
   ignores none. This charges the exceptional indices exactly once. -/
namespace No.Series.Adaptive
set_option autoImplicit false
set_option exponentiation.threshold 520
open DependentMixture (mix width pad)
open Distance (count)

noncomputable def clip {A : Type} (good : Prop) (x : A) : Option A := by
  classical
  exact if good then some x else none

private theorem mapped {I A B : Type} (is : List I) (r : I → List A) (f : I → A → B) :
    mix is (fun i => (r i).map (f i)) =
      is.flatMap fun i => (pad (width is r) (r i)).map (f i) := by
  have same : width is (fun i => (r i).map (f i)) = width is r := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [width,List.foldr_cons,List.length_map] at ih ⊢
  simp only [mix,same,pad,List.map_flatten,List.map_replicate,List.length_map]

private theorem restore {I A : Type} (is : List I) (good : I → Prop) (s : I → List A)
    (P : A → Prop) :
    let clipped := mix is (fun i => (s i).map (clip (good i)))
    clipped.length = (mix is s).length ∧
    count clipped (fun x => x.elim False P) ≤ count (mix is s) P := by
  dsimp only
  rw [mapped]
  refine ⟨by simp [mix,List.length_flatMap],?_⟩
  unfold mix
  generalize width is s = n
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,Proximity.count_append,Proximity.count_append,
      Proximity.count_map]
    refine Nat.add_le_add (Distance.mono ?_) ih
    intro x _ hit
    by_cases h : good i <;> simp [clip,h] at hit
    exact hit

theorem unclip {I A : Type} (is : List I) (good : I → Prop) (r s : I → List A) {q e : Nat}
    (positive : 0 < is.length)
    (live : ∀ i ∈ is, 0 < (r i).length ∧ 0 < (s i).length)
    (bad : 2^256 * count is (fun i => ¬good i) ≤ q * is.length)
    (near : LateMask.Close 1 e (mix is fun i => (r i).map (clip (good i)))
      (mix is fun i => (s i).map (clip (good i)))) :
    LateMask.Close 1 (e + q * 2^256) (mix is r) (mix is s) := by
  have left := DependentMixture.except is (fun i => (r i).map some)
    (fun i => (r i).map (clip (good i))) _ (q := 0) bad
    (fun i hi => by simp [(live i hi).1])
    (fun i _ ok P => by simp [Proximity.count_map,clip,Classical.byContradiction ok])
  have mid := DependentMixture.positive (r := fun i => (r i).map (clip (good i)))
    positive (fun i hi => by simpa using (live i hi).1)
  have law := BatchHybrid.chain mid left near
  rw [Nat.zero_add,Nat.add_comm,Nat.mul_comm (2^256),mapped,← List.map_flatMap] at law
  intro P
  obtain ⟨size,more⟩ := restore is good s P
  have event := law (fun x => x.elim False P)
  rw [size,List.length_map,Proximity.count_map] at event
  exact Nat.le_trans event
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ more)) _)

#print axioms unclip
end No.Series.Adaptive
