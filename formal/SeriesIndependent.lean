import SeriesBytes
import SimulationBatchMix

/- Choosing a whole vector of independent indices before sampling the
   corresponding rows gives the same event fractions as mixing each
   row separately. Each row uses its own padding width. -/
namespace No.Series.Adaptive
set_option autoImplicit false
open DependentMixture (mix width pad fiber)
open BatchHybrid (product)

theorem independent {I X Y : Type} (rs : List I) (xs : List X) (f : I × X → List Y)
    (pos : 0 < xs.length) (live : ∀ i ∈ rs, ∀ x ∈ xs, 0 < (f (i,x)).length) :
    LateMask.Close 1 0
      (mix (Sampling.draws xs rs.length) (fun vs => product ((rs.zip vs).map f)))
      (product (rs.map fun i => mix xs (fun x => f (i,x)))) := by
  let row := fun i x => f (i,x)
  let w := fun i => width xs (row i)
  let padded := fun p : I × X => pad (w p.1) (f p)
  -- Multiplying the row widths gives one common size for all vectors,
  -- including those that repeat an index.
  have fixed (vs) (hit : vs ∈ Sampling.draws xs rs.length) :
      vs ⊆ xs ∧ (product ((rs.zip vs).map padded)).length =
        (rs.map w).foldr (· * ·) 1 := by
    clear live
    induction rs generalizing vs with
    | nil =>
      cases List.mem_singleton.mp hit
      exact ⟨List.nil_subset _,rfl⟩
    | cons i rs ih =>
      obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp hit
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp rest
      obtain ⟨inside,len⟩ := ih ys hy
      have size : (padded (i,x)).length = w i := (fiber (row i) hx).1
      refine ⟨List.cons_subset.mpr ⟨hx,inside⟩,?_⟩
      simp only [List.zip_cons_cons,List.map_cons,product,List.length_flatMap,List.length_map,
        List.map_const',List.sum_replicate_nat,size,len,List.foldr_cons]
  have coords (vs) (hit : vs ∈ Sampling.draws xs rs.length) (p) (hp : p ∈ rs.zip vs) :
      0 < (padded p).length ∧ 0 < (f p).length ∧ LateMask.Close 1 0 (padded p) (f p) := by
    obtain ⟨hi,hx⟩ := List.of_mem_zip hp
    have mem := (fixed vs hit).1 hx
    have h := fiber (row p.1) mem
    have full := DependentMixture.positive (r:=row p.1) pos (live p.1 hi)
    rw [DependentMixture.size] at full
    refine ⟨h.1.symm ▸ Nat.pos_of_mul_pos_left full,live p.1 hi p.2 mem,?_⟩
    intro event
    rw [Nat.mul_comm (f p).length,h.2 event,h.1]
    exact Nat.le_add_right ..
  apply FrameView.permute _ (nonce_product rs xs padded).symm
  apply LateMask.Close.symm
  apply ProtectedCounts.uniform_mix _ _ _ _ (fun vs hit => (fixed vs hit).2)
  · intro vs hit
    have together := BatchHybrid.hybrid (rs.zip vs) padded f id (q:=0)
      (fun p hp => ⟨(coords vs hit p hp).1,(coords vs hit p hp).2.1⟩)
      (fun before p after eq _ _ _ _ =>
        (coords vs hit p (eq ▸ List.mem_append_right _ List.mem_cons_self)).2.2.map _)
    simpa only [List.map_id,Nat.mul_zero] using together
  · intro vs hit
    exact ⟨BatchHybrid.positive_map (fun p hp => (coords vs hit p hp).1),
      BatchHybrid.positive_map (fun p hp => (coords vs hit p hp).2.1)⟩

#print axioms independent
end No.Series.Adaptive
