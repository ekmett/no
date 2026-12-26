import SeriesBytes

namespace No.Series
set_option autoImplicit false
open NativeWorld (pool hashes)
open BatchRows (After)
open NativeCalls (Program)
open BatchRelease (Index)
open BatchNonce (draws)
open LateMask (Close)
noncomputable section
variable {A B : Type}

/-- Every writer and both parts of the observation share one sampled suite. -/
def runs (support : NativeRaw.Support) (horizon : Nat) (pre : Program B) (post : After B A)
    (rs : List Row) :=
  (pool support horizon).flatMap fun x => (streams rs (hashes x)).map (observe pre post (hashes x))

def indices (support : NativeRaw.Support) (horizon n : Nat) : List Index :=
  (pool support horizon).flatMap fun x => (draws n).map (x,·)

def honest (pre : Program B) (post : After B A) (rs : List Row) (z : Index) :=
  (seeded (rs.zip z.2) (hashes z.1)).map (observe pre post (hashes z.1))

theorem honest_positive (pre : Program B) (post : After B A) (rs : List Row) (z : Index) :
    0 < (honest pre post rs z).length := by
  rw [honest,List.length_map]
  exact seeded_positive ..

theorem index_mem {support : NativeRaw.Support} {horizon n : Nat} {z : Index}
    (hit : z ∈ indices support horizon n) :
    z.1 ∈ pool support horizon ∧ z.2 ∈ draws n := by
  obtain ⟨_,hx,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,hb,rfl⟩ := List.mem_map.mp h
  exact ⟨hx,hb⟩

theorem expose (support : NativeRaw.Support) (horizon : Nat) (pre : Program B) (post : After B A)
    (rs : List Row) : Close 1 (rs.length * (3*2^256))
    (runs support horizon pre post rs)
    ((indices support horizon rs.length).flatMap (honest pre post rs)) := by
  obtain ⟨first,_⟩ := List.exists_mem_of_length_pos (NativeWorld.live support horizon)
  let k := (rs.map fun r => GoldWriterBatch.count r.supply).foldr (· * ·) 1
  unfold runs indices
  rw [List.flatMap_assoc]
  simp only [List.flatMap_map]
  apply GoldWriterPool.average (N:=(streams rs (hashes first)).length)
    (M:=(draws rs.length).length * k)
  · intro x _
    rw [List.length_map]
    exact streams_length ..
  · intro x _
    rw [List.length_flatMap]
    have fixed := List.map_congr_left (l:=draws rs.length)
      (f:=fun bs => (honest pre post rs (x,bs)).length) (g:=fun _ => k)
      (fun bs hb => by
        simp only [honest,List.length_map]
        exact seeded_length rs bs (BatchNonce.draws_length hb) _)
    rw [fixed,List.map_const',List.sum_replicate_nat]
  · intro x _
    have law := (bytes rs (hashes x)).map (observe pre post (hashes x))
    rw [List.map_flatMap] at law
    exact law

#print axioms expose
end
end No.Series
