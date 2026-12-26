import SeriesAdaptiveData
import SeriesProjection

/- Split each byte tape at the actual history of its request. For a
   fixed prefix, GoldWriterBatch.vary charges only the current row. -/
namespace No.Series.Adaptive
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeFri (Suite)
open NativeWorld (hashes pool)
open NativeCalls (Program)
open BatchAdaptive (Strategy)
open BatchHybrid (product)
open GoldWriterBatch (field byteTapes seeds count population execute)
open SingleRelease (nonces)
open LateMask (Close)
noncomputable section
variable {A B : Type}

theorem seed_count (ps : List (Position B)) (h : Suite) :
    (seeded ps h).length = (ps.map fun p => count p.1.supply).foldr (· * ·) 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold seeded at *
    simp only [List.map_cons,product,List.length_flatMap,List.length_map,
      List.map_const',List.sum_replicate_nat,ih,GoldWriterBatch.seeds_length,List.foldr_cons]

theorem seed_length (rs : List (Writer B)) {bs : List Bytes}
    (len : bs.length = rs.length) (h : Suite) :
    (seeded (rs.zip bs) h).length = (rs.map fun r => count r.supply).foldr (· * ·) 1 := by
  rw [seed_count]
  have eq : (rs.zip bs).map Prod.fst = rs := List.map_fst_zip (by omega)
  have same := congrArg (List.map fun w : Writer B => count w.supply) eq
  rw [List.map_map] at same
  exact congrArg (List.foldr (· * ·) 1) same

theorem honest_live (pre : Program B) (k : Strategy B A) (rs : List (Writer B))
    (z : BatchRelease.Index) : 0 < (honest pre k rs z).length := by
  rw [honest,List.length_map]
  apply BatchHybrid.positive_map
  intro p _
  rw [List.length_map,GoldWriterBatch.seeds_length]
  exact GoldWriterBatch.count_pos _

variable (pre : Program B) (k : Strategy B A) (rs : List (Writer B))

private def stream (h : Suite) :=
  (product (rs.map fun w => byteTapes w.P)).map fun ts =>
    execute pre k h ((rs.zip ts).map fun p => GoldWriterBatch.raw p.1.src p.1.inputs h p.2)

private theorem bytes (x : NativeWorld.Tape) :
    Close 1 (rs.length * (3*2^256)) (stream pre k rs (hashes x))
      ((BatchNonce.draws rs.length).flatMap fun bs => honest pre k rs (x,bs)) := by
  let h := hashes x
  let raw := fun w : Writer B => GoldWriterBatch.raw w.src w.inputs h
  let xs := fun w : Writer B => (byteTapes w.P).map (raw w)
  let ys := fun w : Writer B => (population w.supply).map (field w.src w.assigned h)
  have step (w : Writer B) (past) : Close 1 (3*2^256)
      ((xs w).map fun a => a past) ((ys w).map fun a => a past) := by
    simp only [xs,ys,List.map_map,Function.comp_def,raw,GoldWriterBatch.raw,field]
    exact GoldWriterBatch.action w.src w.supply h _ _ (w.valid past) (w.original past)
  have near : Close 1 (rs.length*(3*2^256))
      ((product (rs.map xs)).map (execute pre k h))
      ((product (rs.map ys)).map (execute pre k h)) := by
    apply BatchHybrid.hybrid
    · intro w _
      simp only [xs,ys,List.length_map]
      exact ⟨GoldWriterBatch.byte_pos _,GoldWriterBatch.population_pos _⟩
    intro _ w _ _ l _ r _
    let first := pre.run h
    have one := (GoldWriterBatch.vary h (step w) first (k first) [] l r).map (first,·)
    simpa only [List.map_map,Function.comp_def,execute,first] using one
  have split := Series.nonce_product rs nonces fun p : Position B =>
    (seeds p.1.supply p.2).map (field p.1.src p.1.assigned h)
  simp only [← List.map_flatMap] at split
  have bound := FrameView.permute near (split.map (execute pre k h))
  rw [List.map_flatMap] at bound
  unfold xs at bound
  rw [← Series.map_rows rs (fun w => byteTapes w.P) raw,List.map_map] at bound
  simpa only [stream,honest,seeded,List.zip_eq_zipWith,List.map_zipWith,
    raw,h,Function.comp_def,BatchNonce.draws] using bound

theorem expose (support : NativeRaw.Support) (horizon : Nat) :
    Close 1 (rs.length * (3*2^256)) (runs support horizon pre k rs)
      ((indices support horizon rs.length).flatMap (honest pre k rs)) := by
  let n := (product (rs.map fun w => byteTapes w.P)).length
  let m := (rs.map fun r => count r.supply).foldr (· * ·) 1
  rw [runs,indices,List.flatMap_assoc]
  simp only [List.flatMap_map]
  apply GoldWriterPool.average (N:=n) (M:=(BatchNonce.draws rs.length).length * m)
  · intro x _
    exact List.length_map ..
  · intro x _
    rw [List.length_flatMap]
    have fixed := List.map_congr_left (l:=BatchNonce.draws rs.length)
      (f:=fun bs => (honest pre k rs (x,bs)).length) (g:=fun _ => m)
      (fun bs hb => by simp only [honest,List.length_map]; exact seed_length rs (BatchNonce.draws_length hb) _)
    rw [fixed,List.map_const',List.sum_replicate_nat]
  · exact fun x _ => bytes pre k rs x

#print axioms expose
end
end No.Series.Adaptive
