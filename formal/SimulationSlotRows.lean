import SimulationSlot
import SimulationBatchProduct
import SimulationBatchMix

/- Relate a batch of independently sampled slots to the established
   adaptive simulator. Condition on the suite, preserve nonce collisions,
   and draw backgrounds after the per-attempt disclosures are known. -/
namespace No.SimulationSlot
set_option autoImplicit false
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open SingleRelease (Source Space nonces)
open BatchAdaptive (Strategy)
open BatchHybrid (product)
open BatchPolicy (Writer model)
open SimulationBatch (Slot observe independently)
open NativeCalls (Program)
open DependentMixture (mix positive)
open LateMask (Close)
open SaltedOracle (backgrounds)

noncomputable section
variable {P : Record.Plan} {A B : Type} (c : Source P) (s : Space P) (x : Tape)

-- An ideal writer retains the frame, including none, independently
-- of which overlay the first occurrence of a repeated nonce installs.
private def writer (b : Bytes) (z : BatchModel.State) : Writer P :=
  ⟨b,z.2,fun _ _ => z.1,z.1⟩

def fill (v : Slot) : List (Writer P) :=
  (backgrounds (s.keys v.nonce)).map fun bg => writer v.nonce (v.state bg)

private theorem fill_size (v : Slot) :
    (fill s v).length = (backgrounds (s.keys v.nonce)).length := List.length_map _

private theorem fill_live (v : Slot) : 0 < (fill s v).length := by
  rw [fill_size,SaltedOracle.background_length]
  exact Nat.pow_pos (Nat.two_pow_pos _)

private theorem model_perm (b : Bytes) :
    ((law c (hashes x) b).flatMap (fill s)).Perm (model c s x b) := by
  apply List.Perm.trans _ ((states_perm c b x (s.keys b)).map (writer (P:=P) b))
  rw [List.map_flatMap]
  apply GoldView.Script.groups
  intro v hit
  simp only [fill,nonce hit,List.map_map,Function.comp_def]
  exact List.Perm.refl _

theorem model_live (b : Bytes) : 0 < (model c s x b).length := by
  rw [← (model_perm c s x b).length_eq]
  exact SaltedBatch.Schedule.positive_flat (live c (hashes x) b) (fill_live s)

private theorem conditional (b : Bytes) :
    Close 1 0 (mix (law c (hashes x) b) (fill s)) (model c s x b) := by
  apply FrameView.permute _ (model_perm c s x b)
  apply LateMask.Close.symm
  apply ProtectedCounts.uniform_mix _ _ _ (m:=(backgrounds (s.keys b)).length)
  · exact fun v _ => ⟨fill_live s v,fill_live s v⟩
  · intro v hit
    rw [fill_size,nonce hit]
  · intro _ _ event
    simp

private theorem nonces_live : 0 < nonces.length := by
  rw [SingleRelease.nonces,ProverBytes.size]
  exact Nat.pow_pos (by decide)

private theorem single_live :
    0 < (mix nonces (law c (hashes x))).length :=
  positive nonces_live fun b _ => live c (hashes x) b

theorem single :
    Close 1 0 (mix (mix nonces (law c (hashes x))) (fill s))
      (mix nonces (model c s x)) := by
  have full (b) := positive (live c (hashes x) b) (fun v _ => fill_live s v)
  exact BatchHybrid.chain (positive nonces_live (fun b _ => full b))
    (SimulationBatch.associate nonces _ _ nonces_live (fun b _ => live c (hashes x) b)
      (fun v _ => fill_live s v))
    (DependentMixture.combine nonces _ _
      (fun b _ => ⟨full b,model_live c s x b⟩) (fun b _ => conditional c s x b))

theorem rows_live (r : Nat) : 0 < (BatchPolicy.rows r (model c s x)).length :=
  BatchHybrid.positive_map fun _ _ => positive nonces_live fun b _ => model_live c s x b

-- A fixed slot list leaves exactly the independent background draws.
-- The list of layers stays in the original order.
private theorem grouped (vs : List Slot) :
    (product (vs.map (fill s))).map (fun ws => (ws.map Writer.simulated,BatchPolicy.layers ws)) =
      (independently s.keys vs).map (fun os => (vs.map Slot.frame,os)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,product,fill,independently,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def,BatchPolicy.layers]
    apply congrArg (fun f => (backgrounds (s.keys v.nonce)).flatMap f)
    funext o
    let put := fun z : List (Option Bytes) × List BatchSuite.Overlay =>
      (v.frame::z.1,v.layer o::z.2)
    have eq := congrArg (List.map put) ih
    rw [List.map_map,List.map_map] at eq
    exact eq

variable (r : Nat) (pre : Program B) (k : Strategy B A)

private theorem observed (vs : List Slot) :
    (independently s.keys vs).map (fun os =>
      observe pre k (vs.map Slot.frame) (BatchSuite.install P (hashes x) os)) =
      (product (vs.map (fill s))).map (BatchPolicy.simulate k pre x) := by
  let post := fun z : List (Option Bytes) × List BatchSuite.Overlay =>
    observe pre k z.1 (BatchSuite.install P (hashes x) z.2)
  have eq := congrArg (List.map post) (grouped s vs).symm
  rw [List.map_map,List.map_map] at eq
  exact eq

theorem slots_live :
    0 < (mix (product ((List.range r).map fun _ => mix nonces (law c (hashes x))))
      (fun vs => independently s.keys vs)).length := by
  apply positive (BatchHybrid.positive_map (fun _ _ => single_live c x))
  intro vs _
  have len := congrArg List.length (grouped s vs)
  rw [List.length_map,List.length_map] at len
  rw [← len]
  exact BatchHybrid.positive_map fun v _ => fill_live s v

theorem slots_observed_live :
    0 < (mix (product ((List.range r).map fun _ => mix nonces (law c (hashes x))))
      (fun vs => (independently s.keys vs).map fun os =>
        observe pre k (vs.map Slot.frame) (BatchSuite.install P (hashes x) os))).length := by
  simp only [observed s x pre k]
  apply positive (BatchHybrid.positive_map (fun _ _ => single_live c x))
  intro vs _
  rw [List.length_map]
  exact BatchHybrid.positive_map fun v _ => fill_live s v

-- No distinct-nonce hypothesis and no conditioning on successful
-- frames. Regrouping the same draws adds zero to the error price.
theorem rows_close :
    Close 1 0
      (mix (product ((List.range r).map fun _ => mix nonces (law c (hashes x))))
        (fun vs => (independently s.keys vs).map fun os =>
          observe pre k (vs.map Slot.frame) (BatchSuite.install P (hashes x) os)))
      ((BatchPolicy.rows r (model c s x)).map (BatchPolicy.simulate k pre x)) := by
  let xs := mix nonces (law c (hashes x))
  let ready := mix xs (fill s)
  let goal := mix nonces (model c s x)
  let call := BatchPolicy.simulate (P:=P) k pre x
  let is := List.range r
  have full : 0 < ready.length :=
    positive (single_live c x) (fun v _ => fill_live s v)
  have live : 0 < goal.length :=
    positive nonces_live fun b _ => model_live c s x b
  have left := (SimulationBatch.independent xs (fill s) is (single_live c x) (fill_live s)).map call
  rw [BatchAdaptive.map_mix] at left
  have right := BatchHybrid.hybrid is (fun _ => ready) (fun _ => goal) call
    (fun _ _ => ⟨full,live⟩)
    (fun _ _ _ _ _ _ _ _ => (single c s x).map _)
  rw [Nat.mul_zero] at right
  have mid : 0 < ((product (is.map fun _ => ready)).map call).length := by
    rw [List.length_map]
    exact BatchHybrid.positive_map fun _ _ => full
  simp only [observed s x pre k]
  exact BatchHybrid.chain mid left right

#print axioms model_live
#print axioms single
#print axioms rows_live
#print axioms slots_live
#print axioms slots_observed_live
#print axioms rows_close
end
end No.SimulationSlot
