import SeriesSimulatorData
import SimulationBatchProduct

/- Each entry carries its own public support. Install a plan-tagged
   layer at every position, preserving the order even on nonce collisions. -/
namespace No.SeriesSimulator
set_option autoImplicit false
open SaltedBatch (Key)
open SaltedOracle (Oracle backgrounds)

def joint (r i : Nat) (vs : List Entry) : List Key :=
  SimulationBatch.Position.joint Prod.fst r i vs

private def install (e : Entry) (bg : Oracle) : Series.Layer := (e.2.1,e.2.2.layer bg)

noncomputable def independently : List Entry → List (List Series.Layer)
  | [] => [[]]
  | e::vs => (backgrounds e.1).flatMap fun o =>
      (independently vs).map (install e o :: ·)

theorem joint_nodup (r i : Nat) (vs : List Entry)
    (room : i + vs.length ≤ r) (uniq : ∀ e ∈ vs, e.1.Nodup) :
    (joint r i vs).Nodup :=
  SimulationBatch.Position.joint_nodup Prod.fst r i vs room uniq

private theorem included (r i : Nat) (vs : List Entry) (bg : Oracle) :
    List.zipWith install vs (SimulationBatch.Position.backgroundsAt r i bg vs) =
      layers r i bg (vs.map Prod.snd) := by
  induction vs generalizing i with
  | nil => rfl
  | cons e vs ih =>
    rw [SimulationBatch.Position.backgroundsAt,List.zipWith_cons_cons,List.map_cons,layers,ih]
    rfl

private theorem installed (vs : List Entry) :
    (SimulationBatch.Position.slotBackgrounds Prod.fst vs).map (List.zipWith install vs) = independently vs := by
  induction vs with
  | nil => rfl
  | cons e vs ih =>
    rw [independently,← ih]
    simp only [SimulationBatch.Position.slotBackgrounds,List.map_cons,BatchHybrid.product,List.map_flatMap,
      List.map_map,Function.comp_def,List.zipWith_cons_cons]

theorem layers_perm (r i : Nat) (vs : List Entry)
    (room : i + vs.length ≤ r) (uniq : ∀ e ∈ vs, e.1.Nodup) :
    ((backgrounds (joint r i vs)).map (fun bg => layers r i bg (vs.map Prod.snd))).Perm
      (independently vs) := by
  have h := (SimulationBatch.Position.backgrounds_perm Prod.fst r i vs room uniq).map (List.zipWith install vs)
  simpa only [List.map_map,Function.comp_def,included,installed,joint] using h

#print axioms joint_nodup
#print axioms layers_perm
end No.SeriesSimulator
