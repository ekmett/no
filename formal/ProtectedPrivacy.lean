import ProtectedWeights
import ProtectedPolicy
import ProtectedRandom

/- An explicit script for the byte observer. Its inputs are the public
   program and oracle suite. The observer releases one serialized frame
   or failure and makes no additional protected-leaf queries. -/
namespace No.ProtectedPrivacy
open ProtectedPrefix ProtectedSetup ProtectedWeights
open NativeProjection (Selection)
open LinkedComplete (Field)
open Encoding (Bytes)
open SaltedBatch.Schedule (Roots)
open ProtectedDraws.Profile (policy openings)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} (p : Prefix) (lim : Limits P)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

-- Establish the public geometry with an empty request before installing
-- the actual observers. Their domain and budget proofs use this geometry.
private def base : Script P (Option Bytes) 0 sel u :=
  let a := script lim ok
  let codec := ProtectedBatch.codec sel ((layout P).latePoint sel) (layout P).earlyPoint
  let empty := fun roots : Roots =>
    (⟨fun h => (weights p P sel u roots h).val,fun h => (weights p P sel u roots h).property,
      fun _ _ => [],by simp,fun _ _ => by
        simpa using List.length_pos_of_mem a.late.layout.hit⟩ : AdaptiveScaled.Policy a.late)
  let c : ProtectedBranch.Config P sel Goldilocks.F GoldCubic.E (Option Bytes) 0
      (ProtectedBatch.schedule (height P) (ProtectedPrefix.gold P)) :=
    ⟨a,ProtectedRandom.draws a,empty,early p P sel u,fun _ _ _ _ _ => none,codec,
      AdaptiveMerkle.all a empty codec _,see p P sel u⟩
  ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by rw [count]; exact ok.ok,rfl⟩

def run : Script P (Option Bytes) 0 sel u :=
  let a := base p lim ok
  let d := streams p P sel u
  let ws := weights p P sel u
  { a with c := { a.c with
      policy := policy a lim.native d ws
      ask := d.observer a.c.p
      openings := openings a lim.native d ws } }

open Classical in
def scripts : Scripts p P (Option Bytes) 0 where
  build sel u := if yes : Chosen P sel u then some (run p lim yes) else none
  ready := by
    intro bits trace aux sel u _ hit
    rw [dif_pos (accepted p hit)]
    rfl

-- The generated views never take the malformed-view fallback. The
-- address lists are precisely the signed and rotated protocol batches.
theorem actual (roots : Roots) (z : List LateMask.Coin → ScalarView.Script.Data Goldilocks.F)
    (data : PaddingMask.Schedule.Data (Field sel)) (x : (script lim ok).Input) :
    let c := (run p lim ok).c
    let o := AdaptiveMerkle.emit c.p c.policy c.early c.ask z data roots x
    let ids := (streams p P sel u).ids roots o
    c.openings.pick roots o = ProtectedBatch.choice (height P) (ProtectedPrefix.gold P)
      ids.1 ids.2 :=
  ProtectedDraws.Profile.actual (base p lim ok) lim.native (streams p P sel u)
    (weights p P sel u) rfl z data roots x

theorem simulated (roots : Roots) (x : AdaptiveMerkle.Reference (script lim ok)) :
    let c := (run p lim ok).c
    let o := AdaptiveMerkle.simulate c.p c.policy c.early c.ask roots x
    let ids := (streams p P sel u).ids roots o
    c.openings.pick roots o = ProtectedBatch.choice (height P) (ProtectedPrefix.gold P)
      ids.1 ids.2 :=
  ProtectedDraws.Profile.simulated (base p lim ok) lim.native (streams p P sel u)
    (weights p P sel u) rfl roots x

def release : ProtectedSelection.Report (Option Bytes) → Option Bytes
  | .done _ _ _ proof => proof
  | _ => none

variable (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (background : SaltedBatch.Key → SaltedBatch.Word) (node : SaltedBatch.Parents)

def real := ((protocol p P (scripts p lim)).real r valid background node).map release

def model := ((protocol p P (scripts p lim)).model background node).map release

-- One frame or a public failure, without any auxiliary leaf reads.
-- This comparison uses uniform ideal occupied labels and fresh
-- independent row salts. It is not a claim about a concrete hash.
theorem joint (pass : Record.check (Compare.compile P) r.inputs = true) :
    0 < (real p lim r valid background node).length ∧
    0 < (model p lim background node).length ∧
    LateMask.Close 3 (2^254) (real p lim r valid background node) (model p lim background node) := by
  obtain ⟨left,right,law⟩ := privacy p P (scripts p lim) r valid pass background node
  refine ⟨by rw [real,List.length_map]; exact left,
    by rw [model,List.length_map]; exact right,?_⟩
  intro event
  exact (law.map release) event

end
#print axioms scripts
#print axioms actual
#print axioms simulated
#print axioms joint
end No.ProtectedPrivacy
