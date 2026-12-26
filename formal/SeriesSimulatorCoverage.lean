import SeriesSimulatorRun
import SeriesSimulatorProduct
import SimulationBatchCoverage

/- Check protected requests against each position's own manifest.
   Stamping separates positions, including positions with the same
   nonce. The interpreter does not inspect any finite support. -/
namespace No.SeriesSimulator
set_option autoImplicit false
open NativeCalls (Request Program)
open NativeLift (Listed)
open NativeRaw (Support)
open NativeFri (Suite)
open BatchAdaptive (Strategy post)
open BatchManifest (Short)
open OrdinaryPrivacy (queries)
open SimulationBatch (join observe)
open ProtectedPrefix (height gold)

variable {A B : Type} {support : Support} {r : Nat} {vs : List Entry}
  {pre : Program B} {k : Strategy B A} {h : Suite}

def Covered (support : Support) (e : Entry) :=
  e.1.Nodup ∧ (ProtectedXof.Manifest.mk e.2.2.nonce (height e.2.1) (gold e.2.1) support e.1).Covers

theorem answer_spec (q : Request) (r i : Nat) (law : NativeJoint.Xof h)
    (known : Listed support q) (manifest : ∀ e ∈ vs, Covered support e) :
    match answer h r i q (vs.map Prod.snd) with
    | .inl b => b.length = q.width
    | .inr (key,reply) => key ∈ joint r i vs ∧ ∀ w, (reply w).length = q.width := by
  rw [answer,SimulationBatch.answer_map]
  exact SimulationBatch.answer_with_spec (fun e : Entry => e.2.1) (fun e => e.2.2)
    Prod.fst q r i law known (fun e he => (manifest e he).2)

theorem covered (subset : (BatchManifest.plan r pre (post k)).support ⊆ support)
    (manifest : ∀ e ∈ vs, Covered support e)
    (size : vs.length = r) (short : Short (vs.map (fun e => e.2.2.frame)))
    (law : NativeJoint.Xof h) (n : Nat) :
    queries (translate h (vs.map Prod.snd) (join pre k ((vs.map Prod.snd).map Prod.snd)) n) ⊆
      joint r 0 vs := by
  have len : ((vs.map Prod.snd).map Prod.snd).length = r := by simp [size]
  have bound := SimulationBatch.join_covered pre k len (by simp only [List.map_map]; exact short)
  unfold translate
  rw [List.length_map,size]
  exact SimulationBatch.queries_with (h:=h)
    (handle:=fun q => answer h r 0 q (vs.map Prod.snd))
    (fun q hit => answer_spec q r 0 law hit manifest) _ (NativeManifest.extend bound subset) n

theorem exact (f : BatchManifest.Profile r pre (post k))
    (subset : (BatchManifest.plan r pre (post k)).support ⊆ support)
    (manifest : ∀ e ∈ vs, Covered support e)
    (size : vs.length = r) (short : Short (vs.map (fun e => e.2.2.frame)))
    (law : NativeJoint.Xof h) :
    LateMask.Close 1 0
      ((SimulationBackground.seeds (f.Q + f.N)).map (run h (f.Q + f.N) pre k (vs.map Prod.snd)))
      ((independently vs).map fun os =>
        observe pre k (vs.map (fun e => e.2.2.frame)) (Series.install h os)) := by
  let q := translate h (vs.map Prod.snd) (join pre k ((vs.map Prod.snd).map Prod.snd)) (f.Q + f.N)
  have uniq := fun e he => (manifest e he).1
  have room : 0 + vs.length ≤ r := by omega
  have len : ((vs.map Prod.snd).map Prod.snd).length = r := by simp [size]
  have bound := SimulationBatch.join_budget f len (by simp only [List.map_map]; exact short)
  apply FrameView.permute (vs:=(SaltedOracle.backgrounds (joint r 0 vs)).map q.run)
  · apply SimulationBatch.backgrounds_close q (joint_nodup _ _ _ room uniq)
    exact covered subset manifest size short law _
  · have perm := (layers_perm _ _ _ room uniq).map
      (fun os => observe pre k (vs.map (fun e => e.2.2.frame)) (Series.install h os))
    have evaluate (bg : SaltedOracle.Oracle) : q.run bg =
        observe pre k (vs.map (fun e => e.2.2.frame))
          (Series.install h (layers r 0 bg (vs.map Prod.snd))) := by
      unfold q
      rw [translate_eq _ _ _ _ _ _ law bound,List.map_map,List.length_map,size]
      rfl
    simpa only [List.map_map,Function.comp_def,evaluate] using perm

#print axioms answer_spec
#print axioms covered
#print axioms exact
end No.SeriesSimulator
