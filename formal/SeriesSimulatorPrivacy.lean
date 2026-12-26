import SeriesSimulatorModel
import SimulationSlotRows

/- The tape size and simulator depend only on the public links and
   caller profile. All positions read the same finite ideal suite. -/
namespace No.SeriesSimulator
set_option autoImplicit false
set_option exponentiation.threshold 520
open NativeCalls (Program)
open NativeWorld (pool hashes)
open Encoding (Bytes)
open LinkedBatch (Link)
open BatchAdaptive (Strategy post)
open Series (Station Row)
open BatchHybrid (chain)
open DependentMixture (mix)
open LateMask (Close)
open GoldWriterScan (overhead)
open ProverBytes (tape)
noncomputable section
variable {A B : Type}

def distribution (cs : List Link) (support : NativeRaw.Support) (horizon n L : Nat)
    (pre : Program B) (k : Strategy B A) :=
  (pool support horizon).flatMap fun x =>
    (tape (size cs n L)).map (replay cs (hashes x) n L pre k)

theorem positive (cs : List Link) (support : NativeRaw.Support) (horizon n L : Nat)
    (pre : Program B) (k : Strategy B A) :
    0 < (distribution cs support horizon n L pre k).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map,ProverBytes.size]
  exact Nat.pow_pos (by decide)

variable {support : NativeRaw.Support} {horizon L : Nat} {cs : List Link}
  {ss : List Station} {rs : List Row} {pre : Program B} {k : Strategy B A}

theorem simulation (f : BatchManifest.Profile cs.length pre (post k))
    (fixed : Series.Fitted f support horizon cs ss) (range : L ≤ 512)
    (extra : (BatchManifest.plan cs.length pre (post k)).support ⊆ support) :
    Close 1 (cs.length * (2 * overhead L))
      (distribution cs support horizon (f.Q+f.N) L pre k)
      ((mix (Series.indices support horizon cs.length)
        (Series.publicView pre (post k) ss)).map BatchAdaptive.project) := by
  let worlds := pool support horizon
  let draws := BatchNonce.draws cs.length
  let sim := fun x bs => samples cs bs (hashes x) (f.Q+f.N) pre k
  let model := fun x bs =>
    (Series.publicView pre (post k) ss (x,bs)).map BatchAdaptive.project
  have live (x) (bs) : 0 < (model x bs).length := by
    unfold model Series.publicView Series.model
    rw [List.length_map,List.length_map]
    apply BatchHybrid.positive_map
    intro p _
    simpa only [Series.ideal,BatchRows.ideal,BatchPolicy.model,List.length_map] using
      SimulationSlot.model_live p.1.src p.1.space x p.2
  have wp := NativeWorld.live support horizon
  have dp := BatchNonce.positive cs.length
  have m (x) : 0 < (mix draws (model x)).length :=
    DependentMixture.positive dp (fun bs _ => live x bs)
  have s (x) : 0 < (mix draws (sim x)).length :=
    DependentMixture.positive dp (fun bs _ => samples_positive ..)
  have grouped := Series.groupFirst worlds draws model wp dp (fun x _ bs _ => live x bs)
  rw [BatchAdaptive.map_mix]
  refine chain (q:=cs.length*(2*overhead L))
    (DependentMixture.positive wp (fun x _ => m x)) ?_ grouped.symm
  apply ProtectedCounts.uniform_mix _ _ _ _ (fun _ _ => List.length_map ..)
  · intro x _
    refine chain (t:=0) (s x) (hybrid cs (hashes x) _ _ pre k range) ?_
    exact DependentMixture.combine draws (sim x) (model x)
      (fun bs _ => ⟨samples_positive ..,live x bs⟩)
      (fun _ hb => conditional x fixed rfl hb extra)
  · intro x _
    rw [List.length_map,ProverBytes.size]
    exact ⟨Nat.pow_pos (by decide),m x⟩

/-- Compare any admitted private list to the same public byte experiment. -/
theorem close (old : List Bytes) (f : BatchManifest.Profile cs.length pre (post k))
    (fixed : Series.Fitted f support horizon cs ss) (chosen : rs.map Row.toStation = ss)
    (ready : ∀ r ∈ rs, Row.Ready support horizon r) (len : rs.length = cs.length)
    (range : L ≤ 512)
    (extra : (BatchManifest.plan cs.length pre (post k)).support ⊆ support) :
    Close 1 ((BatchRelease.error cs.length f.Q f.N old.length + cs.length*(3*2^256)) +
      cs.length*(2*overhead L))
      ((Series.runs support horizon pre (post k) rs).map BatchAdaptive.project)
      (distribution cs support horizon (f.Q+f.N) L pre k) := by
  have law := Series.privacy old f ready len
  rw [chosen] at law
  exact chain (by rw [List.length_map]; exact law.1) (law.2.map BatchAdaptive.project)
    (simulation f fixed range extra).symm

#print axioms positive
#print axioms simulation
#print axioms close
end
end No.SeriesSimulator
