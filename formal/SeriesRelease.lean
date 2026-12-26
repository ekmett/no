import SeriesAudit
import SeriesSimulatorPrivacy

/- Public byte simulation for an adaptive client of a fixed ordered
   list of padded statements. Each private list is fixed before any
   replies. Stopping, refusing and reading interleave on one suite. -/
namespace No.SeriesSimulator.Release
open Encoding (Bytes)
open NativeWorld (pool hashes)
open NativeRaw (Support)
open NativeCalls (Program)
open BatchAdaptive (post)
open LinkedBatch (Caller Link Calls View released Rejected)
open Series (Issued strategy disclose publication)
open GoldWriterScan (overhead)
open LateMask (Close)
set_option autoImplicit false
set_option exponentiation.threshold 520
noncomputable section

variable {A B : Type} (cs : List Link) (pre : Program B) (caller : Caller B A)

-- The observer sees a prefix, including every refusal and all reader
-- requests. An emitted frame need not verify in the simulated run.
def Simulated (out : View B A) :=
  ∃ h fs, NativeJoint.Xof h ∧ BatchManifest.Short fs ∧ fs.length = cs.length ∧
    out = Series.present cs pre caller h fs ∧
    ∃ result rest, fs = released out.2.1 ++ rest ∧
      out.2.2 = some (Series.verdicts h cs (released out.2.1),result) ∧
      (result = none → rest = [])

theorem observed {h : NativeFri.Suite} (law : NativeJoint.Xof h)
    (fs : List (Option Bytes)) (short : BatchManifest.Short fs)
    (size : fs.length = cs.length) :
    Simulated cs pre caller (SimulationBatch.observe pre (strategy cs caller) fs h) := by
  have eq : SimulationBatch.observe pre (strategy cs caller) fs h =
      Series.present cs pre caller h fs :=
    congrArg (pre.run h,·) (Series.audit_eq law (caller (pre.run h)) cs fs [])
  rw [eq]
  exact ⟨h,fs,law,short,size,rfl,Series.tally h size (caller (pre.run h)) []⟩

def error (r Q N prior L : Nat) :=
  (BatchRelease.error r Q N prior + r*(3*2^256)) + r*(2*overhead L)

theorem cost (r Q N prior : Nat) :
    error r Q N prior 256 =
      r * (3*2^254 + (Q + N + prior + 5)*2^256) + (r*(r-1)/2)*2^256 := by
  have scan : overhead 256 = 2^256 := rfl
  rw [error,BatchRelease.error,BatchRelease.collisions,scan]
  unfold ProtectedSelection.Protocol.cost
  generalize (2:Nat)^256 = t
  generalize (2:Nat)^254 = u
  rw [show (5 : Nat) = 3 + 2 from rfl]
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

variable {cs pre caller} {support : Support} {horizon L : Nat}
    (f : BatchManifest.Profile cs.length pre (post (strategy cs caller)))

-- Replay the entire caller against one coherent suite, including all
-- prelude requests and the reader's requests at each taken position.
theorem installed {h : NativeFri.Suite} (law : NativeJoint.Xof h) (L : Nat) (bs : Bytes) :
    let vs := (split cs h L bs).1
    ∃ bg, replay cs h (f.Q+f.N) L pre (strategy cs caller) bs =
      SimulationBatch.observe pre (strategy cs caller) (vs.map (fun v => v.2.frame))
        (Series.install h (layers vs.length 0 bg vs)) := by
  let vs := (split cs h L bs).1
  let draw := SimulationWords.stream ⟨(split cs h L bs).2.toArray⟩
  have len : vs.length = cs.length := split_length ..
  have short : BatchManifest.Short ((vs.map Prod.snd).map SimulationBatch.Slot.frame) := by
    rw [List.map_map]
    exact frames cs h L bs
  obtain ⟨bg,eq⟩ := replay_eq h vs pre (strategy cs caller) _ draw law
    (SimulationBatch.join_budget f ((List.length_map ..).trans len) short)
  exact ⟨bg,eq⟩

theorem coherent {h : NativeFri.Suite} (law : NativeJoint.Xof h) (L : Nat) (bs : Bytes) :
    Simulated cs pre caller (replay cs h (f.Q+f.N) L pre (strategy cs caller) bs) := by
  obtain ⟨bg,eq⟩ := installed f law L bs
  rw [eq]
  exact observed _ _ _ (Series.xof _ _ law) _ (frames cs h L bs)
    ((List.length_map ..).trans (split_length cs h L bs))

theorem clean {vs : List ByteArray} (ready : Issued cs vs)
    {out : View B A} (hit : out ∈ publication cs pre caller support horizon vs) :
    ¬ Rejected out := by
  obtain ⟨_,_,_,_,_,_,_,_,_,done,_⟩ := Series.recorded ready hit
  unfold Rejected
  rw [done,Option.map_some]
  exact fun h => h rfl

variable (cs : List Link) (pre : Program B) (caller : Caller B A)

-- The original comparison of any two issued lists keeps its own
-- bound. Only the comparison to simulation incurs the scan error.
def Bound (support : Support) (horizon : Nat) (sim : List (View B A))
    (pair charge : Nat) :=
  let visible := disclose (A:=A) (B:=B) cs
  Series.Privacy cs pre caller pair support horizon ∧
  0 < sim.length ∧ (∀ out ∈ sim, Simulated cs pre caller out) ∧
  ((∃ vs, Issued cs vs) → 2^512 * Distance.count sim Rejected ≤ charge * sim.length) ∧
  ∀ vs, Issued cs vs → Close 1 charge
    ((publication cs pre caller support horizon vs).map visible) (sim.map visible)

theorem transfer {sim : List (View B A)} {pair charge : Nat}
    (law : Series.Privacy cs pre caller pair support horizon)
    (live : 0 < sim.length) (valid : ∀ out ∈ sim, Simulated cs pre caller out)
    (near : ∀ vs, Issued cs vs → Close 1 charge
      (publication cs pre caller support horizon vs) sim) :
    Bound cs pre caller support horizon sim pair charge := by
  refine ⟨law,live,valid,?_,fun ws hw => (near ws hw).map _⟩
  rintro ⟨vs,ready⟩
  exact LinkedBatch.rejection (law.1 vs ready).1 (fun _ hit => clean ready hit) (near vs ready)

-- Every output has an exact fixed-length byte tape on one member
-- of the common suite population, even if the client stopped early.
theorem sampled {n : Nat} {out : View B A}
    (hit : out ∈ distribution cs support horizon n L pre (strategy cs caller)) :
    ∃ x ∈ pool support horizon, ∃ bs : Bytes, bs.length = size cs n L ∧
      replay cs (hashes x) n L pre (strategy cs caller) bs = out := by
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hit
  obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp mem
  exact ⟨x,hx,bs,LateMask.draw_length hb,rfl⟩

variable (old : List Bytes)

def Guarantee (f : BatchManifest.Profile cs.length pre (post (strategy cs caller))) (L : Nat) :=
  GoldShared.Eventually fun support horizon =>
    (∃ ss, Series.Fitted f support horizon cs ss) ∧
    Bound cs pre caller support horizon
      (distribution cs support horizon (f.Q+f.N) L pre (strategy cs caller))
      (Series.margin cs.length f.Q f.N old.length)
      (error cs.length f.Q f.N old.length L)

theorem bounded (f : BatchManifest.Profile cs.length pre (post (strategy cs caller)))
    (range : L ≤ 512) : Guarantee cs pre caller old f L := by
  let full := BatchManifest.plan cs.length pre (post (strategy cs caller))
  obtain ⟨names,width,all⟩ := Series.bounded cs pre caller old f
  refine ⟨names ++ full.support,width,?_⟩
  intro support horizon sub room
  obtain ⟨_,_,⟨ss,fixed⟩,law⟩ := all (fun _ hit => sub (List.mem_append_left _ hit)) room
  have extra : full.support ⊆ support := fun _ hit => sub (List.mem_append_right _ hit)
  refine ⟨⟨ss,fixed⟩,transfer cs pre caller law (positive ..) ?_ ?_⟩
  · intro out hit
    obtain ⟨x,_,bs,_,rfl⟩ := sampled cs pre caller hit
    exact coherent f (NativeWorld.xof x) L bs
  intro vs ready
  obtain ⟨rs,chosen,len,valid,same⟩ := Series.rows fixed ready
  rw [Series.publication_eq pre caller same]
  exact close old f fixed chosen valid len range extra

theorem adaptive :
    Guarantee cs pre caller old
      (BatchManifest.plan cs.length pre (post (strategy cs caller))) 256 :=
  bounded cs pre caller old _ (by decide)

-- Charge the prelude and client separately, and allow one verification
-- per scheduled frame. The trailing background stream is shared.
theorem audited {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) cs.length N) :
    let total := Q + (N + cs.length * GoldFinish.perFile 256)
    size cs total 256 ≤ cs.length * 491813184 + 32*total ∧
      Guarantee cs pre caller old (Series.priced cs early later) 256 :=
  ⟨allowance cs _,bounded cs pre caller old _ (by decide)⟩

#print axioms observed
#print axioms cost
#print axioms installed
#print axioms coherent
#print axioms clean
#print axioms transfer
#print axioms sampled
#print axioms bounded
#print axioms adaptive
#print axioms audited
end
end No.SeriesSimulator.Release
