import SeriesAssignment
import SeriesRelease
import SeriesAdaptivePrivacy

/- Adaptive private inputs on a fixed public schedule. The client,
   the different writers and their readers use one coherent ideal suite.
   The byte simulator has no private argument. -/
namespace No.Series.Adaptive
set_option autoImplicit false
set_option exponentiation.threshold 520
open NativeCalls (Program)
open NativeRaw (Support)
open Encoding (Bytes)
open BatchAdaptive (post)
open LinkedBatch (Link View Caller Calls Rejected)
open GoldWriterScan (overhead)
open LateMask (Close)
open SeriesSimulator (distribution size)
noncomputable section

variable {A B : Type}

def charge (n Q N prior L : Nat) :=
  error n Q N prior + n * (2 * overhead L)

theorem cost (r Q N prior : Nat) :
    charge r Q N prior 256 =
      r * (3*2^254 + (Q + 2*N + prior + 5)*2^256) + r*(r-1)/2*2^256 :=
  SeriesSimulator.Release.cost r Q (2*N) prior

variable (cs : List Link) (pre : Program B) (caller : Caller B A)
    {support : Support} {horizon L : Nat}

-- As with a single linked statement, one eligible file per public
-- link suffices to extend choices at unreachable positions. Eligibility
-- of the actual policy itself is tested only at actual requests.
def Bound (support : Support) (horizon : Nat) (sim : List (View B A)) (e scans : Nat) :=
  let real := publication cs pre caller support horizon
  let allowed := Allowed cs pre caller support horizon
  let visible := disclose (A:=A) (B:=B) cs
  (∀ choose, allowed choose → 0 < (real choose).length ∧
    ∀ out ∈ real choose, Honest cs pre caller support horizon choose out) ∧
  ((∃ vs, Issued cs vs) →
    (∀ choose, allowed choose →
      Close 1 (e+scans) ((real choose).map visible) (sim.map visible)) ∧
    ∀ left right, allowed left → allowed right →
      Close 1 (2*e) ((real left).map visible) ((real right).map visible))

theorem transfer {sim model : List (View B A)} {e scans : Nat}
    (near : ∀ vs, Issued cs vs → ∀ choose, Allowed cs pre caller support horizon choose →
      0 < model.length ∧ Close 1 e (publication cs pre caller support horizon choose) model)
    (simulate : Close 1 scans sim model) :
    Bound cs pre caller support horizon sim e scans := by
  refine ⟨fun choose ok => ⟨publication_positive ..,fun _ hit => recorded ok hit⟩,?_⟩
  rintro ⟨vs,issued⟩
  have law := near vs issued
  constructor
  · intro choose ok
    obtain ⟨pos,step⟩ := law choose ok
    exact (BatchHybrid.chain pos step simulate.symm).map _
  · intro left right a b
    obtain ⟨pos,step⟩ := law left a
    rw [Nat.two_mul]
    exact (BatchHybrid.chain pos step (law right b).2.symm).map _

variable (old : List Bytes)

-- Both comparisons refer to the same public simulation, for every
-- sufficiently large common support and oracle horizon. The fixed
-- list comparison and the rejection bound retain their original costs.
def Guarantee (f : BatchManifest.Profile cs.length pre (post (strategy cs caller))) (L : Nat) :=
  GoldShared.Eventually fun support horizon =>
    let sim := distribution cs support horizon (f.Q+f.N) L pre (strategy cs caller)
    (∃ ss, Fitted f support horizon cs ss) ∧
    SeriesSimulator.Release.Bound cs pre caller support horizon sim
      (Series.margin cs.length f.Q f.N old.length)
      (SeriesSimulator.Release.error cs.length f.Q f.N old.length L) ∧
    Bound cs pre caller support horizon sim
      (error cs.length f.Q f.N old.length) (cs.length * (2 * overhead L))

theorem bounded (f : BatchManifest.Profile cs.length pre (post (strategy cs caller)))
    (range : L ≤ 512) :
    Guarantee cs pre caller old f L := by
  obtain ⟨names,width,chosen⟩ := SeriesSimulator.Release.bounded cs pre caller old f range
  let full := BatchManifest.plan cs.length pre (post (strategy cs caller))
  refine ⟨names ++ full.support,width,?_⟩
  intro s h sub room
  obtain ⟨⟨ss,stations⟩,fixed⟩ := chosen (fun _ mem => sub (List.mem_append_left _ mem)) room
  have extra : full.support ⊆ s := fun _ mem => sub (List.mem_append_right _ mem)
  refine ⟨⟨ss,stations⟩,fixed,transfer cs pre caller ?_
    (SeriesSimulator.simulation f stations range extra)⟩
  intro vs issued choose good
  obtain ⟨rs,equal,len,ready,same⟩ := adapt (caller:=caller) (choose:=choose) stations issued good
  rw [same]
  have law := privacy old f ready len
  rw [equal] at law
  exact law

theorem adaptive :
    Guarantee cs pre caller old
      (BatchManifest.plan cs.length pre (post (strategy cs caller))) 256 :=
  bounded cs pre caller old _ (by decide)

-- Transcript accounting and simulation costs use the same public
-- query allowance. The real writer cost at any prefix is tape_bytes.
theorem audited {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) cs.length N) :
    let total := Q + (N + cs.length * GoldFinish.perFile 256)
    size cs total 256 ≤ cs.length * 491813184 + 32*total ∧
      Guarantee cs pre caller old (priced cs early later) 256 :=
  ⟨SeriesSimulator.allowance cs _,bounded cs pre caller old _ (by decide)⟩

#print axioms cost
#print axioms transfer
#print axioms bounded
#print axioms adaptive
#print axioms audited
end
end No.Series.Adaptive
