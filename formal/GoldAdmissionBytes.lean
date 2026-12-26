import LinkedBatch
import GoldProjection
import SimulationBytePrivacy
import SimulationRun

/- One padded attempt on a fixed public link. The probe sees the
   prelude log and the actual writer result, even on refusal. The last
   bit is the outer reader's verdict, with false for a missing file.
   The finite ideal suite population and public byte allowance are
   chosen independently of the private file. -/
namespace No.GoldAdmissionBytes
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeCalls (Entry Program)
open NativeWorld (hashes)
open SimulationVerify (View after accepted emitted rejected)
open LinkedBatch (Link)
open SingleRelease (Space)
open Distance (count)
open LateMask (Close)
noncomputable section

variable {A B : Type} (c : Link) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)

abbrev actual (s : Space c.P) (v : ByteArray) : List (View B A) :=
  GoldProjection.Observations (fun _ => c.read) (c.issue v) c.src before probe s

def visible (v : View B A) := (c.publicData,c.text.toUTF8,v)

def Replayed (v : View B A) :=
  ∃ h, NativeJoint.Xof h ∧ v.2.2 = (after c.src.val probe v.1 v.2.1).run h ∧
    accepted v = (v.2.1.map (c.read h)).getD false

variable (f : RawManifest.Profile before (after c.src.val probe))

-- The simulator's setup and the replay of the post-release observer
-- can use different suites. The post-release log and reader verdict
-- must use the same one. Work counters are absent from the view.
def Simulated (v : View B A) :=
  Replayed c probe v ∧
  ∃ (hash : NativeFri.Suite) (nonce : Bytes) (prior back salt : ByteArray) (fields : Bytes),
    NativeJoint.Xof hash ∧ fields.length = SimulationFields.need c.P 256 ∧
    let r := SimulationRun.run c.src.val hash nonce f.N before (after c.src.val probe)
      prior back salt fields
    r.2.observation = v ∧ SimulationRun.Within c.P 256 f.N fields.length r ∧
    SimulationObserver.Within (SimulationIndexed.setup c.src.val hash nonce) c.P f v ∧
    (r.2.branch = none → r.2.challenges = ⟨0,0⟩ ∧ v.2.1 = none)

theorem simulated {s : Space c.P} {v : View B A}
    (hit : v ∈ SimulationBytes.distribution c.src.val s f.N 256 before (after c.src.val probe)) :
    Simulated c before probe f v := by
  obtain ⟨h,n,p,b,salt,fields,law,size,same,bound,seen⟩ :=
    SimulationRun.distribution c.src.val s f 256 hit
  have stop := SimulationRun.stopped c.src.val n p b salt fields f law
  have result := (SimulationRun.verdict c.src.val n p b salt fields f law).2
  refine ⟨?_,h,n,p,b,salt,fields,law,size,same,?_,seen,?_⟩
  · rw [← same]
    obtain ⟨hash,xof,log,read⟩ := result
    refine ⟨hash,xof,log,?_⟩
    rw [c.src.property.1,c.src.property.2] at read
    rw [funext (c.reader hash)]
    exact read
  · rw [c.src.property.2] at bound
    rw [size]
    exact bound
  · rw [← same]
    exact stop

private theorem reader (h : NativeFri.Suite) :
    c.read h = GoldWire.read c.text.toUTF8 none .padded h := by
  have parsed : TextRecord.decodePlan c.text = some c.P := by
    rw [← c.src.property.1]
    exact c.src.val.parsed
  funext b
  rw [c.reader,GoldWire.verdict (rel := none) (q := none) (GoldWire.canonical parsed).1 trivial]
  rfl

private theorem observations_eq (s : Space c.P) {v : ByteArray} {ys : List Nat}
    (same : ∀ h t, c.issue v h t =
      GoldProducer.issue h .padded c.text.toUTF8 (GoldValues.encode ys) t) :
    actual c before probe s v = GoldWire.observations c.src.val before probe
      c.text.toUTF8 (GoldValues.encode ys) none s := by
  simp only [actual,GoldProjection.Observations,GoldWire.observations,same,reader]
  rfl

private theorem missed (s : Space c.P) (ys : List Nat) :
    count (GoldWire.observations c.src.val before probe
      c.text.toUTF8 (GoldValues.encode ys) none s) (fun v => accepted v = false) =
    count (GoldPaddedRate.population c.P s.suites) (fun z =>
      ¬GoldWire.Issued c.text.toUTF8 (GoldValues.encode ys) none .padded (hashes z.1) z.2) := by
  rw [GoldWire.observations,Proximity.count_map]
  apply congrArg (count _)
  funext z
  apply propext
  simp only [GoldWire.observe,accepted,GoldWire.Issued]
  cases GoldProducer.issue (hashes z.1) .padded c.text.toUTF8 (GoldValues.encode ys) z.2 <;> simp

variable (history : List Bytes)

-- Keep the two simulator scans in addition to the writer's three.
-- The error is scaled by 2^512, as in SimulationBytes.audit.
def Bound (s : Space c.P) :=
  let sim := SimulationBytes.distribution c.src.val s f.N 256 before (after c.src.val probe)
  let err := SimulationBytes.error history f 256
  let worlds := s.suites.length
  let trials := GoldPaddedRate.population c.P s.suites
  let refuse := GoldPaddedRate.price worlds (2^20+68)
  let showAll := visible (A:=A) (B:=B) c
  SimulationBytes.size c.P f.N 256 ≤ 491813184 + 32*f.N ∧
  0 < sim.length ∧ (∀ v ∈ sim, Simulated c before probe f v) ∧
  ∀ input, c.ready input →
    let out := actual c before probe s input
    0 < out.length ∧ out.length = trials.length ∧
    (∀ v ∈ out, Replayed c probe v ∧ accepted v = emitted v) ∧
    2^256 * worlds * count trials (fun z => c.issue input (hashes z.1) z.2 = none) ≤
      refuse * trials.length ∧
    Close 1 err (out.map showAll) (sim.map showAll) ∧
    Close 1 err (out.map emitted) (sim.map accepted) ∧
    2^512 * count sim rejected ≤ err * sim.length ∧
    2^512 * worlds * count sim (fun v => accepted v = false) ≤
      (2^256 * refuse + err * worlds) * sim.length

-- One allocation for all admissible original files. Instantiations
-- use the raw plan link, the marked disclosure link, or the LF graph
-- link. Malformed files and unavailable routes furnish no premise.
theorem release {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    let f := SimulationVerify.profile c.src.val before probe early later
    GoldShared.Eventually fun support horizon =>
      ∃ s : Space c.P, s.support = support ∧ s.blocks = horizon ∧
        Bound c before probe f history s := by
  intro f
  have fit : GoldVerifierInput.Bounded c.text.toUTF8 c.src.val.text := by
    simpa only [c.src.property.1] using (GoldWire.canonical c.src.val.parsed).1
  obtain ⟨base,n,ready⟩ := GoldShared.padded c.src.val history before probe c.src.property.2 f
  refine ⟨base,n,?_⟩
  intro support horizon sub room
  obtain ⟨s,rfl,rfl,all⟩ := GoldWire.padded_bound c.src.val history before probe
    c.src.property.2 fit (ready sub room)
  refine ⟨s,rfl,rfl,SimulationBytes.allowance c.src.val.limits _,SimulationBytes.positive ..,
    fun _ hit => simulated c before probe f hit,?_⟩
  intro input ok out
  obtain ⟨ys,_,checked,same⟩ := c.writer ok
  have assigned : GoldWire.Assignment c.text.toUTF8 c.src.val.text c.P (GoldValues.encode ys) :=
    ⟨ys,GoldValues.accepted fit.1 fit.2 c.src.val.parsed checked,checked⟩
  obtain ⟨live,_,_,produce⟩ := all none none trivial c.src.val.parsed ⟨ys,checked⟩
  obtain ⟨pos,len,loss,near,real⟩ := produce _ assigned
  have close := BatchHybrid.chain live near
    (SimulationBytes.demand c.src.val f.N 256 before (after c.src.val probe) s (by decide)).symm
  have events := SimulationVerify.events pos (fun _ hit => (real _ hit).2) close
  have decline := loss
  have misses := missed c before probe s ys
  rw [Space.suites] at misses
  rw [← misses,← len] at decline
  have rate := GoldShared.simulated_rate pos decline close
  unfold out
  rw [observations_eq c before probe s same]
  refine ⟨pos,len,?_,?_,close.map _,events.2,events.1,rate⟩
  · intro v hit
    obtain ⟨⟨h,xof,log,read⟩,verdict⟩ := real v hit
    exact ⟨⟨h,xof,log,by rw [reader]; exact read⟩,verdict⟩
  · apply Nat.le_trans _ loss
    apply Nat.mul_le_mul_left
    apply Distance.mono
    rintro z _ absent ⟨b,issued,_⟩
    rw [same] at absent
    rw [absent] at issued
    contradiction

#print axioms simulated
#print axioms release
end
end No.GoldAdmissionBytes
