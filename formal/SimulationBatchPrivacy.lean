import LinkedBatch
import SimulationSlotRows
import SimulationBatchBytes
import SimulationSlotBytes
import SimulationBatchCoverage
import SimulationBatchProduct

/- The attempt cap fixes the number of draws. Refusals consume slots.
   A caller can inspect earlier answers, stop, or request the next
   release. The simulator takes only public inputs. The observed
   transcript excludes private policy choices and unused bytes. -/
namespace No.SimulationBatchPrivacy
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeWorld (hashes Tape)
open NativeCalls (Program)
open SingleRelease (Source Space Allocated)
open LateMask (Close)
open BatchAdaptive (Output Strategy post)
open SimulationBatch (Slot run observe independently)
open SimulationBackground (seeds)
open GoldWriterScan (overhead)
open DependentMixture (mix)
open BatchHybrid (product chain)
noncomputable section

variable {P : Record.Plan} {A B : Type} {r L : Nat} {pre : Program B} {k : Strategy B A}

private def draws (r : Nat) (xs : List Slot) :=
  product ((List.range r).map fun _ => xs)

private theorem positive {xs : List Slot} (live : 0 < xs.length) :
    0 < (draws r xs).length :=
  BatchHybrid.positive_map (fun _ _ => live)

-- Hold one background stream fixed throughout the entire interaction,
-- then average over it. This charges both field scans at each slot.
def samples (P : Record.Plan) (x : Tape) (n : Nat) (pre : Program B)
    (k : Strategy B A) (r : Nat) (xs : List Slot) : List (Output B A) :=
  (draws r xs).flatMap fun vs => (seeds n).map (run P (hashes x) n pre k vs)

private theorem live (P : Record.Plan) (x : Tape) (n : Nat) (pre : Program B)
    (k : Strategy B A) (r : Nat) {xs : List Slot} (pos : 0 < xs.length) :
    0 < (samples P x n pre k r xs).length := by
  apply SaltedBatch.Schedule.positive_flat (positive pos)
  intro _
  rw [List.length_map]
  exact SimulationBackground.live n

theorem hybrid (c : Source P) (x : Tape) (r n : Nat) (pre : Program B) (k : Strategy B A)
    (range : L ≤ 512) :
    Close 1 (r * (2*overhead L))
      (samples P x n pre k r (SimulationSlotBytes.distribution c (hashes x) L))
      (samples P x n pre k r (SimulationSlotBytes.ideal c (hashes x))) := by
  let left := SimulationSlotBytes.distribution c (hashes x) L
  let right := SimulationSlotBytes.ideal c (hashes x)
  let test := fun bg vs => run P (hashes x) n pre k vs bg
  have swap (xs : List Slot) := MaskedView.swap (seeds n) (draws r xs) test
  apply FrameView.permute _ (swap right)
  apply Close.symm
  apply FrameView.permute _ (swap left)
  apply Close.symm
  apply GoldWriterPool.average _ _ _ (fun _ _ => List.length_map ..) (fun _ _ => List.length_map ..)
  intro bg _
  have h := BatchHybrid.hybrid (List.range r) (fun _ => left) (fun _ => right) (test bg)
    (q:=2*overhead L)
    (fun _ _ => ⟨SimulationSlotBytes.live ..,SimulationSlotBytes.ideal_live ..⟩)
    (fun _ _ _ _ _ _ _ _ => (SimulationSlotBytes.close c (hashes x) range).map _)
  rw [List.length_range] at h
  exact h

#print axioms hybrid

-- In the ideal slot population each prior determines its own law.
-- Mix the independent backgrounds at those actual multiplicities.
private def conditioned (c : Source P) (s : Space P) (x : Tape) (r : Nat)
    (pre : Program B) (k : Strategy B A) :=
  mix (draws r (SimulationSlotBytes.ideal c (hashes x))) fun vs =>
    (independently s.keys vs).map fun os =>
      observe pre k (vs.map Slot.frame) (BatchSuite.install P (hashes x) os)

private theorem backgrounds (s : Space P) (vs : List Slot) :
    0 < (independently s.keys vs).length := by
  induction vs with
  | nil => exact Nat.zero_lt_one
  | cons v vs ih =>
    rw [independently]
    apply SaltedBatch.Schedule.positive_flat
    · rw [SaltedOracle.background_length]
      exact Nat.pow_pos (Nat.two_pow_pos _)
    · simpa using ih

variable {c : Source P} {s : Space P} {a : NativeRaw.Support} {w : Nat}
    (f : BatchManifest.Profile r pre (post k)) (ok : Allocated c s a w)
    (subset : (BatchManifest.plan r pre (post k)).support ⊆ s.support)

include ok subset in
private theorem observed (x : Tape) :
    Close 1 0 (samples P x (f.Q+f.N) pre k r (SimulationSlotBytes.ideal c (hashes x)))
      (conditioned c s x r pre k) := by
  apply ProtectedCounts.uniform_mix _ _ _ _ (fun _ _ => List.length_map ..)
  · intro vs hit
    obtain ⟨len,mem⟩ := BatchPolicy.picked hit
    have valid (v) (hv : v ∈ vs) := BatchPolicy.origin (mem v hv)
    apply SimulationBatch.exact f ok subset _ (len.trans List.length_range) _
      (NativeWorld.xof x)
    · intro v hv
      obtain ⟨b,allowed,draw⟩ := valid v hv
      exact SimulationSlot.nonce draw ▸ allowed
    · intro frame present
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp present
      obtain ⟨_,_,draw⟩ := valid v hv
      exact SimulationSlot.short draw
  · intro vs _
    rw [List.length_map,List.length_map]
    exact ⟨SimulationBackground.live _,backgrounds ..⟩

-- Compare the public byte experiment to the exact policy simulator
-- on this very suite population. No policy enters either distribution.
include ok subset in
theorem close (range : L ≤ 512) :
    Close 1 (r * (2*overhead L))
      (SimulationBatchBytes.distribution c s r (f.Q+f.N) L pre k)
      (BatchPolicy.ideal c s r pre k) := by
  have finite (x : Tape) := live P x (f.Q+f.N) pre k r
    (SimulationSlotBytes.live c (hashes x) L)
  have pos := DependentMixture.positive (NativeWorld.live s.support s.blocks) (fun x _ => finite x)
  rw [← Nat.zero_add (r * _)]
  apply chain pos (SimulationBatchBytes.distribution_close c s r _ _ pre k)
  apply DependentMixture.combine
  · intro x _
    rw [List.length_map]
    exact ⟨finite x,SimulationSlot.rows_live c s x r⟩
  intro x _
  have one := hybrid c x r (f.Q+f.N) pre k range
  have two := observed f ok subset x
  have three := SimulationSlot.rows_close c s x r pre k
  have full := live P x (f.Q+f.N) pre k r (SimulationSlotBytes.ideal_live c (hashes x))
  have mid := SimulationSlot.slots_observed_live c s x r pre k
  simpa only [Nat.zero_add,Nat.add_zero] using chain full one (chain mid two three)

#print axioms close

open LinkedBatch (Link Caller View Policy Simulated Allowed strategy visible real Rejected margin)
open Distance (count)

-- Adding a simulator approximation changes the joint probability
-- of emission and rejection by at most the same event error.
private theorem event {X : Type} {xs ys : List X} {a b : Nat} (bad : X → Prop)
    (live : 0 < ys.length) (limit : 2^512 * count ys bad ≤ a * ys.length)
    (near : Close 1 b xs ys) : 2^512 * count xs bad ≤ (a+b) * xs.length := by
  have h := near bad
  rw [Nat.one_mul] at h
  apply Nat.le_of_mul_le_mul_left _ live
  calc
    _ = 2^512 * (ys.length * count xs bad) := by ac_rfl
    _ ≤ 2^512 * (xs.length * count ys bad) + b * xs.length * ys.length := h
    _ = xs.length * (2^512 * count ys bad) + b * xs.length * ys.length := by ac_rfl
    _ ≤ xs.length * (a * ys.length) + b * xs.length * ys.length :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ limit) _
    _ = _ := by rw [Nat.add_mul,Nat.mul_add]; ac_rfl

variable (c : Link) (r : Nat) (pre : Program B) (caller : Caller B A)

-- The real policies retain their original pairwise bound. Only the
-- comparison with the finite simulator incurs the field scan error.
def Bound (s : Space c.P) (sim : List (View B A)) (e extra : Nat) :=
  let k := strategy c r caller
  let showAll := visible (A:=A) (B:=B) c
  LinkedBatch.Privacy c s r pre caller e ∧
  0 < sim.length ∧ (∀ out ∈ sim, Simulated c r pre caller out) ∧
  2^512 * count sim Rejected ≤ (e+extra) * sim.length ∧
  ∀ choose : Policy B, Allowed c s r pre k choose →
    Close 1 (e+extra) ((real c s r pre k choose).map showAll) (sim.map showAll)

theorem transfer {s : Space c.P} {sim : List (View B A)} {e extra : Nat}
    (law : LinkedBatch.Privacy c s r pre caller e)
    (pos : 0 < sim.length) (seen : ∀ out ∈ sim, Simulated c r pre caller out)
    (near : Close 1 extra sim (BatchPolicy.ideal c.src.val s r pre (strategy c r caller))) :
    Bound c r pre caller s sim e extra := by
  refine ⟨law,pos,seen,event _ law.1 law.2.2.1 near,?_⟩
  intro choose allowed
  obtain ⟨_,_,old⟩ := law.2.2.2.1 choose allowed
  exact chain (by rw [List.length_map]; exact law.1) old (near.symm.map _)

theorem cost (Q N prior : Nat) :
    margin r Q N prior + r * (2*overhead 256) =
      r * (3*2^254 + (Q+2*N+prior+(r-1)+5)*2^256) := by
  rw [LinkedBatch.margin_eq,← Nat.mul_add]
  apply congrArg (r * ·)
  change _ + 2*2^256 = _
  omega

#print axioms transfer
#print axioms cost

open SimulationBatchBytes (distribution size)
variable (old : List Bytes)

-- The threshold covers all width-correct prior logs, including those
-- not realizable by a coherent suite. Actual query budgets are charged
-- only on coherent runs. The same enlarged support serves every policy.
def Guarantee (f : BatchManifest.Profile r pre (post (strategy c r caller))) (L : Nat) :=
  GoldShared.Eventually fun support horizon =>
    ∃ s : Space c.P, s.support = support ∧ s.blocks = horizon ∧
      BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
      Bound c r pre caller s
        (distribution c.src.val s r (f.Q+f.N) L pre (strategy c r caller))
        (margin r f.Q f.N old.length) (r * (2*overhead L))

theorem bounded (first : ∃ v, c.ready v)
    (f : BatchManifest.Profile r pre (post (strategy c r caller))) (range : L ≤ 512) :
    Guarantee c r pre caller old f L := by
  obtain ⟨names,width,all⟩ := LinkedBatch.bounded_allocated c r pre caller old first f
  let full := BatchManifest.plan r pre (post (strategy c r caller))
  refine ⟨names ++ full.support,width,?_⟩
  intro support horizon sub room
  obtain ⟨s,raw,blocks,alloc,logs,stable,law⟩ :=
    all (fun _ mem => sub (List.mem_append_left _ mem)) room
  have covers : full.support ⊆ s.support := by
    rw [raw]
    exact fun _ mem => sub (List.mem_append_right _ mem)
  refine ⟨s,raw,blocks,logs,stable,transfer c r pre caller law
    (SimulationBatchBytes.positive ..) (fun _ hit => ?_) ?_⟩
  · exact SimulationBatchBytes.simulated c s r L pre caller f hit
  · exact close f alloc covers range

theorem adaptive (first : ∃ v, c.ready v) :
    Guarantee c r pre caller old (BatchManifest.plan r pre (post (strategy c r caller))) 256 :=
  bounded c r pre caller old first _ (by decide)

-- At most one verification per released file. Caller reads and the
-- prelude get separate allowances. Even with a zero cap, the observer
-- may run, but no field scans or attempts are charged.
theorem audited (first : ∃ v, c.ready v) {Q N : Nat}
    (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → LinkedBatch.Calls (caller (pre.run h)) r N) :
    let total := Q + (N + r * GoldFinish.perFile 256)
    size c.P r total 256 ≤ r*491813184 + 32*total ∧
      Guarantee c r pre caller old (LinkedBatch.priced c r pre caller early later) 256 :=
  ⟨SimulationBatchBytes.allowance c.src.val.limits _ _,
    bounded c r pre caller old first _ (by decide)⟩

#print axioms bounded
#print axioms adaptive
#print axioms audited
end
end No.SimulationBatchPrivacy
