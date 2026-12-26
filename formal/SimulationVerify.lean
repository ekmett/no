import GoldFinishCost
import SimulationRelease

/- Invoke the byte reader as part of the observer. A refusal still
   runs the probe and contributes to the population denominator. -/
namespace No.SimulationVerify
open NativeCalls Encoding
open SingleRelease (Source Space Observation)
open DependentMixture (mix)
open Distance (count)
set_option exponentiation.threshold 520
variable {P : Record.Plan} {A B : Type}

private theorem member {I : Type} {is : List I} {f : I → List A} {x : A}
    (hit : x ∈ mix is f) : ∃ i ∈ is, x ∈ f i := by
  obtain ⟨i,mem,all⟩ := List.mem_flatMap.mp hit
  obtain ⟨ys,copies,inside⟩ := List.mem_flatten.mp all
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp copies
  exact ⟨_,mem,inside⟩

-- Even on a simulated branch the continuation is actually run. The
-- returned bytes pass the frame parser's size check before observation.
private theorem observed {p : ProtectedPrefix.Prefix} (d : OrdinaryPrivacy.Setup p P)
    {n : Nat} (obs : ProtectedPrivacy.Observer A n) {w : SaltedOracle.Tape}
    {x : A} (hit : x ∈ OrdinaryPrivacy.modelAt d obs w) :
    ∃ v o, (∀ b, v = some b → b.length ≤ 8*2^20) ∧ (obs v).run o = x := by
  unfold OrdinaryPrivacy.modelAt at hit
  dsimp only at hit
  split at hit
  · exact ⟨none,w.2,by simp,(List.mem_singleton.mp hit).symm⟩
  split at hit
  · exact ⟨none,w.2,by simp,(List.mem_singleton.mp hit).symm⟩
  rename_i _ h
  let ok := ProtectedSetup.accepted p h
  have selected := (SimulationBranch.branch_perm d obs w.1 w.2 ok).mem_iff.mpr hit
  obtain ⟨salt,_,elem⟩ := List.mem_flatMap.mp selected
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp elem
  rw [SimulationBranch.one_eq,SimulationBranch.disclose_eq]
  dsimp only [SaltedBatch.Schedule.simulator]
  rw [ProtectedPrivacy.requests,FramedReads.wrap_run]
  refine ⟨_,_,?_,rfl⟩
  intro b hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,parsed⟩ := ProtectedWeights.revealed _ _ _ _ _ _ hb
  exact (GoldProtocol.canonical parsed).2.1

variable (c : Source P) (before : Program B)
  (probe : List Entry × B → RawPrivacy.Observer A)

def check : Option Bytes → Program Bool
  | none => .done false
  | some b => GoldFinish.verify c.fuel .padded P c.text b

-- Keep the result of the adaptive probe, all of its queries and the
-- reader's verdict. Only emitted files trigger verification and audit.
def after (first : List Entry × B) (file : Option Bytes) : Program (A × Bool) := do
  let x ← probe first file
  let ok ← check c file
  return (x,ok)

theorem verdict {h : NativeFri.Suite} (law : NativeJoint.Xof h)
    (first : List Entry × B) (v : Option Bytes) :
    (after c probe first v).value h =
      ((probe first v).value h,(v.map (GoldCRTReader.verify h c.fuel .padded c.text)).getD false) := by
  rw [after,Program.value_bind,Program.value_bind]
  change (_, (check c v).value h) = _
  cases v with
  | none => rfl
  | some b =>
    simp only [check,Option.map_some,Option.getD_some,GoldCRTReader.raw .padded (.inl rfl)]
    exact congrArg (Prod.mk _) (GoldFinish.verdict law c.fuel .padded P c.text b)

variable {Q N : Nat}

theorem budget {first : List Entry × B} {v : Option Bytes}
    (bound : NativeIdeal.Budget (probe first v) N) :
    NativeIdeal.Budget (after c probe first v) (N + GoldFinish.perFile c.fuel) := by
  intro h law
  rw [after,Program.run_bind,List.length_append]
  apply Nat.add_le_add (bound h law)
  rw [Program.run_bind,List.length_append]
  cases v with
  | none => exact Nat.zero_le _
  | some b => exact GoldFinish.verify_budget c.parsed c.fuel .padded b h law

-- Only reachable prior logs and files within the reader limit need a
-- query allowance. The probe may branch on any part of either input.
def ProbeBudget (n : Nat) :=
  ∀ h, NativeJoint.Xof h → ∀ v : Option Bytes, (∀ b, v = some b → b.length ≤ 8*2^20) →
    NativeIdeal.Budget (probe (before.run h) v) n

-- RawManifest.plan supplies both allowances when no tighter analysis
-- of the two programs is available.
theorem budgets (f : RawManifest.Profile before probe) :
    NativeIdeal.Budget before f.Q ∧ ProbeBudget before probe f.N :=
  ⟨fun h law => (f.before.2 h law).1,
   fun h law v short h' law' => ((f.after h law v short).2 h' law').1⟩

noncomputable def profile (prior : NativeIdeal.Budget before Q)
    (later : ProbeBudget before probe N) :
    RawManifest.Profile before (after c probe) :=
  let f := RawManifest.plan before (after c probe)
  ⟨f.support,Q,f.W,N + GoldFinish.perFile c.fuel,
    ⟨f.before.1,fun h law => ⟨prior h law,(f.before.2 h law).2⟩⟩,
    fun h law v short =>
      let fit := f.after h law v short
      ⟨fit.1,fun h' law' => ⟨budget c probe (later h law v short) h' law',(fit.2 h' law').2⟩⟩⟩

abbrev View (B A : Type) := Observation B (A × Bool)

def emitted (x : View B A) := x.2.1.isSome
def accepted (x : View B A) := x.2.2.2.2
def rejected (x : View B A) := emitted x = true ∧ accepted x = false

variable (s : Space P) (history : List Bytes)

-- The verifier in the simulation runs on the simulated continuation's
-- installed streams. Its entire log and its decision come from one run.
theorem simulated (f : RawManifest.Profile before (after c probe)) {x : View B A}
    (hit : x ∈ SimulationRelease.ideal f.N before (after c probe) c s) :
    ∃ h, NativeJoint.Xof h ∧ x.2.2 = (after c probe x.1 x.2.1).run h ∧
      accepted x = (x.2.1.map (GoldCRTReader.verify h c.fuel .padded c.text)).getD false := by
  have pool := (SimulationRelease.ideal_perm f.N before (after c probe) c s).mem_iff.mp hit
  obtain ⟨i,_,fiber⟩ := member pool
  obtain ⟨result,inside,rfl⟩ := List.mem_map.mp fiber
  let d := c.setup i
  let first := before.run (NativeWorld.hashes i.1)
  let obs := after c probe first
  obtain ⟨w,_,model⟩ := member inside
  obtain ⟨v,o,short,eq⟩ := observed d (RawPrivacy.compile (c.start i) P obs f.N) model
  rw [RawPrivacy.compiled _ _ _ _ d.xof (f.bounded (NativeWorld.xof i.1) _ _ d.xof) short] at eq
  subst result
  let h := (ProtectedOracle.Instance.install (c.start i) P o).hash
  have law : NativeJoint.Xof h := ProtectedOverlay.xof _ _ _ _ _ d.xof
  exact ⟨h,law,rfl,congrArg Prod.snd (verdict c probe law first v)⟩

theorem honest (r : OrdinaryPrivacy.RecordInput P) {x : View B A}
    (hit : x ∈ SingleRelease.real c s before (after c probe) r) :
    accepted x = emitted x := by
  obtain ⟨i,hi,fiber⟩ := member hit
  obtain ⟨t,ht,coins⟩ := List.mem_flatMap.mp fiber
  obtain ⟨u,hu,worlds⟩ := List.mem_flatMap.mp coins
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp worlds
  let h := (ProtectedOracle.Instance.install (c.start i) P w.2).hash
  let v := (OrdinaryPrivacy.prior (c.setup i) r t u).ordinary w.2
  have passed := SingleRelease.verified c s (pre:=before) [] r i hi t ht u hu w hw
  change ((after c probe (before.run h) v).value h).2 = v.isSome
  rw [verdict c probe passed.1]
  cases out : v with
  | none => rfl
  | some b => exact passed.2.1 b out

-- Apply both directions of the distance estimate to the same pair
-- of populations. No conditioning on successful issuance is used.
theorem events {real ideal : List (View B A)} {err : Nat}
    (pos : 0 < real.length) (agree : ∀ x ∈ real, accepted x = emitted x)
    (near : LateMask.Close 1 err real ideal) :
    2^512 * count ideal rejected ≤ err * ideal.length ∧
    LateMask.Close 1 err (real.map emitted) (ideal.map accepted) := by
  have none : count real rejected = 0 := Distance.count_zero fun x hit bad => by
    have same := agree x hit
    exact Bool.noConfusion (bad.2.symm.trans (same.trans bad.1))
  have bound := near.symm rejected
  rw [none,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.one_mul,
    Nat.mul_comm real.length,Nat.mul_assoc] at bound
  constructor
  · exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using bound) pos
  · rw [← List.map_congr_left agree]
    exact near.map accepted

/-- The observer makes at most Q requests before release and N additional
    requests after seeing the public transcript and optional file. The
    verifier and its audit receive their own per-file allowance. For any
    checked assignment, the chance of both simulated emission and
    rejection is at most the distance bound. The same bound compares
    acceptance to honest issuance, including refusal in both populations. -/
theorem complete (prior : NativeIdeal.Budget before Q) (later : ProbeBudget before probe N) :
    let f := profile c before probe prior later
    let cost := 3*2^254 + 2^256*(N + GoldFinish.perFile c.fuel) + 2^256*(Q + history.length)
    ∃ L s, SingleRelease.Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      SingleRelease.Stable c s before (after c probe) ∧
      let sim := SimulationRelease.ideal f.N before (after c probe) c s
      ∀ xs, Record.check P xs = true → ∃ r : OrdinaryPrivacy.RecordInput P,
        let issued := SingleRelease.real c s before (after c probe) r
        SingleRelease.Original r xs ∧ 0 < issued.length ∧ 0 < sim.length ∧
        LateMask.Close 1 cost issued sim ∧
        2^512 * count sim rejected ≤ cost * sim.length ∧
        LateMask.Close 1 cost (issued.map emitted) (sim.map accepted) := by
  intro f cost
  obtain ⟨L,t,alloc,_,stable,law⟩ := SimulationRelease.complete c history f
  refine ⟨L,t,alloc,stable,?_⟩
  intro sim xs checked
  obtain ⟨r,original,_,pos,live,near⟩ := law xs checked
  exact ⟨r,original,pos,live,near,events pos (fun _ hit => honest c before probe t r hit) near⟩

#print axioms verdict
#print axioms budget
#print axioms simulated
#print axioms honest
#print axioms events
#print axioms complete
end No.SimulationVerify
