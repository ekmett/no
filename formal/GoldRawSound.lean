import GoldPosition
import GoldFinish
import GoldFinalLog

/- End-to-end ideal soundness for raw byte observers. All verifier
   calls are appended to the observer's actual call trace. No role
   assignment, root declaration or coverage is an observer input. -/
namespace No.GoldRawSound
open GoldLink GoldFreeze GoldPosition
open NativeWorld (Tape hashes pool xof)
open GoldFinish (Observer compile)
open Encoding (Bytes)
open MerklePrefix (Event)
open GoldProtocol (Mode)

variable {P : Record.Plan} {m : Mode} {source : String} {proof : Bytes}
  {obs : Observer} {fuel Q G : Nat} {ω : Tape} {v : View}

private theorem actual (read : General (hashes ω) fuel m source proof v)
    {b : Bytes} {d : MerklePrefix.Pin}
    (hit : Event.digest b d ∈ GoldRelease.traffic (NativeJoint.proper xof ω) m v) :
    d = NativeJoint.digest xof b ω := by
  let proper := NativeJoint.proper xof ω
  rcases List.mem_append.mp hit with late | early
  · cases m with
    | plain =>
      rcases List.mem_append.mp late with root | seen
      · obtain ⟨_,_,bad⟩ := List.mem_map.mp root; contradiction
      · obtain ⟨_,eq⟩ := GoldLate.digests_raw proper _ _ _ seen
        cases eq
        rfl
    | padded =>
      rcases List.mem_append.mp late with root | seen
      · obtain ⟨_,_,bad⟩ := List.mem_map.mp root; contradiction
      · obtain ⟨_,eq⟩ := GoldRotatedLate.digests_raw proper _ _ _ _ seen
        cases eq
        rfl
  · rcases List.mem_append.mp early with root | seen
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp root; contradiction
    obtain ⟨_,eq⟩ := GoldTableHistory.emitted read.2.2.2.2 _ seen
    cases eq
    have len : ((hashes ω).b3 b 32).length = 32 := (xof ω).size .blake _ _
    simp [NativeMerkle.pin,len,NativeJoint.digest,NativeMerkle.digest]

theorem traffic_of_calls (parsed : TextRecord.decodePlan source = some P)
    (read : General (hashes ω) fuel m source proof v) {es : List NativeCalls.Entry}
    (completed : GoldRaw.Wrappers m P source ω v es ∧
      (∀ id ∈ GoldZero.requests parsed read, ∃ k ∈ GoldTyped.inputs id, GoldRaw.Asked es k) ∧
      (∀ b d, Event.digest b d ∈ GoldRelease.traffic (NativeJoint.proper xof ω) m v →
        GoldRaw.Asked es (.blake,b))) :
    GoldRelease.traffic (NativeJoint.proper xof ω) m v ⊆ GoldRawWindows.history ω es := by
  intro e hit
  cases e with
  | digest b d =>
    rw [actual read hit]
    exact GoldRawWindows.digest (completed.2.2 b d hit)
  | declare d =>
    obtain ⟨b,asked,window⟩ := GoldDeclarations.declarations ω parsed read completed.1 completed.2.1 hit
    exact GoldRawWindows.declared asked window

theorem traffic (parsed : TextRecord.decodePlan source = some P) (obs : Observer) (ω : Tape)
    (proof : Bytes) (sent : proof ∈ obs.value (hashes ω)) (v : View)
    (read : Decoded (hashes ω) fuel m source proof v) :
    GoldRelease.traffic (NativeJoint.proper xof ω) m v ⊆
      full (compile fuel m P source obs) ω :=
  traffic_of_calls parsed read.general (GoldFinish.completed parsed obs ω sent read)

def FalseAccept (parsed : TextRecord.decodePlan source = some P) (m : Mode)
    (fuel : Nat) (obs : Observer) (ω : Tape) :=
  let files := obs.value (hashes ω)
  let tree := full (compile fuel m P source obs) ω
  ∃ b ∈ files, GoldVerifier.verify (hashes ω) fuel m source b = true ∧
    ¬Meaning (hashes ω) fuel source b tree (GoldFinalLog.log parsed m fuel ω files tree)

theorem failure (parsed : TextRecord.decodePlan source = some P)
    (budget : NativeIdeal.Budget (compile fuel m P source obs) Q)
    (bad : FalseAccept parsed m fuel obs ω) :
    let prog := compile fuel m P source obs
    ¬MerklePrefix.Safe (full prog ω) ∨ SomeRisk prog parsed fuel m Q ω := by
  intro prog
  apply Classical.byContradiction
  intro neg
  have safe : MerklePrefix.Safe (full prog ω) :=
    Classical.byContradiction fun h => neg (.inl h)
  have none : ¬SomeRisk prog parsed fuel m Q ω := fun h => neg (.inr h)
  obtain ⟨b,sent,pass,wrong⟩ := bad
  apply wrong
  apply GoldFinalLog.sound parsed safe (traffic parsed obs ω) _ sent pass
  intro file submitted v read id requested a present hit
  obtain ⟨wrappers,called,_⟩ := GoldFinish.completed parsed obs ω submitted read
  exact clean budget safe none read.general wrappers requested (called _ requested) ⟨a,present,hit⟩

noncomputable def world (prog : Observer) (fuel : Nat) :=
  let plan := NativeManifest.plan prog
  pool plan.support (max (max 256 fuel) plan.blocks)

theorem live (prog : Observer) (fuel : Nat) : 0 < (world prog fuel).length :=
  NativeWorld.live ..

def Bound (parsed : TextRecord.decodePlan source = some P)
    (m : Mode) (fuel : Nat) (obs : Observer) (Q G : Nat) :=
  let p := params m P
  let tapes := world (compile fuel m P source obs) fuel
  2^256 * p.den * Distance.count tapes (FalseAccept parsed m fuel obs) ≤
    (p.den * (Q*G + 3*(Q*(Q-1)/2)) + 2^256 * (Q * GoldCharge.rate p)) * tapes.length

-- Both verification formats reduce their file event to exactly the
-- same two exceptional cases on the completed byte program.
theorem account_on {support : NativeRaw.Support} {horizon : Nat}
    (parsed : TextRecord.decodePlan source = some P)
    (m : Mode) (fuel : Nat) (prog : Observer) (bad : Tape → Prop)
    (sub : (NativeManifest.plan prog).support ⊆ support)
    (room : 256 ≤ horizon) (fit : fuel ≤ horizon)
    (budget : NativeIdeal.Budget prog Q)
    (spent : ∀ ω ∈ pool support horizon, GoldRawWindows.charge (prog.run (hashes ω)).1 ≤ G)
    (failure : ∀ ω, bad ω → ¬MerklePrefix.Safe (full prog ω) ∨ SomeRisk prog parsed fuel m Q ω) :
    let p := params m P
    let tapes := pool support horizon
    2^256 * p.den * Distance.count tapes bad ≤
      (p.den * (Q*G + 3*(Q*(Q-1)/2)) + 2^256 * (Q * GoldCharge.rate p)) * tapes.length := by
  let plan := NativeManifest.plan prog
  let tapes := pool support horizon
  have merkle := GoldRawWindows.budget prog (support:=support) room
    (fun ω _ e hit => sub (((plan.covered.2 _ (xof ω)).2 e hit).1)) budget spent
  have groups := GoldPosition.total prog parsed m Q fit room
    (NativeManifest.extend plan.covered.1 sub)
  have cover := Distance.union tapes (P:=fun ω => ¬MerklePrefix.Safe (full prog ω))
    (Q:=SomeRisk prog parsed fuel m Q)
  intro p population
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Distance.mono (fun ω _ => failure ω)) cover))
  rw [Nat.mul_add,Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_comm (2^256),Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ merkle
  · rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ groups

theorem account (parsed : TextRecord.decodePlan source = some P)
    (m : Mode) (fuel : Nat) (prog : Observer) (bad : Tape → Prop)
    (budget : NativeIdeal.Budget prog Q)
    (spent : ∀ ω ∈ world prog fuel, GoldRawWindows.charge (prog.run (hashes ω)).1 ≤ G)
    (failure : ∀ ω, bad ω → ¬MerklePrefix.Safe (full prog ω) ∨ SomeRisk prog parsed fuel m Q ω) :
    let p := params m P
    let tapes := world prog fuel
    2^256 * p.den * Distance.count tapes bad ≤
      (p.den * (Q*G + 3*(Q*(Q-1)/2)) + 2^256 * (Q * GoldCharge.rate p)) * tapes.length := by
  exact account_on parsed m fuel prog bad (List.Subset.refl _)
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)) budget spent failure

-- Q counts all calls, G counts 32-byte windows on BLAKE3 inputs.
-- Repetition is allowed. The monitor pays for a group only once.
theorem sound (parsed : TextRecord.decodePlan source = some P)
    (budget : NativeIdeal.Budget (compile fuel m P source obs) Q)
    (spent : ∀ ω ∈ world (compile fuel m P source obs) fuel,
      GoldRawWindows.charge ((compile fuel m P source obs).run (hashes ω)).1 ≤ G) :
    Bound parsed m fuel obs Q G :=
  account parsed m fuel _ _ budget spent (fun _ => failure parsed budget)

#print axioms traffic_of_calls
#print axioms account_on
#print axioms account
#print axioms traffic
#print axioms failure
#print axioms live
#print axioms sound
end No.GoldRawSound
