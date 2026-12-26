import GoldRawRate
import GoldCRTFinish
import GoldCRTFinalLog

/- Plain CRT under arbitrary adaptive byte observations. The record
   is shared by all members of each accepted stream. Distinct moduli
   discharge arithmetic projection deterministically. All challenge
   and digest costs are counted on the single completed program. -/
namespace No.GoldCRTRaw
open GoldCRTFinish (compile)
open GoldFinish (Observer)
open GoldLink (params)
open GoldFreeze (full)
open GoldPosition (SomeRisk clean)
open GoldRawSound (world)
open GoldRawRate (error maxWindows windows)
open NativeWorld (Tape hashes)
open Encoding (Bytes)
variable {P : Record.Plan} {source : String} {fuel Q G : Nat} {obs : Observer} {ω : Tape}

def FalseAccept (P : Record.Plan) (source : String) (fuel : Nat) (obs : Observer) (ω : Tape) :=
  let tree := full (compile fuel P source obs) ω
  ∃ b ∈ obs.value (hashes ω), ∃ root,
    GoldCRTReader.readChecked (hashes ω) fuel source b = some root ∧
    ¬GoldCRTPlain.Meaning P tree root

theorem failure (parsed : TextRecord.decodePlan source = some P)
    (budget : NativeIdeal.Budget (compile fuel P source obs) Q)
    (bad : FalseAccept P source fuel obs ω) :
    let prog := compile fuel P source obs
    ¬MerklePrefix.Safe (full prog ω) ∨ SomeRisk prog parsed fuel .plain Q ω := by
  intro prog
  apply Classical.byContradiction
  intro neg
  have safe : MerklePrefix.Safe (full prog ω) :=
    Classical.byContradiction fun h => neg (.inl h)
  have none : ¬SomeRisk prog parsed fuel .plain Q ω := fun h => neg (.inr h)
  obtain ⟨b,sent,root,pass,wrong⟩ := bad
  apply wrong
  apply GoldCRTFinalLog.sound parsed safe _ _ sent pass
  · intro stream submitted e hit
    exact GoldRawSound.traffic_of_calls parsed (GoldCRTTyped.member parsed hit).general
      (GoldCRTFinish.completed parsed obs ω submitted hit)
  · intro stream submitted e hit member id requested a present exceptional
    obtain ⟨wrappers,called,_⟩ := GoldCRTFinish.completed parsed obs ω submitted hit
    exact clean budget safe none member.general wrappers requested (called _ requested)
      ⟨a,present,exceptional⟩

-- The cap affects the number of verifier calls in Q, with no
-- separate term for the probability of selecting a bad prime.
theorem sound (parsed : TextRecord.decodePlan source = some P)
    (budget : NativeIdeal.Budget (compile fuel P source obs) Q)
    (spent : ∀ ω ∈ world (compile fuel P source obs) fuel,
      GoldRawWindows.charge ((compile fuel P source obs).run (hashes ω)).1 ≤ G) :
    let tapes := world (compile fuel P source obs) fuel
    2^256 * Distance.count tapes (FalseAccept P source fuel obs) ≤ error Q G * tapes.length := by
  intro tapes
  by_cases yes : ∃ ω ∈ tapes, FalseAccept P source fuel obs ω
  · obtain ⟨ω,_,b,_,root,pass,_⟩ := yes
    obtain ⟨_,es,size,batch⟩ := GoldCRTReader.exact_count parsed pass
    obtain ⟨entry,hit⟩ := es.exists_mem_of_ne_nil
      (fun nil => Nat.succ_ne_zero _ (size.symm.trans (by rw [nil]; rfl)))
    have read := (batch.checked entry hit).1.general
    obtain ⟨_,_,_,fit,enough⟩ := GoldLink.facts parsed read
    have pos : 0 < (params .plain P).den :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos enough (by exact (by decide : 0 < GoldRate.N)))
    exact GoldRawRate.scale_rate pos
      (GoldRawRate.step (GoldRawRate.late_size parsed read)
        (Nat.pow_le_pow_right (by decide) fit) rfl (by simp))
      (GoldRawSound.account parsed .plain fuel _ _ budget spent (fun _ => failure parsed budget))
  rw [Distance.count_zero (fun ω mem h => yes ⟨ω,mem,h⟩),Nat.mul_zero]
  exact Nat.zero_le _

theorem every_observer (parsed : TextRecord.decodePlan source = some P)
    (fuel : Nat) (obs : Observer) :
    let prog := compile fuel P source obs
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog fuel
    0 < tapes.length ∧
    2^256 * Distance.count tapes (FalseAccept P source fuel obs) ≤
      error q (q*maxWindows prog) * tapes.length :=
  ⟨GoldRawSound.live ..,
    sound parsed (NativeIdeal.automatic _) (fun ω _ => windows _ (NativeIdeal.automatic _) ω)⟩

theorem verified (parsed : TextRecord.decodePlan source = some P)
    (wide : 0 < GoldTrial.cap P)
    (budget : NativeIdeal.Budget (compile fuel P source obs) Q)
    (spent : ∀ ω ∈ world (compile fuel P source obs) fuel,
      GoldRawWindows.charge ((compile fuel P source obs).run (hashes ω)).1 ≤ G) :
    let prog := compile fuel P source obs
    let tapes := world prog fuel
    2^256 * Distance.count tapes (fun ω =>
      ∃ b ∈ obs.value (hashes ω), GoldCRTReader.verify (hashes ω) fuel .plain source b = true ∧
        ¬∃ root, GoldCRTReader.readChecked (hashes ω) fuel source b = some root ∧
          GoldCRTPlain.Meaning P (full prog ω) root) ≤ error Q G * tapes.length := by
  apply Nat.le_trans _ (sound parsed budget spent)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨b,sent,bad⟩
  exact ⟨b,sent,(GoldCRTFiles.false_iff parsed wide _).mpr bad⟩

theorem unsatisfiable (parsed : TextRecord.decodePlan source = some P)
    (wide : 0 < GoldTrial.cap P)
    (impossible : ¬ ∃ inputs, Record.check P inputs = true)
    (budget : NativeIdeal.Budget (compile fuel P source obs) Q)
    (spent : ∀ ω ∈ world (compile fuel P source obs) fuel,
      GoldRawWindows.charge ((compile fuel P source obs).run (hashes ω)).1 ≤ G) :
    let tapes := world (compile fuel P source obs) fuel
    2^256 * Distance.count tapes (fun ω => ∃ b ∈ obs.value (hashes ω),
      GoldCRTReader.verify (hashes ω) fuel .plain source b = true) ≤ error Q G * tapes.length := by
  apply Nat.le_trans _ (verified parsed wide budget spent)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨b,sent,pass⟩
  refine ⟨b,sent,pass,?_⟩
  rintro ⟨_,_,meaning⟩
  exact impossible (GoldCRTFinalLog.assignment meaning)

#print axioms failure
#print axioms sound
#print axioms every_observer
#print axioms verified
#print axioms unsatisfiable
end No.GoldCRTRaw
