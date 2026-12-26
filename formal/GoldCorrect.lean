import GoldCRTRaw
import GoldFinalLog
import GoldCRTTyped

/- A public plan with no satisfying assignment. Count the event that
   the actual single-file or batch reader accepts any submitted bytes.
   The programs run against the finite ideal streams of NativeWorld. -/
namespace No.GoldCorrect
open GoldProtocol (Mode)
open NativeWorld (Tape hashes pool)
open GoldTyped (Plan rules offers registry)
open GoldPolicy (Ready script)
open LinkedRetry (Stage)

variable {P : Record.Plan} {source : String} {fuel horizon D R : Nat}
    {support : NativeRaw.Support} {m : Mode} {z : List Stage}

-- Registration is required only for the reader selected by the plan.
-- Single packets need it on safe histories only. For a batch the
-- projection cap is discharged by the distinct primes, so the journal
-- charges the two proofs for each member and no candidate requests.
def Registered (parsed : TextRecord.decodePlan source = some P)
    (fuel : Nat) (z : List Stage) (ω : Tape) {m : Mode} (cmd : Plan m P) : Prop :=
  if GoldTrial.cap P = 0 then
    MerklePrefix.Safe (GoldRegistry.events (registry m P) ω (script (rules m P) cmd z) []) →
      GoldZero.Registered parsed cmd fuel z ω
  else
    match m, cmd with
    | .plain, c => GoldCRTTyped.Registered parsed c fuel z ω
    | .padded, _ => True

theorem unsupported (parsed : TextRecord.decodePlan source = some P)
    (bad : Compare.supported P = false) (m : Mode) (hash : NativeFri.Suite)
    (fuel : Nat) (file : Encoding.Bytes) :
    GoldCRTReader.verify hash fuel m source file = false := by
  simp [GoldCRTReader.verify,GoldCRTReader.prepare,parsed,bad,guard]
  rfl

theorem padded_refuses (parsed : TextRecord.decodePlan source = some P)
    (positive : 0 < GoldTrial.cap P) (hash : NativeFri.Suite) (fuel : Nat) (file : Encoding.Bytes) :
    GoldCRTReader.verify hash fuel .padded source file = false := by
  unfold GoldCRTReader.verify
  split
  · rfl
  next p c ok =>
    obtain ⟨same,rfl,mode⟩ := GoldCRTReader.prepared ok
    cases Option.some.inj (same.symm.trans parsed)
    exact False.elim ((Nat.ne_of_gt positive) (mode.resolve_left (by decide)))

private theorem zero_cost (zero : GoldTrial.cap P = 0) (m : Mode) (z : List Stage) :
    LinkedRetry.total (GoldLink.params m P) z = GoldCRT.cost (GoldLink.params m P) z := by
  rw [LinkedRetry.total_eq]
  have free : LinkedRetry.price (GoldLink.params m P) .candidate = 0 := by
    rw [LinkedRetry.price, show (GoldLink.params m P).cap = 0 from zero, Nat.mul_zero]
  rw [free,Nat.mul_zero,Nat.zero_add]
  rfl

-- Once comparison lowering fits, the displayed denominator is positive
-- for either geometry. NativeWorld.size gives the positive population.
theorem denominator (m : Mode)
    (supported : Compare.supported P = true) :
    0 < (GoldLink.params m P).den := by
  have bound : (Compare.compile P).gates.length ≤ 16384 := by
    simp only [Compare.supported,Bool.and_eq_true,decide_eq_true_eq] at supported
    exact supported.1.2
  have active : GoldRequest.active P ≤ 16384 := by
    have order := (AffinePartition.active_order (Compare.compile P) (CompareWidths.profile P).allow).1
    exact Nat.le_trans order.length_le (Nat.le_trans (List.length_filterMap_le ..) bound)
  apply Nat.mul_pos (by decide)
  apply Nat.mul_pos _ (by decide : 0 < GoldRate.N)
  cases m with
  | plain =>
    have up := (FriSize.padded_to (k:=14) (by decide) _ active).2
    change 0 < LinkedTrial.outsideSize (NativeProjection.size (GoldRequest.active P)) 5
    unfold LinkedTrial.outsideSize
    omega
  | padded =>
    have up := (FriSize.padded_to (k:=15) (by decide) (GoldRequest.active P + 2049) (by omega)).2
    change 0 < LinkedTrial.outsideSize (GoldTrial.rows P (GoldRequest.spares P)) 9
    rw [GoldRotation.row_count]
    unfold LinkedTrial.outsideSize GoldRotation.used
    omega

/-- Fix a public plan and mode. Against an unsatisfiable plan, bound any
    accepting file in the script's entire submission list. D bounds fresh
    digests, R bounds root declarations and z budgets the typed requests.
    Neither cap-zero selection nor the distinct-prime test charges for a
    fortunate choice of characteristic. -/
theorem sound (parsed : TextRecord.decodePlan source = some P)
    (unsat : ∀ xs, Record.check P xs = false) (cmd : Plan m P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (ready : ∀ ω ∈ pool support horizon, Ready (rules m P) fuel support ω cmd [] [] D R z)
    (batch : m = .plain → 0 < GoldTrial.cap P → Stage.candidate ∉ z)
    (sent : ∀ ω ∈ pool support horizon, Registered parsed fuel z ω cmd) :
    let p := GoldLink.params m P
    let tapes := pool support horizon
    let accepted := fun ω => ∃ file ∈ offers ω cmd,
      GoldCRTReader.verify (hashes ω) fuel m source file = true
    2^256 * p.den * Distance.count tapes accepted ≤
      (p.den * (D*R + 3*(D*(D-1)/2)) +
       2^256 * (z.count .outside * LinkedRetry.price p .outside +
         LinkedRetry.sideCost p z .late + LinkedRetry.sideCost p z .early)) * tapes.length := by
  by_cases zero : GoldTrial.cap P = 0
  · have bound := GoldZero.sound parsed fit room ready
      (fun ω mem => by simpa only [Registered,if_pos zero] using sent ω mem)
    dsimp only [GoldFiles.Bound] at bound
    rw [zero_cost zero] at bound
    apply Nat.le_trans _ bound
    apply Nat.mul_le_mul_left
    apply Distance.mono
    rintro ω _ ⟨file,offered,hit⟩
    rw [GoldCRTReader.raw m (.inr (by
      intro p same
      cases Option.some.inj (same.symm.trans parsed)
      exact zero))] at hit
    refine ⟨file,offered,hit,?_⟩
    intro meaning
    obtain ⟨_,yes⟩ := GoldFinalLog.assignment meaning
    rw [unsat] at yes
    contradiction
  have positive := Nat.pos_of_ne_zero zero
  cases m with
  | padded =>
    dsimp only
    rw [Distance.count_zero, Nat.mul_zero]
    · exact Nat.zero_le _
    rintro ω _ ⟨file,_,hit⟩
    rw [padded_refuses parsed positive] at hit
    contradiction
  | plain =>
    have bound := GoldCRTTyped.sound parsed fit room (batch rfl positive) ready
      (fun ω mem => by simpa only [Registered,if_neg zero] using sent ω mem)
    apply Nat.le_trans _ bound
    apply Nat.mul_le_mul_left
    apply Distance.mono
    rintro ω _ ⟨file,offered,hit⟩
    rw [GoldCRTReader.positive parsed positive] at hit
    obtain ⟨key,checked⟩ := Option.isSome_iff_exists.mp hit
    refine ⟨file,offered,key,checked,?_⟩
    rintro ⟨_,_,_,_,_,yes,_⟩
    rw [unsat] at yes
    contradiction

open GoldFinish (Observer)
open GoldRawRate (error windows maxWindows)
open GoldRawSound (world)

variable {obs : Observer} {Q G : Nat}

-- The monitor executes verification on every offered file. Use the
-- batch route only for positive-cap plain streams. Padded verification
-- refuses a positive cap at the single-packet gate.
def completed (P : Record.Plan) (m : Mode) (fuel : Nat) (source : String) (obs : Observer) :=
  if m = .padded ∨ GoldTrial.cap P = 0 then GoldFinish.compile fuel m P source obs
  else GoldCRTFinish.compile fuel P source obs

def Accepts (source : String) (m : Mode) (fuel : Nat) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), GoldCRTReader.verify (hashes ω) fuel m source b = true

private theorem failure (parsed : TextRecord.decodePlan source = some P)
    (unsat : ∀ xs, Record.check P xs = false)
    (budget : NativeIdeal.Budget (completed P m fuel source obs) Q)
    {ω : Tape} (bad : Accepts source m fuel obs ω) :
    let prog := completed P m fuel source obs
    (∃ b v, GoldLink.General (hashes ω) fuel m source b v) ∧
      (¬MerklePrefix.Safe (GoldFreeze.full prog ω) ∨ GoldPosition.SomeRisk prog parsed fuel m Q ω) := by
  have none : ¬∃ xs, Record.check P xs = true := by simp [unsat]
  obtain ⟨b,sent,pass⟩ := bad
  unfold completed at *
  split
  · rename_i one
    rw [if_pos one] at budget
    have single : m = .padded ∨ ∀ p, TextRecord.decodePlan source = some p →
        GoldTrial.cap p = 0 := one.imp_right fun zero p same =>
      (Option.some.inj (parsed.symm.trans same)) ▸ zero
    rw [GoldCRTReader.raw m single] at pass
    obtain ⟨v,read⟩ := GoldLink.decoded pass
    exact ⟨⟨b,v,read.general⟩,GoldRawSound.failure parsed budget
      ⟨b,sent,pass,fun ok => none (GoldFinalLog.assignment ok)⟩⟩
  · rename_i wide
    rw [if_neg wide] at budget
    obtain rfl : m = .plain := by cases m <;> simp_all
    rw [GoldCRTReader.positive parsed (Nat.pos_of_ne_zero (fun z => wide (.inr z)))] at pass
    obtain ⟨root,checked⟩ := Option.isSome_iff_exists.mp pass
    obtain ⟨_,es,size,batch⟩ := GoldCRTReader.exact_count parsed checked
    obtain ⟨entry,hit⟩ := es.exists_mem_of_ne_nil
      (fun nil => Nat.succ_ne_zero _ (size.symm.trans (by rw [nil]; rfl)))
    exact ⟨⟨_,_,(batch.checked entry hit).1.general⟩,
      GoldCRTRaw.failure parsed budget
        ⟨b,sent,root,checked,fun ok => none (GoldCRTFinalLog.assignment ok)⟩⟩

/-- The byte observer may share the table with other programs.
    Additional streams or blocks need no change to the call budget. -/
theorem raw_on (parsed : TextRecord.decodePlan source = some P)
    (unsat : ∀ xs, Record.check P xs = false)
    (sub : (NativeManifest.plan (completed P m fuel source obs)).support ⊆ support)
    (room : 256 ≤ horizon) (fit : fuel ≤ horizon)
    (budget : NativeIdeal.Budget (completed P m fuel source obs) Q)
    (spent : ∀ ω ∈ pool support horizon,
      GoldRawWindows.charge ((completed P m fuel source obs).run (hashes ω)).1 ≤ G) :
    let tapes := pool support horizon
    2^256 * Distance.count tapes (Accepts source m fuel obs) ≤
      error Q G * tapes.length := by
  intro tapes
  by_cases yes : ∃ ω ∈ tapes, Accepts source m fuel obs ω
  · obtain ⟨ω,_,bad⟩ := yes
    obtain ⟨_,_,read⟩ := (failure parsed unsat budget bad).1
    obtain ⟨_,_,_,early,enough⟩ := GoldLink.facts parsed read
    have pos : 0 < (GoldLink.params m P).den :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos enough (by exact (by decide : 0 < GoldRate.N)))
    exact GoldRawRate.scale_rate pos
      (GoldRawRate.step (GoldRawRate.late_size parsed read)
        (Nat.pow_le_pow_right (by decide) early) rfl (by cases m <;> simp))
      (GoldRawSound.account_on parsed m fuel _ _ sub room fit budget spent
        (fun _ hit => (failure parsed unsat budget hit).2))
  rw [Distance.count_zero (fun ω mem h => yes ⟨ω,mem,h⟩),Nat.mul_zero]
  exact Nat.zero_le _

/-- Raw ideal byte observers. Q counts all calls, including verifier
    and audit reads, G the total number of 32-byte windows on BLAKE3
    inputs. Neither choices of primes nor typed schedules are premises. -/
theorem raw (parsed : TextRecord.decodePlan source = some P)
    (unsat : ∀ xs, Record.check P xs = false)
    (budget : NativeIdeal.Budget (completed P m fuel source obs) Q)
    (spent : ∀ ω ∈ world (completed P m fuel source obs) fuel,
      GoldRawWindows.charge ((completed P m fuel source obs).run (hashes ω)).1 ≤ G) :
    let tapes := world (completed P m fuel source obs) fuel
    2^256 * Distance.count tapes (Accepts source m fuel obs) ≤
      (Q*G + 3*(Q*(Q-1)/2) + Q*2^122) * tapes.length := by
  exact raw_on parsed unsat (List.Subset.refl _)
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)) budget spent

/-- Automatic finite budgets for every fixed observer. -/
theorem every_observer (parsed : TextRecord.decodePlan source = some P)
    (unsat : ∀ xs, Record.check P xs = false) (m : Mode) (fuel : Nat) (obs : Observer) :
    let prog := completed P m fuel source obs
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog fuel
    0 < tapes.length ∧
    2^256 * Distance.count tapes (Accepts source m fuel obs) ≤
      error q (q*maxWindows prog) * tapes.length :=
  ⟨GoldRawSound.live ..,raw parsed unsat (NativeIdeal.automatic _)
    (fun ω _ => windows _ (NativeIdeal.automatic _) ω)⟩


def perSubmission (P : Record.Plan) (m : Mode) (fuel : Nat) :=
  if m = .padded ∨ GoldTrial.cap P = 0 then GoldFinish.perFile fuel
  else (GoldTrial.cap P + 1) * GoldFinish.perFile fuel

theorem counted {F : Nat} (parsed : TextRecord.decodePlan source = some P)
    (calls : NativeIdeal.Budget obs Q)
    (files : ∀ hash, NativeJoint.Xof hash → (obs.value hash).length ≤ F) :
    NativeIdeal.Budget (completed P m fuel source obs) (Q + F * perSubmission P m fuel) := by
  unfold completed perSubmission
  split
  · exact GoldFinish.counted parsed calls files
  · exact GoldCRTFinish.counted parsed calls files

theorem at_256 (parsed : TextRecord.decodePlan source = some P) (m : Mode) :
    perSubmission P m 256 ≤ 116060275 := by
  unfold perSubmission
  split
  · rw [GoldFinish.runtime]; decide
  · exact GoldCRTFinish.runtime parsed

#print axioms counted
#print axioms at_256
#print axioms raw_on
#print axioms raw
#print axioms every_observer
#print axioms unsupported
#print axioms padded_refuses
#print axioms denominator
#print axioms sound
end No.GoldCorrect
