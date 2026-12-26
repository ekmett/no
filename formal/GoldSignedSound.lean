import GoldRelationSound
import GoldSigned

/- The signed verifier checks the public width and source against
   the decoded arithmetic plan. All matching choices share one event. -/
namespace No.GoldSigned
open SignedAir (Agrees Satisfied)
open GoldProtocol (Mode)
open NativeWorld (Tape hashes)
open GoldFinish (Observer)
open GoldRawRate (error maxWindows)
open GoldRawSound (world)
open GoldCorrect (completed)

variable {planText : String} {P : Record.Plan} {m : Mode}
    {fuel Q G : Nat} {obs : Observer}

def FalseQuery (planText : String) (m : Mode) (fuel : Nat) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), ∃ width source,
    verify (hashes ω) fuel m width source planText b = true ∧
    ¬∃ d, Agrees width source planText d ∧ Satisfied d

theorem rejected (parsed : TextRecord.decodePlan planText = some P)
    {ω : Tape} (bad : FalseQuery planText m fuel obs ω) :
    GoldCorrect.Accepts planText m fuel obs ω ∧ ∀ xs, Record.check P xs = false := by
  obtain ⟨b,sent,width,src,ok,no⟩ := bad
  obtain ⟨⟨⟨d,a⟩,_⟩,accepted⟩ := verify_iff.mp ok
  obtain rfl := Option.some.inj (parsed.symm.trans a.decoded)
  exact ⟨⟨b,sent,accepted⟩,fun xs => Bool.eq_false_iff.mpr fun yes =>
    no ⟨d,a,a.exact.mpr ⟨xs,yes⟩⟩⟩

theorem raw (parsed : TextRecord.decodePlan planText = some P)
    (budget : NativeIdeal.Budget (completed P m fuel planText obs) Q)
    (spent : ∀ ω ∈ world (completed P m fuel planText obs) fuel,
      GoldRawWindows.charge ((completed P m fuel planText obs).run (hashes ω)).1 ≤ G) :
    let tapes := world (completed P m fuel planText obs) fuel
    2^256 * Distance.count tapes (FalseQuery planText m fuel obs) ≤
      error Q G * tapes.length :=
  GoldRelation.transfer (rejected parsed) fun no => GoldCorrect.raw parsed no budget spent

theorem every_observer (parsed : TextRecord.decodePlan planText = some P)
    (m : Mode) (fuel : Nat) (obs : Observer) :
    let prog := completed P m fuel planText obs
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog fuel
    0 < tapes.length ∧
    2^256 * Distance.count tapes (FalseQuery planText m fuel obs) ≤
      error q (q*maxWindows prog) * tapes.length :=
  ⟨GoldRawSound.live ..,GoldRelation.transfer (rejected parsed) fun no =>
    (GoldCorrect.every_observer parsed no m fuel obs).2⟩

#print axioms rejected
#print axioms raw
#print axioms every_observer
end No.GoldSigned
