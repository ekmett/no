import GoldCorrect
import GoldRelation

/- A plan may have several equivalent source spellings. Quantify over all
   false queries for that plan in a single event, without charging for the
   choice of spelling. -/
namespace No.GoldRelation
open GoldProtocol (Mode)
open NativeWorld (Tape hashes)
open GoldFinish (Observer)
open GoldRawRate (error maxWindows)
open GoldRawSound (world)
open GoldCorrect (completed)

variable {planText : String} {P : Record.Plan} {m : Mode}
    {fuel Q G : Nat} {obs : Observer}

def FalseQuery (planText : String) (m : Mode) (fuel : Nat) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), ∃ source,
    verify (hashes ω) fuel m source planText b = true ∧
    ¬∃ d, Agrees source planText d ∧ Satisfied d

theorem rejected (parsed : TextRecord.decodePlan planText = some P)
    {ω : Tape} (bad : FalseQuery planText m fuel obs ω) :
    GoldCorrect.Accepts planText m fuel obs ω ∧ ∀ xs, Record.check P xs = false := by
  obtain ⟨b,sent,src,ok,no⟩ := bad
  obtain ⟨⟨⟨d,a⟩,_⟩,accepted⟩ := verify_iff.mp ok
  obtain rfl := Option.some.inj (parsed.symm.trans a.shape.1)
  exact ⟨⟨b,sent,accepted⟩,fun xs => Bool.eq_false_iff.mpr fun yes =>
    no ⟨d,a,a.exact.mpr ⟨xs,yes⟩⟩⟩

-- Reuse the plan bound for any source interpretation whose failure
-- implies a passing file on a plan without a satisfying assignment.
theorem transfer {event : Tape → Prop}
    (reject : ∀ {ω}, event ω → GoldCorrect.Accepts planText m fuel obs ω ∧
      ∀ xs, Record.check P xs = false)
    {n : Nat} {tapes : List Tape}
    (bound : (∀ xs, Record.check P xs = false) →
      2^256 * Distance.count tapes (GoldCorrect.Accepts planText m fuel obs) ≤ n) :
    2^256 * Distance.count tapes event ≤ n := by
  by_cases no : ∀ xs, Record.check P xs = false
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono fun _ _ bad =>
      (reject bad).1)) (bound no)
  · rw [Distance.count_zero,Nat.mul_zero]
    · exact Nat.zero_le _
    exact fun _ _ bad => no (reject bad).2

theorem raw (parsed : TextRecord.decodePlan planText = some P)
    (budget : NativeIdeal.Budget (completed P m fuel planText obs) Q)
    (spent : ∀ ω ∈ world (completed P m fuel planText obs) fuel,
      GoldRawWindows.charge ((completed P m fuel planText obs).run (hashes ω)).1 ≤ G) :
    let tapes := world (completed P m fuel planText obs) fuel
    2^256 * Distance.count tapes (FalseQuery planText m fuel obs) ≤
      error Q G * tapes.length :=
  transfer (rejected parsed) fun no => GoldCorrect.raw parsed no budget spent

theorem every_observer (parsed : TextRecord.decodePlan planText = some P)
    (m : Mode) (fuel : Nat) (obs : Observer) :
    let prog := completed P m fuel planText obs
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog fuel
    0 < tapes.length ∧
    2^256 * Distance.count tapes (FalseQuery planText m fuel obs) ≤
      error q (q*maxWindows prog) * tapes.length :=
  ⟨GoldRawSound.live ..,transfer (rejected parsed) fun no =>
    (GoldCorrect.every_observer parsed no m fuel obs).2⟩

#print axioms transfer
#print axioms rejected
#print axioms raw
#print axioms every_observer
end No.GoldRelation
