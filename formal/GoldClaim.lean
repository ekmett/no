import GoldSignedSound
import GoldClaimQuery

namespace No.GoldClaim
open NativeWorld (Tape hashes)
open GoldProtocol (Mode)
open GoldFinish (Observer)

variable {text : String} {P : Record.Plan} {fuel : Nat} {m : Mode} {obs : Observer}

-- Quantify over the two readers, source spellings and signed widths in
-- one event on the same files. There is no sum over interpretations.
def FalseQuery (planText : String) (m : Mode) (fuel : Nat) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), ∃ q, verify q (hashes ω) fuel m planText b = true ∧
    ¬ Satisfied q planText

theorem union {ω : Tape} :
    FalseQuery text m fuel obs ω ↔
      GoldRelation.FalseQuery text m fuel obs ω ∨ GoldSigned.FalseQuery text m fuel obs ω := by
  constructor
  · rintro ⟨file,sent,src,ok,no⟩
    cases src with
    | natural s => exact .inl ⟨file,sent,s,ok,no⟩
    | signed w s => exact .inr ⟨file,sent,w,s,ok,no⟩
  · rintro (⟨file,sent,s,ok,no⟩ | ⟨file,sent,w,s,ok,no⟩)
    · exact ⟨file,sent,.natural s,ok,no⟩
    · exact ⟨file,sent,.signed w s,ok,no⟩

theorem rejected (parsed : TextRecord.decodePlan text = some P)
    {ω : Tape} (bad : FalseQuery text m fuel obs ω) :
    GoldCorrect.Accepts text m fuel obs ω ∧ ∀ xs, Record.check P xs = false :=
  (union.mp bad).elim (GoldRelation.rejected parsed) (GoldSigned.rejected parsed)

#print axioms union
#print axioms rejected
end No.GoldClaim
