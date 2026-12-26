import GoldSignedSound

/- One public arithmetic plan can support several source queries.
   Each reader supplies its own witness coordinates and range checks.
   The common interface only identifies the checked arithmetic plan. -/
namespace No.GoldClaim
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open GoldProtocol (Mode)
open GoldFinish (Observer)

inductive Query where
  | natural (source : String)
  | signed (width source : String)

def verify (q : Query) (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (planText : String) (b : Bytes) : Bool :=
  match q with
  | .natural src => GoldRelation.verify hash fuel m src planText b
  | .signed width src => GoldSigned.verify hash fuel m width src planText b

structure Agrees (q : Query) (planText : String) (P : Record.Plan) : Prop where
  parsed : TextRecord.decodePlan planText = some P
  linked : match q with
    | .natural src => ∃ d, GoldRelation.Agrees src planText d
    | .signed width src => ∃ d, SignedAir.Agrees width src planText d

-- The signed width belongs to the query and applies to the entire
-- signed tuple and its intermediates, including hidden operands.
def Satisfied (q : Query) (planText : String) : Prop :=
  match q with
  | .natural src => ∃ d, GoldRelation.Agrees src planText d ∧ GoldRelation.Satisfied d
  | .signed width src => ∃ d, SignedAir.Agrees width src planText d ∧ SignedAir.Satisfied d

variable {q : Query} {text : String} {P : Record.Plan} {hash : NativeFri.Suite}
    {fuel : Nat} {m : Mode} {b : Bytes} {obs : Observer}

theorem Agrees.exact (a : Agrees q text P) :
    Satisfied q text ↔ ∃ inputs, Record.check P inputs = true := by
  obtain ⟨parsed,linked⟩ := a
  cases q with
  | natural src =>
    constructor
    · rintro ⟨d,ok,sat⟩
      rw [Option.some.inj (parsed.symm.trans ok.shape.1)]
      exact ok.exact.mp sat
    · obtain ⟨d,ok⟩ := linked
      rw [Option.some.inj (parsed.symm.trans ok.shape.1)]
      exact fun hit => ⟨d,ok,ok.exact.mpr hit⟩
  | signed width src =>
    constructor
    · rintro ⟨d,ok,sat⟩
      rw [Option.some.inj (parsed.symm.trans ok.decoded)]
      exact ok.exact.mp sat
    · obtain ⟨d,ok⟩ := linked
      rw [Option.some.inj (parsed.symm.trans ok.decoded)]
      exact fun hit => ⟨d,ok,ok.exact.mpr hit⟩

theorem verify_iff (parsed : TextRecord.decodePlan text = some P) :
    verify q hash fuel m text b = true ↔
      Agrees q text P ∧ GoldCRTReader.verify hash fuel m text b = true := by
  cases q <;> simp only [verify,GoldRelation.verify_iff,GoldSigned.verify_iff]
  all_goals
    exact and_congr_left fun _ => ⟨fun link => ⟨parsed,link⟩,fun a => a.linked⟩

theorem Agrees.verify_eq (a : Agrees q text P) :
    verify q hash fuel m text b = GoldCRTReader.verify hash fuel m text b := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff a.parsed,and_iff_right a]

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

#print axioms Agrees.exact
#print axioms Agrees.verify_eq
#print axioms union
#print axioms rejected
end No.GoldClaim
