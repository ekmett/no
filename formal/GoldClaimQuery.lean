import GoldRelation
import GoldSigned

/- One public arithmetic plan can support several source queries.
   Each reader supplies its own witness coordinates and range checks.
   The common interface only identifies the checked arithmetic plan. -/
namespace No.GoldClaim
open Encoding (Bytes)
open GoldProtocol (Mode)

inductive Query where
  | natural (source : String)
  | signed (width source : String)

def verify (q : Query) (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (planText : String) (b : Bytes) : Bool :=
  match q with
  | .natural src => GoldRelation.verify hash fuel m src planText b
  | .signed width src => GoldSigned.verify hash fuel m width src planText b

structure Matches (q : Query) (planText : String) (P : Record.Plan) : Prop where
  parsed : TextRecord.decodePlan planText = some P
  linked : match q with
    | .natural src => ∃ d, GoldRelation.Agrees src planText d
    | .signed width src => ∃ d, SignedAir.Agrees width src planText d

def Marked : Query → Prop
  | .natural src => GoldRelation.Marked src
  | .signed _ src => GoldSigned.Marked src

-- Bare linked verification has no argument file. The semantic match
-- is also used by the specialized reader, which checks those values.
structure Agrees (q : Query) (planText : String) (P : Record.Plan) : Prop
    extends Matches q planText P where
  unmarked : ¬Marked q

-- The signed width belongs to the query and applies to the entire
-- signed tuple and its intermediates, including hidden operands.
def Satisfied (q : Query) (planText : String) : Prop :=
  match q with
  | .natural src => ∃ d, GoldRelation.Agrees src planText d ∧ GoldRelation.Satisfied d
  | .signed width src => ∃ d, SignedAir.Agrees width src planText d ∧ SignedAir.Satisfied d

variable {q : Query} {text : String} {P : Record.Plan} {hash : NativeFri.Suite}
    {fuel : Nat} {m : Mode} {b : Bytes}

theorem Matches.exact (a : Matches q text P) :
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

theorem Agrees.exact (a : Agrees q text P) :
    Satisfied q text ↔ ∃ inputs, Record.check P inputs = true :=
  a.toMatches.exact

theorem marked (hit : Marked q) : verify q hash fuel m text b = false := by
  cases q with
  | natural _ => exact GoldRelation.marked hit
  | signed _ _ => exact GoldSigned.marked hit

theorem verify_iff (parsed : TextRecord.decodePlan text = some P) :
    verify q hash fuel m text b = true ↔
      Agrees q text P ∧ GoldCRTReader.verify hash fuel m text b = true := by
  cases q <;> simp only [verify,GoldRelation.verify_iff,GoldSigned.verify_iff]
  all_goals
    exact and_congr_left fun _ => ⟨fun ⟨link,bare⟩ => ⟨⟨parsed,link⟩,bare⟩,
      fun a => ⟨a.linked,a.unmarked⟩⟩

theorem Agrees.verify_eq (a : Agrees q text P) :
    verify q hash fuel m text b = GoldCRTReader.verify hash fuel m text b := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff a.parsed,and_iff_right a]

#print axioms Matches.exact
#print axioms marked
#print axioms Agrees.exact
#print axioms Agrees.verify_eq
end No.GoldClaim
