import GoldMarks
import PublicStatement

/- Argument positions index the displayed tuple. Named scalar
   declarations are checked separately. -/
namespace No.PublicStatement
open GoldClaim (Query Marked)
open PublicValues (Case)

def Required (q : Query) (text : String) (shown : Case) : Prop :=
  match q with
  | .natural src =>
    ∃ d positions definitions,
      SourceText.namedProblemWith src text [] = some (d,positions,definitions) ∧
      (shown.shown.map Prod.fst).Perm positions ∧
      (shown.named.map Prod.fst).Perm (definitions.map Prod.fst)
  | .signed width src =>
    ∃ d, SignedAir.read width src text = some d ∧
      (shown.shown.map Prod.fst).Perm d.call.publicPositions ∧ shown.named = []

private theorem natural {source text d positions defs}
    (hit : SourceText.namedProblemWith source text [] = some (d,positions,defs))
    (marked : Marked (.natural source)) : ¬(positions = [] ∧ defs = []) := by
  rintro ⟨rfl,rfl⟩
  obtain ⟨_,slots,found⟩ := SourceText.namedProblemWith_parse.mp hit
  obtain ⟨_,_,_,_,_,_,read,nonempty⟩ := marked
  cases Option.some.inj (read.symm.trans found)
  simp at nonempty

private theorem signed {source width text d}
    (hit : SignedAir.read width source text = some d)
    (marked : Marked (.signed width source)) : d.call.publicPositions ≠ [] := by
  obtain ⟨_,read,nonempty⟩ := marked
  cases Option.some.inj (read.symm.trans (SignedAir.read_iff.mp hit).shape.1)
  exact nonempty

variable {plan claims : ByteArray} {relation : GoldVerifierInput.Relation ByteArray}
    {q : Query} {text : String} {shown : Case} {s : Statement}

-- When the source has any marks the caller cannot add or omit a
-- coordinate. Permutation preserves multiplicity and allows reordering.
theorem exact_marks (hit : read plan relation claims = some s)
    (got : decode plan relation claims = some (q,text,shown))
    (marked : Marked q) : Required q text shown := by
  obtain ⟨_,_,_,same,declared⟩ := marks hit
  cases Option.some.inj (same.symm.trans got)
  cases q with
  | natural src =>
    obtain ⟨d,positions,defs,link,order,names⟩ := declared
    exact ⟨d,positions,defs,link,order.resolve_left (natural link marked),names⟩
  | signed width src =>
    obtain ⟨d,link,empty,order⟩ := declared
    exact ⟨d,link,order.resolve_left (signed link marked),empty⟩

-- Successful public preparation certifies the exact selection before
-- a proof is read. A bare linked call on the same source is refused.
theorem marked_reader {hash fuel mode reader}
    (ready : prepare hash fuel mode plan relation claims = .ok reader)
    (got : decode plan relation claims = some (q,text,shown))
    (marked : Marked q) :
    Required q text shown ∧
      ∀ other, (GoldVerifierInput.prepare hash fuel mode other (some relation)).toOption = none := by
  obtain ⟨s,hit,_⟩ := prepared ready
  exact ⟨exact_marks hit got marked,fun _ => GoldVerifierInput.marked (decoded got).1 marked⟩

#print axioms exact_marks
#print axioms marked_reader
end No.PublicStatement
