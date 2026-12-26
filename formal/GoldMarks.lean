import GoldVerifierInput
import NativeExact

/- Exact replay has the complete record. A bare linked Gold invocation
   has neither the record nor any values for marked coordinates. -/
namespace No.GoldClaim
open Encoding (Bytes)
open GoldVerifierInput (Decoded)

variable {P : Record.Plan} {q : Query} {text : String}

-- Replay of the full record or a reconstructed boundary remains
-- available whether or not the query carries public marks.
theorem Matches.replay (link : Matches q text P)
    (hash : Bytes → Bytes) (record : String) (nonce pin : Bytes) :
    (match q with
     | .natural src => NativeExact.verifyRelation hash src text record nonce pin
     | .signed width src => NativeExact.verifySigned hash width src text record nonce pin).isSome =
       NativeExact.verify hash text record nonce pin := by
  obtain ⟨_,proof⟩ := link
  apply Bool.eq_iff_iff.mpr
  cases q with
  | natural src =>
    obtain ⟨d,a⟩ := proof
    exact NativeExact.relation_iff.trans (and_iff_left ⟨d,a.read,a.certified⟩)
  | signed width src => exact NativeExact.signed_iff.trans (and_iff_left proof)

-- An accepted bare linkage has a positive parse with empty
-- publication metadata. A failed parse cannot count as unmarked.
theorem Agrees.unpublished (link : Agrees q text P) :
    match q with
    | .natural src => ∃ d, SourceText.namedProblemWith src text [] = some (d,[],[]) ∧
        Source.certified d.query d.plan d.formula = true
    | .signed width src => ∃ d, SignedAir.read width src text = some d ∧
        d.call.publicPositions = [] := by
  cases q with
  | natural src =>
    have h := (GoldRelation.check_iff (source:=src) (planText:=text)).mpr ⟨link.linked,link.unmarked⟩
    unfold GoldRelation.check at h
    split at h
    · exact ⟨_,by assumption,h⟩
    · contradiction
  | signed width src =>
    obtain ⟨d,a⟩ := link.linked
    refine ⟨d,SignedAir.read_iff.mpr a,?_⟩
    exact Classical.byContradiction fun no => link.unmarked ⟨_,a.shape.1,no⟩

theorem Marked.requires_claims (shown : Marked q)
    (hash : NativeFri.Suite) (fuel : Nat) (mode : GoldProtocol.Mode)
    (plan : ByteArray) (source : GoldVerifierInput.Relation ByteArray)
    (input : Decoded (some source) (some q)) :
    ¬Agrees q text P ∧
    (GoldVerifierInput.prepare hash fuel mode plan (some source)).toOption = none ∧
    ∀ proof, GoldVerifierInput.verify hash fuel mode plan (some source) proof = false :=
  ⟨fun ok => ok.unmarked shown,GoldVerifierInput.marked input shown,
    fun _ => GoldVerifierInput.marked_rejected input shown⟩

#print axioms Matches.replay
#print axioms Agrees.unpublished
#print axioms Marked.requires_claims
end No.GoldClaim
