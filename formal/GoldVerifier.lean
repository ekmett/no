import GoldProtocol
import GoldMix

/- One experimental proof for a public NO-NAT-1 source and mode.
   The verifier derives the late request, the early aggregation and
   both sets of sampled equations without an assignment file. -/
namespace No.GoldVerifier
open Encoding GoldProtocol MerklePrefix

private def digest (b : Bytes) : Option Pin :=
  if fit : b.length = 32 then some ⟨b,fit⟩ else none

def roots (r : Result) : Option GoldTables.Roots := do
  let first ← digest r.early
  let last ← digest r.helper
  let mask ← match r.mask with
    | none => pure none
    | some b => some <$> digest b
  return ⟨first,last,mask,r.saltNonce⟩

def request (m : Mode) (r : Result) :=
  match m, r.values with
  | .plain, none => GoldRequest.derive r.plan 0 r.late.sel r.late.transcript
  | .padded, some v =>
    GoldRequest.deriveScalar r.plan (m.h r.plan) r.late.sel r.late.transcript v
  | _, _ => none

def shape (m : Mode) (r : Result) (s : GoldMix.Spec) : Bool :=
  s.bytes == total r.plan m && r.n == 2^EarlyGeometry.depth (GoldMix.width m.r s)

def finish (hash : NativeFri.Suite) (mode : Mode) (r : Result)
    (keys : GoldTables.Roots) (s : GoldMix.Spec) : Option GoldTables.Packet := do
  guard (shape mode r s)
  GoldMix.readChecked hash.b3 mode.r s r.late.context keys r.opening

def verify (hash : NativeFri.Suite) (fuel : Nat) (mode : Mode)
    (source : String) (proof : Bytes) : Bool :=
  let checked : Option GoldTables.Packet := do
    let r ← GoldProtocol.readChecked hash fuel mode source proof
    let keys ← roots r
    let s ← request mode r
    finish hash mode r keys s
  checked.isSome

theorem verify_iff {hash fuel mode source proof} :
    verify hash fuel mode source proof = true ↔
      ∃ r keys s pkt, GoldProtocol.readChecked hash fuel mode source proof = some r ∧
        roots r = some keys ∧ request mode r = some s ∧ shape mode r s = true ∧
        GoldMix.readChecked hash.b3 mode.r s r.late.context keys r.opening = some pkt := by
  unfold verify finish
  simp only [Option.isSome_iff_exists,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨pkt,r,hr,keys,hk,s,hs,_,check,hit⟩
    exact ⟨r,keys,s,pkt,hr,hk,hs,by simpa [guard] using check,hit⟩
  · rintro ⟨r,keys,s,pkt,hr,hk,hs,h,hit⟩
    exact ⟨pkt,r,hr,keys,hk,s,hs,(),by simp [guard,h],hit⟩

#print axioms verify_iff
end No.GoldVerifier
