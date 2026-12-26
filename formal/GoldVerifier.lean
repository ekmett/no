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

-- The Boolean reader needs each digest reply only long enough to
-- resume the same continuation. The history-producing readers above
-- remain available for replay and for the authenticated opening proofs.
namespace Verdict
open MerkleCalls GoldTables
variable {A : Type}

private def result (hash : Bytes → Pin) : Program A → A
  | .done x => x
  | .ask msg next => result hash (next (hash msg))

theorem result_eq (hash : Bytes → Pin) (p : Program A) :
    result hash p = (p.run hash).2 := by
  induction p with
  | done => rfl
  | ask msg next ih => exact ih (hash msg)

private def rows (reader : BatchBytes.Reader A) (f : Schema A) (hash : Bytes → Pin)
    (root : Pin) (ids : List Nat) (input : Bytes) : Option (CheckedPaths.Rows A × Bytes) := do
  let (batch,rest) ← BatchBytes.readBatch reader f.height ids input
  guard (result hash (program f .raw ids batch) = some root.val)
  return (batch.index ids,rest)

private theorem rows_eq (reader : BatchBytes.Reader A) (f : Schema A) (hash : Bytes → Pin)
    (root : Pin) (ids : List Nat) (input : Bytes) :
    rows reader f hash root ids input = (MerkleCalls.receive reader f hash root ids input).2 := by
  unfold rows MerkleCalls.receive
  cases BatchBytes.readBatch reader f.height ids input with
  | none => rfl
  | some pair =>
    obtain ⟨batch,rest⟩ := pair
    simp [result_eq,collect,guard]
    split <;> rfl

private def receive (nonce : Option Bytes) (tree : SaltedMerkle.Tree) (f : Format A)
    (reader : BatchBytes.Reader A) (hash : Bytes → Pin) (root : Pin)
    (ids : List Nat) (input : Bytes) : Option (CheckedPaths.Rows A × Bytes) :=
  match nonce with
  | none => rows reader f.schema hash root ids input
  | some n => do
    guard (n.length = 32)
    let (raw,rest) ← rows (SaltedMerkle.read reader) (SaltedMerkle.format n tree f) hash root ids input
    return (SaltedMerkle.project raw,rest)

private theorem receive_eq (nonce : Option Bytes) (tree : SaltedMerkle.Tree) (f : Format A)
    (reader : BatchBytes.Reader A) (hash : Bytes → Pin) (root : Pin)
    (ids : List Nat) (input : Bytes) :
    receive nonce tree f reader hash root ids input =
      (SaltedMerkle.receive nonce tree f reader hash root ids input).2 := by
  cases nonce with
  | none => exact rows_eq ..
  | some n =>
    by_cases len : n.length = 32 <;> simp [receive,SaltedMerkle.receive,guard,len,rows_eq,Option.map_eq_bind,Function.comp_def]

private def table (hash : GoldFri.Hash) (nonce : Option Bytes) (tree : SaltedMerkle.Tree)
    (c : GoldMerkle.Code A) (k : Nat) (root : Pin) (ids : List Nat) (input : Bytes) :
    Option (Opening A × Bytes) := do
  if fit : k+2 ≤ 32 then
    let digest := fun m => NativeMerkle.pin (hash m 32)
    let (checked,rest) ← receive nonce tree (c.format (k+2) fit) c.read digest root ids input
    return (⟨[],checked⟩,rest)
  else failure

private def clear (o : Opening A) : Opening A := ⟨[],o.rows⟩

private theorem table_eq (hash : GoldFri.Hash) (nonce : Option Bytes) (tree : SaltedMerkle.Tree)
    (c : GoldMerkle.Code A) (k : Nat) (root : Pin) (ids : List Nat) (input : Bytes) :
    table hash nonce tree c k root ids input =
      (GoldTables.table hash nonce tree c k root ids input).map (Prod.map clear id) := by
  unfold table GoldTables.table
  split
  · simp [receive_eq,Function.comp_def]
    rfl
  · rfl

private def blind (hash : GoldFri.Hash) (nonce : Option Bytes) (k : Nat) (mask : Option Pin)
    (ids : List Nat) (input : Bytes) : Option (Opening GoldCubic.E × Bytes) :=
  match mask with
  | none => some (⟨[],[]⟩,input)
  | some root => table hash nonce .mask GoldMerkle.cubic k root ids input

private theorem blind_eq (hash : GoldFri.Hash) (nonce : Option Bytes) (k : Nat) (mask : Option Pin)
    (ids : List Nat) (input : Bytes) :
    blind hash nonce k mask ids input =
      (GoldTables.blind hash nonce k mask ids input).map (Prod.map clear id) := by
  cases mask with
  | none => rfl
  | some => exact table_eq ..

private def tables (hash : GoldFri.Hash) (n : Nat) (context : Bytes) (r : Roots)
    (proof : Bytes) : Option Packet := do
  let (fri,rest) ← GoldFri.readChecked hash n context proof
  let fri := { fri with calls := [] }
  let k := n.log2
  let ids := GoldMerkle.indices k fri.draws
  let (first,rest) ← table hash r.saltNonce .bits GoldMerkle.early k r.first ids rest
  let (last,rest) ← table hash r.saltNonce .helper GoldMerkle.late k r.last ids rest
  let (mask,rest) ← blind hash r.saltNonce k r.mask (Merkle.Batch.paired (k+1) fri.draws) rest
  guard (rest.isEmpty && r.mask.isSome == r.saltNonce.isSome)
  return ⟨fri,first,last,mask⟩

private def clearPacket (p : Packet) : Packet :=
  ⟨{p.fri with calls := []},clear p.first,clear p.last,clear p.mask⟩

private theorem tables_eq (hash : GoldFri.Hash) (n : Nat) (context : Bytes) (r : Roots)
    (proof : Bytes) :
    tables hash n context r proof = (GoldTables.readChecked hash n context r proof).map clearPacket := by
  simp [tables,GoldTables.readChecked,table_eq,blind_eq,Option.bind_map,Function.comp_def]
  rfl

private theorem check_eq (p : Packet) (P : Nat) (r : Roots) (mix : Mix) :
    (clearPacket p).check P r mix = p.check P r mix := rfl

private def finish (hash : NativeFri.Suite) (mode : Mode) (r : Result)
    (keys : Roots) (s : GoldMix.Spec) : Option Packet := do
  guard (shape mode r s)
  let P := GoldMix.width mode.r s
  let (ctx,prepared) ← GoldMix.prepare hash.b3 mode.r s r.late.context keys
  let pkt ← tables hash.b3 (2^EarlyGeometry.depth P) ctx keys r.opening
  guard (pkt.check P keys prepared)
  return pkt

private theorem finish_eq (hash : NativeFri.Suite) (mode : Mode) (r : Result)
    (keys : Roots) (s : GoldMix.Spec) :
    finish hash mode r keys s = (GoldVerifier.finish hash mode r keys s).map clearPacket := by
  simp [finish,GoldVerifier.finish,GoldMix.readChecked,tables_eq,check_eq,Option.bind_map,Function.comp_def]

-- The context already required the exact early scalar request.
private def padded (hash : NativeFri.Suite) (fuel : Nat) (source : String) (proof : Bytes) :
    Option (Result × GoldMix.Spec) :=
  readWith hash .padded source proof fun p raw f =>
    bindPlan hash .padded p raw f fun compiled pin =>
    paddedRows p fun count h bytes n => do
      let (late,s) ← GoldRotatedLate.withRequest hash fuel raw compiled pin f.nonce
        count h bytes n f.late p
      return (assembleReply .padded p pin f ⟨late.late,some late.values⟩,s)

private theorem padded_eq (hash : NativeFri.Suite) (fuel : Nat) (source : String) (proof : Bytes) :
    padded hash fuel source proof =
      (GoldProtocol.readChecked hash fuel .padded source proof).bind fun r =>
        (request .padded r).map (r,·) := by
  simp only [padded,GoldProtocol.readChecked,readWith,assemble,bindPlan,route,paddedRows,
    GoldRotatedLate.withRequest_eq,
    Option.bind_eq_bind,Option.bind_assoc]
  iterate 6
    apply Option.bind_congr
    intro _ _
  rename_i v _
  obtain ⟨late,vals⟩ := v
  simp only [Option.pure_def,Option.bind_some,request,Mode.h,assembleReply,Result.values,Reply.values,
    Option.bind_map]
  rw [Option.map_eq_bind]
  rfl

private def verdict (hash : NativeFri.Suite) (fuel : Nat) (mode : Mode)
    (source : String) (proof : Bytes) : Bool :=
  let checked : Option Packet := do
    match mode with
    | .plain =>
      let r ← GoldProtocol.readChecked hash fuel .plain source proof
      let keys ← roots r
      let s ← request .plain r
      finish hash .plain r keys s
    | .padded =>
      let (r,s) ← padded hash fuel source proof
      let keys ← roots r
      finish hash .padded r keys s
  checked.isSome

@[csimp] theorem verify_eq : verify = verdict := by
  funext hash fuel mode source proof
  cases mode with
  | plain => simp [verify,verdict,finish_eq,Option.isSome_bind]
  | padded =>
    simp only [verify,verdict,padded_eq,Option.bind_eq_bind,Option.bind_assoc]
    cases GoldProtocol.readChecked hash fuel .padded source proof with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      cases hk : roots r <;> cases request .padded r <;> simp [hk,finish_eq]

#print axioms result_eq
#print axioms padded_eq
#print axioms verify_eq
end Verdict

#print axioms verify_iff
end No.GoldVerifier
