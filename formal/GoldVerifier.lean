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

-- All quantities here are public. Retain zero-width coordinates in order.
structure Geometry where
  active : Nat
  h : Nat
  bytes : Nat
  depth : Nat
  coords : List (Nat × Nat)

def geometry (m : Mode) (p : Record.Plan) : Geometry :=
  ⟨GoldRequest.active p, m.h p, total p m, depth p m, GoldRequest.coordinates p⟩

private def label : Mode → String
  | .plain => "No/gold/early-masked/v1"
  | .padded => "No/gold/early-masked/v3"

def Geometry.metadata (g : Geometry) (m : Mode) :=
  let n := 2^g.depth
  let fields := [g.h,m.r,g.bytes,n,4*n,231,8,27,177,512,g.active,g.coords.length]
  let root := PrimeField.val Goldilocks.modulus (Goldilocks.radix (g.depth+1))
  fields.flatMap (little 8) ++
    g.coords.flatMap (fun (i,w) => little 8 i ++ little 8 w) ++
    little 8 root ++ little 8 (2^32-1)

def Geometry.message (g : Geometry) (m : Mode) (raw compiled nonce early : Bytes) :=
  (label m).toUTF8.data.toList ++ raw ++ compiled ++ nonce ++ g.metadata m ++ early

theorem geometry_message (m : Mode) (p : Record.Plan) (raw compiled nonce early : Bytes) :
    (geometry m p).message m raw compiled nonce early =
      preimage m p raw compiled nonce early := by
  cases m <;> simp only [Geometry.message,Geometry.metadata,preimage,List.append_assoc] <;> rfl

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

private def finishSized (bytes : Nat) (hash : NativeFri.Suite) (mode : Mode) (r : Result)
    (keys : Roots) (s : GoldMix.Spec) : Option Packet := do
  guard (s.bytes == bytes && r.n == 2^EarlyGeometry.depth (GoldMix.width mode.r s))
  let P := GoldMix.width mode.r s
  let (ctx,prepared) ← GoldMix.prepare hash.b3 mode.r s r.late.context keys
  let pkt ← tables hash.b3 (2^EarlyGeometry.depth P) ctx keys r.opening
  guard (pkt.check P keys prepared)
  return pkt

private def finish (hash : NativeFri.Suite) (mode : Mode) (r : Result) :=
  finishSized (total r.plan mode) hash mode r

private theorem finish_eq (hash : NativeFri.Suite) (mode : Mode) (r : Result)
    (keys : Roots) (s : GoldMix.Spec) :
    finish hash mode r keys s = (GoldVerifier.finish hash mode r keys s).map clearPacket := by
  simp [finish,finishSized,shape,GoldVerifier.finish,GoldMix.readChecked,tables_eq,check_eq,
    Option.bind_map,Function.comp_def]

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

private def reference (hash : NativeFri.Suite) (fuel : Nat) (mode : Mode)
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

-- Compute the public width profile once, after validating the frame and
-- plan. Keep the cap and byte guards ahead of coordinate and row allocation.
private def readShared {α : Type} (hash : NativeFri.Suite) (mode : Mode)
    (source : String) (proof : Bytes)
    (next : Record.Plan → Geometry → Bytes → Frame → Option α) : Option α := do
  let p ← TextRecord.decodePlan source
  let raw := NativeProjection.digest hash source
  let f ← parse mode raw proof
  guard (Compare.supported p)
  let ring := GoldRequest.ring p
  let c := CompareWidths.profile p
  guard (RetainedBound.cap ring c == 0)
  let ids := RetainedRecord.idsFor ring c.allow
  let payload := (ids.map c.bytes).sum
  let bytes := match mode with | .plain => payload | .padded => payload + 192
  guard (bytes + mode.r < 2^18)
  let count := (Residual.active (Rows.retained ring c).residuals).length
  let h := match mode with
    | .plain => 0
    | .padded => NativeProjection.size (count + 2049) - count
  let d := (max bytes 231 + mode.r).log2 + 1
  let coords := ids.map fun i => (i,c.bytes i)
  next p ⟨count,h,bytes,d,coords⟩ raw f

private theorem readShared_eq {α : Type} (hash : NativeFri.Suite) (mode : Mode)
    (source : String) (proof : Bytes)
    (next : Record.Plan → Geometry → Bytes → Frame → Option α) :
    readShared hash mode source proof next =
      readWith hash mode source proof (fun p => next p (geometry mode p)) := by
  unfold readShared readWith
  simp only [Option.bind_eq_bind]
  apply Option.bind_congr
  intro p _
  apply Option.bind_congr
  intro f _
  cases hs : Compare.supported p
  · rfl
  simp only [Bool.true_and]
  cases mode
  · rfl
  · rfl

private def replay (hash : NativeFri.Suite) (fuel : Nat) (mode : Mode)
    (p : Record.Plan) (g : Geometry) (raw : Bytes) (f : Frame) : Option Packet := do
  let compiled := NativeProjection.digest hash (Compare.render (GoldRequest.ring p))
  let pin := hash.b3 (g.message mode raw compiled f.nonce f.early) 32
  let n := 2^g.depth
  let result := fun late => (⟨p,n,pin,f.nonce,late,f.early,f.helper,f.mask,f.opening⟩ : Result)
  match mode with
  | .plain =>
    let late ← GoldLate.verify hash fuel raw compiled pin g.active 0 g.bytes f.late
    let r := result ⟨late,none⟩
    let keys ← roots r
    let s ← request .plain r
    finishSized g.bytes hash .plain r keys s
  | .padded =>
    guard (g.active + g.h ≤ 32768)
    let (late,s) ← GoldRotatedLate.withRequest hash fuel raw compiled pin f.nonce
      g.active g.h g.bytes n f.late p
    let r := result ⟨late.late,some late.values⟩
    let keys ← roots r
    finishSized g.bytes hash .padded r keys s

private def verdict (hash : NativeFri.Suite) (fuel : Nat) (mode : Mode)
    (source : String) (proof : Bytes) :=
  (readShared hash mode source proof (replay hash fuel mode)).isSome

private theorem verdict_eq : verdict = reference := by
  funext hash fuel mode source proof
  unfold verdict
  rw [readShared_eq]
  cases mode <;>
    simp only [reference,padded,GoldProtocol.readChecked,readWith,assemble,bindPlan,route,paddedRows,
      replay,geometry_message,Option.bind_eq_bind,Option.bind_assoc,Option.pure_def,Option.bind_some] <;> rfl

@[csimp] theorem verify_eq : verify = verdict := by
  rw [verdict_eq]
  funext hash fuel mode source proof
  cases mode with
  | plain => simp [verify,reference,finish_eq,Option.isSome_bind]
  | padded =>
    simp only [verify,reference,padded_eq,Option.bind_eq_bind,Option.bind_assoc]
    cases GoldProtocol.readChecked hash fuel .padded source proof with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      cases hk : roots r <;> cases request .padded r <;> simp [hk,finish_eq]

#print axioms result_eq
#print axioms padded_eq
#print axioms readShared_eq
#print axioms verdict_eq
#print axioms verify_eq
end Verdict

#print axioms geometry_message
#print axioms verify_iff
end No.GoldVerifier
