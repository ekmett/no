import CompareText
import GoldRotatedLate
import GoldRequest
import Goldilocks

/- Read the experimental Goldilocks frame under the caller's choice of
   source and mode. Rebuild the early commitment before selecting the
   late field. The remaining opening must be checked by the early reader. -/
namespace No.GoldProtocol
open Encoding GoldRequest

inductive Mode where
  | plain
  | padded
  deriving DecidableEq

-- The padded profile commits to three 64-byte keys. The number of
-- spare roots in the late trace is derived from the active row count.
def Mode.h (m : Mode) (p : Record.Plan) :=
  match m with | .plain => 0 | .padded => spares p
def Mode.r : Mode → Nat | .plain => 0 | .padded => 2048
def Mode.saltNonce (m : Mode) (nonce : Bytes) : Option Bytes :=
  match m with | .plain => none | .padded => some nonce
private def Mode.byte : Mode → UInt8 | .plain => 0 | .padded => 1

structure Frame where
  nonce : Bytes
  early : Bytes
  late : GoldLate.Packet
  helper : Bytes
  mask : Option Bytes
  opening : Bytes

private def header (m : Mode) (sourceDigest : Bytes) :=
  let magic := match m with
    | .plain => "NO-GOLD-EXPERIMENT-1"
    | .padded => "NO-GOLD-EXPERIMENT-3"
  magic.toUTF8.data.toList ++ m.byte :: sourceDigest

private def split (n : Nat) : BatchBytes.Reader Bytes := fun b => do
  let x := b.take n
  guard (x.length = n)
  return (x,b.drop n)

private def blind : Mode → BatchBytes.Reader (Option Bytes)
  | .plain => fun b => some (none,b)
  | .padded => fun b => do
    let (root,rest) ← BatchBytes.block b
    return (some root,rest)

-- Native claims plus the terminal scalar. Additional fold roots and
-- the complete opening shape are checked by the respective readers.
def Mode.minimum : Mode → Nat | .plain => 6*32 | .padded => 9*32

def parse (m : Mode) (sourceDigest proof : Bytes) : Option Frame := do
  guard (proof.length ≤ 8*2^20 ∧ sourceDigest.length = 32)
  let expected := header m sourceDigest
  let (tag,b) ← split expected.length proof
  guard (tag = expected)
  let (nonce,b) ← BatchBytes.block b
  let (early,b) ← BatchBytes.block b
  let (trace,b) ← BatchBytes.block b
  let (mask,b) ← BatchBytes.block b
  let (initial,b) ← BatchBytes.block b
  let (len,b) ← split 4 b
  let n := decode len
  guard (m.minimum ≤ n ∧ n ≤ 3*2^20 ∧ n % 32 = 0)
  let (late,b) ← split n b
  let (helper,b) ← BatchBytes.block b
  let (blind,opening) ← blind m b
  guard (0 < opening.length ∧ opening.length % 8 = 0)
  return ⟨nonce,early,⟨trace,mask,initial,late⟩,helper,blind,opening⟩

def total (p : Record.Plan) (m : Mode) :=
  match m with | .plain => payload p | .padded => scalarBytes p
def depth (p : Record.Plan) (m : Mode) := (max (total p m) 231 + m.r).log2 + 1

-- All quantities here are public. Retain zero-width coordinates in order.
def preimage (m : Mode) (p : Record.Plan) (sourceDigest compiledDigest nonce early : Bytes) :=
  let d := depth p m
  let n := 2^d
  let coords := coordinates p
  let metadata := [m.h p,m.r,total p m,n,4*n,231,8,27,177,512,active p,coords.length]
  let root := PrimeField.val Goldilocks.modulus (Goldilocks.radix (d+1))
  let tag := match m with
    | .plain => "No/gold/early-masked/v1"
    | .padded => "No/gold/early-masked/v3"
  tag.toUTF8.data.toList ++ sourceDigest ++ compiledDigest ++ nonce ++
    metadata.flatMap (little 8) ++
    coords.flatMap (fun (i,w) => little 8 i ++ little 8 w) ++
    little 8 root ++ little 8 (2^32-1) ++ early

abbrev Reply := (late : GoldLate.Result) ×
  Option (PaddingMask.Column → PrimeField.Residue late.sel.field)

def Reply.late (r : Reply) := r.1
def Reply.values (r : Reply) : Option (PaddingMask.Column → PrimeField.Residue r.late.sel.field) :=
  r.2

-- Both checked views use this same row budget and early geometry.
def paddedRows {α : Type} (p : Record.Plan) (next : Nat → Nat → Nat → Nat → Option α) :
    Option α := do
  let h := spares p
  let count := active p
  guard (count + h ≤ 32768)
  next count h (scalarBytes p) (2^depth p .padded)

def route (hash : NativeFri.Suite) (fuel : Nat) (m : Mode) (p : Record.Plan)
    (raw compiled pin nonce : Bytes) (packet : GoldLate.Packet) : Option Reply := do
  match m with
  | .plain =>
    let late ← GoldLate.verify hash fuel raw compiled pin (active p) 0 (payload p) packet
    return ⟨late,none⟩
  | .padded => paddedRows p fun count h bytes n => do
    let late ← GoldRotatedLate.verify hash fuel raw compiled pin nonce count h bytes n packet p
    return ⟨late.late,some late.values⟩

theorem plain {hash fuel p raw compiled pin nonce packet r}
    (ok : route hash fuel .plain p raw compiled pin nonce packet = some r) :
    GoldLate.verify hash fuel raw compiled pin (active p) 0 (payload p) packet = some r.late ∧
      r.values = none := by
  obtain ⟨late,valid,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨valid,rfl⟩

theorem padded {hash fuel p raw compiled pin nonce packet r}
    (ok : route hash fuel .padded p raw compiled pin nonce packet = some r) :
    ∃ v, GoldRotatedLate.verify hash fuel raw compiled pin nonce (active p) (spares p)
      (scalarBytes p) (2^depth p .padded) packet p = some ⟨r.late,v⟩ ∧ r.values = some v := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨late,v⟩,valid,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨v,valid,rfl⟩

-- Only plain mode includes the authentication bytes in its late
-- context. Padded mode binds the scalar claims and the draw transcript.
def replyContext (hash : NativeFri.Suite) (p : Record.Plan) (pin : Bytes)
    (packet : GoldLate.Packet) (r : Reply) : Option Bytes :=
  match r.values with
  | none => packet.context hash pin
  | some v => GoldRotatedLate.context hash pin (active p) (spares p) (scalarBytes p)
      (2^depth p .padded) packet p r.late.sel r.late.transcript v

theorem pinned {hash fuel m p raw compiled pin nonce packet r}
    (ok : route hash fuel m p raw compiled pin nonce packet = some r) :
    NativeProjection.select hash pin = some r.late.sel ∧
      replyContext hash p pin packet r = some r.late.context := by
  cases m with
  | plain =>
    obtain ⟨valid,no⟩ := plain ok
    rw [replyContext,no]
    exact GoldLate.pinned valid
  | padded =>
    obtain ⟨v,valid,has⟩ := padded ok
    rw [replyContext,has]
    exact GoldRotatedLate.pinned valid

-- With the checked public observations fixed, replaying the late
-- authentication path is unnecessary for reconstructing the v3 mix
-- context. The path is still checked by GoldRotatedLate.verify.
theorem padded_context {hash fuel p raw compiled pin nonce packet r}
    (ok : route hash fuel .padded p raw compiled pin nonce packet = some r) (other : Bytes) :
    replyContext hash p pin {packet with proof := other} r = some r.late.context := by
  obtain ⟨v,_,has⟩ := padded ok
  have checked := (pinned ok).2
  rw [replyContext,has] at checked ⊢
  exact checked

structure Result where
  plan : Record.Plan
  n : Nat
  pin : Bytes
  nonce : Bytes
  reply : Reply
  early : Bytes
  helper : Bytes
  mask : Option Bytes
  opening : Bytes

def Result.late (r : Result) := r.reply.late
def Result.values (r : Result) := r.reply.values
def Result.saltNonce (r : Result) := r.mask.map fun _ => r.nonce

def bindPlan {α : Type} (hash : NativeFri.Suite) (m : Mode) (p : Record.Plan)
    (raw : Bytes) (f : Frame) (next : Bytes → Bytes → Option α) : Option α :=
  let compiled := NativeProjection.digest hash (Compare.render (ring p))
  let pin := hash.b3 (preimage m p raw compiled f.nonce f.early) 32
  next compiled pin

def assembleReply (m : Mode) (p : Record.Plan) (pin : Bytes) (f : Frame) (late : Reply) : Result :=
  ⟨p,2^depth p m,pin,f.nonce,late,f.early,f.helper,f.mask,f.opening⟩

-- Called only after checking the statement and the frame. The
-- single-packet and plain CRT readers use the identical late route.
def assemble (hash : NativeFri.Suite) (fuel : Nat) (m : Mode) (p : Record.Plan)
    (raw : Bytes) (f : Frame) : Option Result :=
  bindPlan hash m p raw f fun compiled pin => do
    let late ← route hash fuel m p raw compiled pin f.nonce f.late
    return assembleReply m p pin f late

def readWith {α : Type} (hash : NativeFri.Suite) (m : Mode)
    (source : String) (proof : Bytes) (next : Record.Plan → Bytes → Frame → Option α) :
    Option α := do
  let p ← TextRecord.decodePlan source
  let raw := NativeProjection.digest hash source
  let f ← parse m raw proof
  guard (Compare.supported p && zeroCap p)
  guard (total p m + m.r < 2^18)
  next p raw f

def readChecked (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (source : String) (proof : Bytes) : Option Result :=
  readWith hash m source proof (assemble hash fuel m)

-- Common successful-member relation. This is an intermediate check
-- only. Standalone verification still demands cap zero. The plain CRT
-- reader enforces the threshold over the complete shared-root batch.
def readMember (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (source : String) (proof : Bytes) : Option Result := do
  let p ← TextRecord.decodePlan source
  let raw := NativeProjection.digest hash source
  let f ← parse m raw proof
  guard (Compare.supported p)
  guard (total p m + m.r < 2^18)
  assemble hash fuel m p raw f

def emit (m : Mode) (raw : Bytes) (f : Frame) :=
  header m raw ++ f.nonce ++ f.early ++ f.late.trace ++ f.late.mask ++
    f.late.initial ++ little 4 f.late.proof.length ++ f.late.proof ++
    f.helper ++ f.mask.getD [] ++ f.opening

private theorem split_ok {n : Nat} {b x t : Bytes} (ok : split n b = some (x,t)) :
    x.length = n ∧ b = x ++ t := by
  obtain ⟨_,yes,eq⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨by simpa [guard] using yes,(List.take_append_drop _ _).symm⟩

private theorem blind_ok {m : Mode} {b t : Bytes} {x : Option Bytes}
    (ok : blind m b = some (x,t)) :
    (x.isSome = true ↔ m = .padded) ∧ (∀ y ∈ x, y.length = 32) ∧ b = x.getD [] ++ t := by
  cases m with
  | plain =>
    cases ok
    simp
  | padded =>
    obtain ⟨⟨root,rest⟩,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simpa using BatchBytes.block_iff.mp read

theorem canonical {m : Mode} {raw proof : Bytes} {f : Frame}
    (ok : parse m raw proof = some f) :
    proof = emit m raw f ∧ proof.length ≤ 8*2^20 ∧
    raw.length = 32 ∧ f.nonce.length = 32 ∧ f.early.length = 32 ∧
    f.late.trace.length = 32 ∧ f.late.mask.length = 32 ∧ f.late.initial.length = 32 ∧
    f.late.proof.length ≤ 3*2^20 ∧ f.late.proof.length % 32 = 0 ∧
    f.helper.length = 32 ∧ (f.mask.isSome = true ↔ m = .padded) ∧
    (∀ y ∈ f.mask, y.length = 32) ∧ m.minimum ≤ f.late.proof.length ∧
    0 < f.opening.length ∧ f.opening.length % 8 = 0 := by
  obtain ⟨_,limit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨tag,b⟩,pre,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,same,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨nonce,c⟩,hn,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨early,d⟩,he,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨trace,e⟩,ht,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨mask,g⟩,hm,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨initial,h⟩,hi,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨len,i⟩,hl,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,size,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨late,j⟩,hp,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨helper,k⟩,hh,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨blind,rest⟩,hb,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,aligned,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp [guard] at limit same size aligned
  obtain ⟨_,pre⟩ := split_ok pre
  obtain ⟨nn,en⟩ := BatchBytes.block_iff.mp hn
  obtain ⟨ne,ee⟩ := BatchBytes.block_iff.mp he
  obtain ⟨nt,et⟩ := BatchBytes.block_iff.mp ht
  obtain ⟨nm,em⟩ := BatchBytes.block_iff.mp hm
  obtain ⟨ni,ei⟩ := BatchBytes.block_iff.mp hi
  obtain ⟨nl,el⟩ := split_ok hl
  obtain ⟨np,ep⟩ := split_ok hp
  obtain ⟨nh,eh⟩ := BatchBytes.block_iff.mp hh
  obtain ⟨mode,nb,eb⟩ := blind_ok hb
  have enc : little 4 late.length = len := by rw [np,← nl,little_decode]
  rw [← np] at size
  refine ⟨?_,limit.1,limit.2,nn,ne,nt,nm,ni,size.2.1,size.2.2,nh,mode,nb,size.1,aligned⟩
  simp only [emit,pre,same,en,ee,et,em,ei,el,ep,eh,eb,enc,List.append_assoc]

-- This identifies the selected field and the precise bytes handed to
-- the early checker. It makes no claim about an unverified opening.
theorem linkedMember {hash fuel m source proof r}
    (ok : readMember hash fuel m source proof = some r) :
    let raw := NativeProjection.digest hash source
    let compiled := NativeProjection.digest hash (Compare.render (ring r.plan))
    TextRecord.decodePlan source = some r.plan ∧ Compare.supported r.plan = true ∧
    total r.plan m + m.r < 2^18 ∧ r.n = 2^depth r.plan m ∧
    NativeProjection.First hash r.pin r.late.sel ∧
    ∃ f, parse m raw proof = some f ∧ proof = emit m raw f ∧
      r.pin = hash.b3 (preimage m r.plan raw compiled f.nonce f.early) 32 ∧
      route hash fuel m r.plan raw compiled r.pin f.nonce f.late = some r.reply ∧
      replyContext hash r.plan r.pin f.late r.reply = some r.late.context ∧
      f.early = r.early ∧ f.helper = r.helper ∧ f.mask = r.mask ∧ f.opening = r.opening ∧
      r.nonce = f.nonce ∧ r.saltNonce = m.saltNonce f.nonce := by
  obtain ⟨p,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,supported,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bound,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨late,verified,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [guard] at supported bound
  obtain ⟨chosen,ctx⟩ := pinned verified
  obtain ⟨encoded,_,_,_,_,_,_,_,_,_,_,mode,_⟩ := canonical read
  refine ⟨decoded,supported,bound,rfl,NativeProjection.first chosen,
    f,read,encoded,rfl,verified,ctx,rfl,rfl,rfl,rfl,rfl,?_⟩
  cases m <;> cases hm : f.mask <;> simp [assembleReply,Mode.saltNonce,Result.saltNonce,hm] at mode ⊢

theorem read_member {hash fuel m source proof r}
    (ok : readChecked hash fuel m source proof = some r) :
    readMember hash fuel m source proof = some r ∧ zeroCap r.plan = true := by
  obtain ⟨p,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,supported,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at supported
  refine ⟨Option.bind_eq_some_iff.mpr ⟨p,decoded,
    Option.bind_eq_some_iff.mpr ⟨f,read,
      Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,supported.1],ok⟩⟩⟩,?_⟩
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp result
  cases done
  exact supported.2

theorem linked {hash fuel m source proof r}
    (ok : readChecked hash fuel m source proof = some r) :
    let raw := NativeProjection.digest hash source
    let compiled := NativeProjection.digest hash (Compare.render (ring r.plan))
    TextRecord.decodePlan source = some r.plan ∧ Compare.supported r.plan = true ∧
    zeroCap r.plan = true ∧ total r.plan m + m.r < 2^18 ∧ r.n = 2^depth r.plan m ∧
    NativeProjection.First hash r.pin r.late.sel ∧
    ∃ f, parse m raw proof = some f ∧ proof = emit m raw f ∧
      r.pin = hash.b3 (preimage m r.plan raw compiled f.nonce f.early) 32 ∧
      route hash fuel m r.plan raw compiled r.pin f.nonce f.late = some r.reply ∧
      replyContext hash r.plan r.pin f.late r.reply = some r.late.context ∧
      f.early = r.early ∧ f.helper = r.helper ∧ f.mask = r.mask ∧ f.opening = r.opening ∧
      r.nonce = f.nonce ∧ r.saltNonce = m.saltNonce f.nonce := by
  have member := read_member ok
  obtain ⟨p,supported,rest⟩ := linkedMember member.1
  exact ⟨p,supported,member.2,rest⟩

-- Byte-level completeness for the outer envelope, independent of
-- transcript derivation and of the two arithmetic validity checks.
def Frame.Fits (m : Mode) (raw : Bytes) (f : Frame) :=
  (emit m raw f).length ≤ 8*2^20 ∧ raw.length = 32 ∧
  f.nonce.length = 32 ∧ f.early.length = 32 ∧ f.late.trace.length = 32 ∧
  f.late.mask.length = 32 ∧ f.late.initial.length = 32 ∧
  f.late.proof.length ≤ 3*2^20 ∧ f.late.proof.length % 32 = 0 ∧ f.helper.length = 32 ∧
  (f.mask.isSome = true ↔ m = .padded) ∧ (∀ y ∈ f.mask, y.length = 32) ∧
  m.minimum ≤ f.late.proof.length ∧ 0 < f.opening.length ∧ f.opening.length % 8 = 0

private theorem split_emit {n : Nat} {b : Bytes} (len : b.length = n) (tail : Bytes) :
    split n (b ++ tail) = some (b,tail) := by
  subst n
  simp [split,guard]

private theorem block_emit {x : Bytes} (len : x.length = 32) (tail : Bytes) :
    BatchBytes.block (x ++ tail) = some (x,tail) := BatchBytes.block_iff.mpr ⟨len,rfl⟩

theorem parse_emit {m : Mode} {raw : Bytes} {f : Frame} (fits : f.Fits m raw) :
    parse m raw (emit m raw f) = some f := by
  obtain ⟨small,src,nonce,early,trace,aux,initial,limit,aligned,helper,mode,mask,min,pos,size⟩ := fits
  have length : decode (little 4 f.late.proof.length) = f.late.proof.length :=
    roundtrip (Nat.lt_of_le_of_lt limit (by decide))
  have tag := split_emit (b:=header m raw) rfl
  have len := split_emit (little_length 4 f.late.proof.length)
  have late := split_emit (b:=f.late.proof) rfl
  have tail : blind m (f.mask.getD [] ++ f.opening) = some (f.mask,f.opening) := by
    cases m <;> cases hm : f.mask <;> simp [hm] at mode mask ⊢
    · rfl
    · simp [blind,block_emit mask _]
  simp only [parse,guard,small,src,and_self,if_true,Option.bind_eq_bind]
  simp only [emit,List.append_assoc,tag,block_emit nonce _,block_emit early _,block_emit trace _,
    block_emit aux _,block_emit initial _,len,length,late,block_emit helper _,tail,
    Option.bind_some,min,limit,aligned,pos,size,and_self,if_true]
  rfl

theorem parse_iff {m : Mode} {raw proof : Bytes} {f : Frame} :
    parse m raw proof = some f ↔ proof = emit m raw f ∧ f.Fits m raw := by
  constructor
  · intro ok
    obtain ⟨rfl,rest⟩ := canonical ok
    exact ⟨rfl,rest⟩
  · rintro ⟨rfl,fits⟩
    exact parse_emit fits

#print axioms plain
#print axioms parse_iff
#print axioms padded
#print axioms padded_context
#print axioms canonical
#print axioms linked
end No.GoldProtocol
