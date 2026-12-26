import CompareText
import GoldLate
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

def Mode.h : Mode → Nat | .plain => 0 | .padded => 1025
def Mode.r : Mode → Nat | .plain => 0 | .padded => 2048
private def Mode.byte : Mode → UInt8 | .plain => 0 | .padded => 1

structure Frame where
  nonce : Bytes
  early : Bytes
  late : GoldLate.Packet
  helper : Bytes
  mask : Option Bytes
  opening : Bytes

private def header (m : Mode) (sourceDigest : Bytes) :=
  "NO-GOLD-EXPERIMENT-1".toUTF8.data.toList ++ m.byte :: sourceDigest

private def split (n : Nat) : BatchBytes.Reader Bytes := fun b => do
  let x := b.take n
  guard (x.length = n)
  return (x,b.drop n)

private def blind : Mode → BatchBytes.Reader (Option Bytes)
  | .plain => fun b => some (none,b)
  | .padded => fun b => do
    let (root,rest) ← BatchBytes.block b
    return (some root,rest)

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
  guard (n ≤ 3*2^20 ∧ n % 32 = 0)
  let (late,b) ← split n b
  let (helper,b) ← BatchBytes.block b
  let (blind,opening) ← blind m b
  return ⟨nonce,early,⟨trace,mask,initial,late⟩,helper,blind,opening⟩

def total (p : Record.Plan) (m : Mode) := payload p + 192*m.h
def depth (p : Record.Plan) (m : Mode) := (max (total p m) 231 + m.r).log2 + 1

-- All quantities here are public. Retain zero-width coordinates in order.
def preimage (m : Mode) (p : Record.Plan) (sourceDigest compiledDigest nonce early : Bytes) :=
  let d := depth p m
  let n := 2^d
  let coords := coordinates p
  let metadata := [m.h,m.r,total p m,n,4*n,231,8,27,177,512,active p,coords.length]
  let root := PrimeField.val Goldilocks.modulus (Goldilocks.radix (d+1))
  "No/gold/early-masked/v1".toUTF8.data.toList ++ sourceDigest ++ compiledDigest ++ nonce ++
    metadata.flatMap (little 8) ++
    coords.flatMap (fun (i,w) => little 8 i ++ little 8 w) ++
    little 8 root ++ little 8 (2^32-1) ++ early

structure Result where
  plan : Record.Plan
  n : Nat
  pin : Bytes
  late : GoldLate.Result
  early : Bytes
  helper : Bytes
  mask : Option Bytes
  opening : Bytes

def readChecked (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (source : String) (proof : Bytes) : Option Result := do
  let p ← TextRecord.decodePlan source
  let raw := NativeProjection.digest hash source
  let f ← parse m raw proof
  guard (Compare.supported p && zeroCap p)
  guard (total p m + m.r < 2^18)
  let compiled := NativeProjection.digest hash (Compare.render (ring p))
  let pin := hash.b3 (preimage m p raw compiled f.nonce f.early) 32
  let late ← GoldLate.verify hash fuel raw compiled pin (active p) m.h (total p m) f.late
  return ⟨p,2^depth p m,pin,late,f.early,f.helper,f.mask,f.opening⟩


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
    (∀ y ∈ f.mask, y.length = 32) := by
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
  obtain ⟨⟨blind,rest⟩,hb,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp [guard] at limit same size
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
  refine ⟨?_,limit.1,limit.2,nn,ne,nt,nm,ni,size.1,size.2,nh,mode,nb⟩
  simp only [emit,pre,same,en,ee,et,em,ei,el,ep,eh,eb,enc,List.append_assoc]

-- This identifies the selected field and the precise bytes handed to
-- the early checker. It makes no claim about an unverified opening.
theorem linked {hash fuel m source proof r}
    (ok : readChecked hash fuel m source proof = some r) :
    let raw := NativeProjection.digest hash source
    let compiled := NativeProjection.digest hash (Compare.render (ring r.plan))
    TextRecord.decodePlan source = some r.plan ∧ Compare.supported r.plan = true ∧
    zeroCap r.plan = true ∧ total r.plan m + m.r < 2^18 ∧ r.n = 2^depth r.plan m ∧
    NativeProjection.First hash r.pin r.late.sel ∧
    ∃ f, parse m raw proof = some f ∧ proof = emit m raw f ∧
      r.pin = hash.b3 (preimage m r.plan raw compiled f.nonce f.early) 32 ∧
      GoldLate.verify hash fuel raw compiled r.pin (active r.plan) m.h (total r.plan m)
        f.late = some r.late ∧ f.late.context hash r.pin = some r.late.context ∧
      f.early = r.early ∧ f.helper = r.helper ∧ f.mask = r.mask ∧ f.opening = r.opening := by
  obtain ⟨p,decoded,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,supported,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bound,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨late,verified,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [guard] at supported bound
  obtain ⟨chosen,ctx⟩ := GoldLate.pinned verified
  exact ⟨decoded,supported.1,supported.2,bound,rfl,NativeProjection.first chosen,
    f,read,(canonical read).1,rfl,verified,ctx,rfl,rfl,rfl,rfl⟩

#print axioms canonical
#print axioms linked
end No.GoldProtocol
