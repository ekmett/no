import GoldPlain
import GoldCRTReader

/- Plain v1 has an authenticated zero native mask, no cubic mask
   and no salts. Exactly one raw member is sent at cap zero. A
   positive cap requires a shared early root and length prefixes. -/
namespace No.GoldPlain
open GoldProtocol GoldCRTPlain Encoding
open MerklePrefix (Pin)
open NativeFri (Suite)

variable {P : Record.Plan} (hash : Suite) (fuel : Nat) (src : Source P)
    (first nonce helper : Pin)

def raw := NativeProjection.digest hash src.text
def compiled (P : Record.Plan) := NativeProjection.digest hash (Compare.render (GoldRequest.ring P))

def start := hash.b3 (preimage .plain P (raw hash src) (compiled hash P) nonce.val first.val) 32

def frame (late : GoldLate.Packet) (opening : Bytes) : Frame :=
  ⟨nonce.val,first.val,late,helper.val,none,opening⟩

private theorem fits {late : GoldLate.Packet} {opening : Bytes} (law : NativeJoint.Xof hash)
    (min : 6*32 ≤ late.proof.length) (aligned : late.proof.length % 32 = 0)
    (trace : late.trace.length = 32) (mask : late.mask.length = 32)
    (initial : late.initial.length = 32) (cap : late.proof.length ≤ 3*2^20)
    (pos : 0 < opening.length) (room : opening.length ≤ 5*2^20-249)
    (eight : opening.length % 8 = 0) :
    (frame first nonce helper late opening).Fits .plain (raw hash src) := by
  have source : (raw hash src).length = 32 := law.size .blake _ _
  refine ⟨?_,source,nonce.property,first.property,trace,mask,initial,cap,aligned,
    helper.property,by simp [frame],by simp [frame],min,pos,eight⟩
  let tag := "NO-GOLD-EXPERIMENT-1".toUTF8.data.toList ++ (0 : UInt8) :: raw hash src
  have hdr : tag.length = 53 := by
    rw [show tag.length = 20 + ((raw hash src).length+1) by
      unfold tag; rw [List.length_append,List.length_cons]; rfl,source]
  let b := tag ++ nonce.val ++ first.val ++ late.trace ++ late.mask ++ late.initial ++
    little 4 late.proof.length ++ late.proof ++ helper.val ++ [] ++ opening
  change b.length ≤ _
  simp only [b,List.length_append,hdr,nonce.property,first.property,trace,mask,initial,
    little_length,helper.property,List.length_nil]
  omega

def keys : GoldTables.Roots := ⟨first,helper,none,none⟩

def result (r : GoldLate.Result) (opening : Bytes) : Result :=
  ⟨P,2^depth P .plain,start hash src first nonce,nonce.val,⟨r,none⟩,first.val,helper.val,
    none,opening⟩

private theorem roots (r : GoldLate.Result) (opening : Bytes) :
    GoldVerifier.roots (result hash src first nonce helper r opening) = some (keys first helper) := by
  let read := fun b : Bytes => if fit : b.length = 32 then some (⟨b,fit⟩ : Pin) else none
  have ok (x : Pin) : read x.val = some x := by simp [read,x.property]
  change (do
    let a ← read first.val
    let b ← read helper.val
    pure (GoldTables.Roots.mk a b none none)) = _
  rw [ok,ok]
  rfl

private theorem shape (r : GoldLate.Result) (opening : Bytes) {s : GoldMix.Spec}
    (bytes : s.bytes = GoldRequest.payload P) :
    GoldVerifier.shape .plain (result hash src first nonce helper r opening) s = true := by
  rw [GoldVerifier.shape,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  refine ⟨bytes,?_⟩
  change 2 ^ depth P .plain = 2 ^ ((max (max s.bytes 231) 231).log2 + 1)
  rw [bytes,Nat.max_eq_left (Nat.le_max_right ..)]
  rfl

variable {late : GoldLate.Packet} {r : GoldLate.Result} {opening : Bytes}
  {spec : GoldMix.Spec} {packet : GoldTables.Packet}

def entry (late : GoldLate.Packet) (r : GoldLate.Result) (opening : Bytes)
    (spec : GoldMix.Spec) (packet : GoldTables.Packet) : Entry :=
  let f := frame first nonce helper late opening
  ⟨emit .plain (raw hash src) f,⟨f,result hash src first nonce helper r opening,
    keys first helper,spec,packet⟩⟩

theorem member (law : NativeJoint.Xof hash)
    (checked : GoldLate.verify hash fuel (raw hash src) (compiled hash P)
      (start hash src first nonce) (GoldRequest.active P) 0 (GoldRequest.payload P) late = some r)
    (request : GoldRequest.derive P 0 r.sel r.transcript = some spec)
    (bytes : spec.bytes = GoldRequest.payload P)
    (early : GoldMix.readChecked hash.b3 0 spec r.context (keys first helper) opening = some packet)
    (min : 6*32 ≤ late.proof.length) (aligned : late.proof.length % 32 = 0)
    (trace : late.trace.length = 32) (mask : late.mask.length = 32)
    (initial : late.initial.length = 32) (cap : late.proof.length ≤ 3*2^20)
    (pos : 0 < opening.length) (room : opening.length ≤ 5*2^20-249)
    (eight : opening.length % 8 = 0) :
    let e := entry hash src first nonce helper late r opening spec packet
    Member hash fuel P src.text e.raw e.view := by
  intro e
  refine ⟨src.parsed,parse_emit (fits hash src first nonce helper law min aligned trace mask
    initial cap pos room eight),src.supported,src.small,?_,rfl,roots ..,request,
    shape hash src first nonce helper r opening bytes,early⟩
  change route hash fuel .plain P (raw hash src) (compiled hash P)
    (start hash src first nonce) nonce.val late = some ⟨r,none⟩
  simp only [route,checked,Option.bind_eq_bind,Option.bind_some]
  rfl

-- Use the public CRT reader's format on both branches. Singletons
-- still need the ordinary verifier's own zero-cap check.
def file (P : Record.Plan) (entries : List Entry) : Bytes :=
  if GoldTrial.cap P = 0 then (entries.head?.map Entry.raw).getD [] else pack entries

theorem verified {entries : List Entry} (batch : Batch hash fuel P src.text
    (pack entries) first entries) (count : entries.length = GoldTrial.cap P + 1) :
    GoldCRTReader.verify hash fuel .plain src.text (file P entries) = true := by
  by_cases zero : GoldTrial.cap P = 0
  · rw [zero] at count
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp count
    rw [GoldCRTReader.raw .plain (.inr ?_),file,if_pos zero]
    · apply (GoldCRTPlain.legacy src.parsed).mpr
      exact ⟨beq_iff_eq.mpr zero,e.view,(batch.checked e List.mem_cons_self).1⟩
    · intro p parsed
      cases Option.some.inj (parsed.symm.trans src.parsed)
      exact zero
  have pos := Nat.pos_of_ne_zero zero
  rw [GoldCRTReader.positive src.parsed pos,file,if_neg zero,
    GoldCRTReader.complete batch pos count]
  rfl

#print axioms member
#print axioms verified
end No.GoldPlain
