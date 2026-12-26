import MaskedSound
import SupportFrame

/- Read the physical retained payload and public-support coins once.
   Omitted odd positions are locally zero in the matrix. The header is
   supplied separately by the public statement. -/
namespace No.SupportBody
set_option exponentiation.threshold 512
open RetainedRecord PublicMatrix SupportFrame Encoding
variable {P : Record.Plan} {c : Profile P} {h : Nat} {header b : Bytes}
  {x : Witness (.retained P c) h}

def size (P : Record.Plan) (c : Profile P) (h : Nat) :=
  (widths P c).sum + SupportOpening.draws (.retained P c) h * 64

def read (P : Record.Plan) (c : Profile P) (h : Nat) (header b : Bytes) :
    Option (Witness (.retained P c) h) :=
  (readBody P c (SupportOpening.draws (.retained P c) h) b).map
    fun (r,cs) => witness header r h cs

def body (x : Witness (.retained P c) h) :=
  encodeFor P c.allow c.bytes (Record.values x.record.words) ++
    (packed x).flatMap (fun t => little 64 t.val)

theorem exact_length :
    (read P c h header b).isSome ↔ Valid P ∧ b.length = size P c h := by
  rw [read,Option.isSome_map]
  exact body_length

theorem read_iff :
    read P c h header b = some x ↔
      Valid P ∧ header = x.header ∧ Padded x ∧ body x = b := by
  rw [read,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨r,cs⟩,hit,rfl⟩
    obtain ⟨ok,len,same⟩ := body_iff.mp hit
    refine ⟨ok,rfl,zero_padding _ _ _ _,?_⟩
    rw [body,packed_eq header r len]
    exact same
  · rintro ⟨ok,rfl,pad,rfl⟩
    exact ⟨(x.record,packed x),body_iff.mpr ⟨ok,packed_length x,rfl⟩,witness_packed pad⟩

theorem reconstruct (hit : read P c h header b = some x) :
    reconstructWith P c (b.take (widths P c).sum) = some (x.record.inputs,x.record.words) := by
  obtain ⟨ok,_,_,rfl⟩ := read_iff.mp hit
  have eq := List.take_left
    (l₁:=encodeFor P c.allow c.bytes (Record.values x.record.words))
    (l₂:=(packed x).flatMap fun t => little 64 t.val)
  rw [encode_size] at eq
  rw [body,eq]
  exact x.record.read ok

-- The selector input in the simulation is exactly header ++ body.
theorem prior (hit : read P c h header b = some x) :
    input header (b.take (widths P c).sum) (packed x) = header ++ b := by
  obtain ⟨_,_,eq,_⟩ := priorWith (reconstruct hit)
  rw [input,List.append_assoc,← eq,← (read_iff.mp hit).2.2.2]
  rfl

-- A dense encoding of this same witness exists internally. No external
-- binding premise ever refers to this expanded byte string.
private theorem expanded (hit : read P c h header b = some x) :
    decodeCompact P c h header (compactBody x) = some x :=
  compact_iff.mpr ⟨(read_iff.mp hit).1,(read_iff.mp hit).2.1,rfl⟩

section Sound
open MaskedSound (Correct)
open PrimeField PublicCheck
variable {K A : Type} {key : K} {fixed : K → Bytes → Prop}
  {w : Witness (MaskedSound.layout P) h}

-- One preselection key. At this key tokens must authenticate the
-- scattered evaluation for each physical input fixed by the relation.
def Bound (P : Record.Plan) (h : Nat) (header : Bytes)
    (fixed : K → Bytes → Prop) (key : K) (sel : NativeProjection.Selection)
    (auth : Authenticator (Residue sel.field) K A) : Prop :=
  ∀ bytes w, fixed key (header ++ bytes) →
    read (Compare.compile P) (CompareWidths.profile P) h header bytes = some w →
    MaskedSound.Binding w (encoding sel.field).cast auth key

theorem count {qs : List Nat} (ok : Valid P) (pin : fixed key (header ++ b))
    (hit : read (Compare.compile P) (CompareWidths.profile P) h header b = some w)
    (bad : ¬Correct w) (distinct : qs.Nodup)
    (runs : ∀ q ∈ qs, ∃ (sel : NativeProjection.Selection)
      (auth : Authenticator (Residue sel.field) K A), sel.field.q = q ∧
      Bound P h header fixed key sel auth ∧ MaskedSound.Runs (MaskedSound.layout P) h sel auth key) :
    qs.length ≤ RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) := by
  apply MaskedSound.count ok (expanded hit) bad distinct
  intro q hq
  obtain ⟨sel,auth,eq,bound,frequent⟩ := runs q hq
  exact ⟨sel,eq,K,A,auth,key,bound b w pin hit,frequent⟩

theorem accepted_one (ok : Valid P) (pin : fixed key (header ++ b))
    (hit : read (Compare.compile P) (CompareWidths.profile P) h header b = some w)
    (zero : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) = 0)
    {sel : NativeProjection.Selection} {auth : Authenticator (Residue sel.field) K A}
    (bound : Bound P h header fixed key sel auth)
    (runs : MaskedSound.Runs (MaskedSound.layout P) h sel auth key) :
    Correct w :=
  MaskedSound.accepted_one ok (expanded hit) zero
    (sel:=sel) ⟨K,A,auth,key,bound b w pin hit,runs⟩
end Sound

-- Same bytes as the Rust retained triangle scatter. Full-lane bytes,
-- short bodies and trailing garbage are all rejected by this layout.
#guard Id.run do
  let P := Lowering.compile (Triangle.program 256)
  let ring := Compare.compile P
  let c := CompareWidths.profile P
  let payload : Bytes := [49,0,64,2,6,17,23,0,17,16]
  let b := payload ++ (List.range 20).flatMap fun i => List.replicate 64 (i+1).toUInt8
  let parse := read ring c 2 [42]
  let some w := parse b | return false
  let m := (frame w).read
  return size ring c 1025 == 10 + 394112 && b.length == 1290 &&
    body w == b && w.header == [42] && Record.check ring w.record.inputs &&
    (parse b.tail).isNone && (parse (b ++ [0])).isNone && (parse (compactBody w)).isNone &&
    (List.range 128).all fun i =>
      let lane := match i with
        | 6 | 7 => i+1
        | _ => if 11 ≤ i && i ≤ 16 then i-2
               else if 32 ≤ i && i%32 < 2 then 15+2*(i/32-1)+i%32 else 0
      m (i*128+64) == lane.toUInt8 && m (i*128+127) == lane.toUInt8

-- Wire 2 gets a lane even when zero. Wire 0 has a zero-byte width.
#guard Id.run do
  let P : Record.Plan := ⟨16,[none,some 0,none,some 255,none],
    [.le 0 1,.le 2 3,.add 0 2 4,.eq 4 2]⟩
  let coins := (List.range 7).flatMap fun i => List.replicate 64 (i+1).toUInt8
  return ([0,255] : Bytes).all fun byte => Id.run do
    let some w := read P (.honest P) 1 [] (byte::coins) | return false
    let m := (frame w).read
    return m 64 == 0 && m 256 == byte && m 320 == 4 && m 1024 == 1 && m 1088 == 5 &&
      body w == (byte::coins)

#print axioms exact_length
#print axioms read_iff
#print axioms reconstruct
#print axioms prior
#print axioms count
#print axioms accepted_one
end No.SupportBody
