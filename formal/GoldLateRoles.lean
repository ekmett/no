import GoldRoleSeparation
import GoldLateReader
import NativeOwnership

/- Byte roles of the late BLAKE3 streams. The native parser already
   checks sizes, row widths, counters and the exact fold boundary.
   Keep the two additional scalar inputs distinct. -/
namespace No.GoldLateRoles
open NativeAddress Encoding

inductive Role where
  | outside (s : Scope) (i : Nat)
  | quotient (table outside claim : Bytes)
  | weight (s : Scope) (claim : Bytes) (i : Nat)
  | extra (table outside rotation claim values : Bytes) (i j : UInt8)
  | fri (s : Scope) (claim : Bytes) (prior : Pairs) (last : Last)

def Role.tag : Role → String
  | .outside .. => "No/trace/open/v1"
  | .quotient .. => "No/audit/masked-quotient/v1"
  | .weight .. => "No/quotient/mix/v2"
  | .extra .. => "No/gold/rotated-columns/v3"
  | .fri .. => "No/fri/radix2/half/v4"

def Role.bytes : Role → Bytes
  | .outside s i => (Address.outside s i).bytes
  | .quotient t u c => "No/audit/masked-quotient/v1".toUTF8.data.toList ++ t ++ u ++ c
  | .weight s c i => (Address.weight s c i).bytes
  | .extra t u rot c v i j =>
    "No/gold/rotated-columns/v3".toUTF8.data.toList ++ t ++ u ++ rot ++ c ++ v ++ [i,j]
  | .fri s c xs z => (Address.fri s c xs z).bytes

def Role.Valid : Role → Prop
  | .outside s i => NativeOwnership.Admitted (.outside s i)
  | .quotient t u c => t.length = 32 ∧ u.length = 32 ∧ c.length = 160
  | .weight s c i => NativeOwnership.Admitted (.weight s c i)
  | .extra t u rot c v i j =>
    t.length = 32 ∧ u.length = 32 ∧ rot.length = 32 ∧ c.length = 160 ∧
      v.length = 96 ∧ i < 3 ∧ j < 3
  | .fri s c xs z => NativeOwnership.Admitted (.fri s c xs z)

def Role.stage : Role → LinkedRetry.Stage
  | .outside .. => .outside
  | .fri _ _ _ (.root _) => .fold .late
  | .fri _ _ _ (.terminal _) => .paths .late
  | _ => .weight .late

def Role.size : Role → Nat
  | .outside .. => 140
  | .quotient .. => 224
  | .weight .. => 297
  | .extra .. => 354
  | .fri _ _ ps _ => 336+64*ps.length

theorem starts_tag (a : Role) : a.tag.toUTF8.data.toList <+: a.bytes := by
  cases a <;> simp only [Role.bytes,Role.tag,Address.bytes,Scope.base,List.append_assoc] <;>
    exact ⟨_,rfl⟩

theorem length {a : Role} (ok : a.Valid) :
    a.bytes.length = a.tag.toUTF8.data.toList.length + a.size := by
  cases a with
  | outside s i =>
    obtain ⟨⟨⟨a,b,c,_,e⟩,_⟩,_⟩ := ok
    simp only [Role.tag,Role.size,Role.bytes,Address.bytes,List.length_append,little_length,
      a,b,c,e]
    rfl
  | quotient t u c =>
    obtain ⟨a,b,d⟩ := ok
    simp only [Role.tag,Role.size,Role.bytes,List.length_append,a,b,d]
  | weight s c i =>
    obtain ⟨⟨⟨a,b,d,_,e⟩,f,_⟩,_⟩ := ok
    simp only [Role.tag,Role.size,Role.bytes,Address.bytes,List.length_append,little_length,
      a,b,d,e,f,List.length_cons,List.length_nil]
    rfl
  | extra t u rot c v i j =>
    obtain ⟨a,b,d,e,f,_⟩ := ok
    simp only [Role.tag,Role.size,Role.bytes,List.length_append,a,b,d,e,f,List.length_cons,List.length_nil]
  | fri s c ps z =>
    obtain ⟨⟨⟨a,b,d,_,e⟩,f,g,h,_⟩,_⟩ := ok
    simp only [Role.tag,Role.size,Role.bytes,Address.bytes,Scope.base,List.length_append,
      little_length,a,b,d,e,f,blocks_length g,h,Nat.mul_comm 64]
    change "No/fri/radix2/half/v4".toUTF8.data.toList.length + 304 + ps.length * 64 + 32 = _
    omega

private instance (a : Role) : Decidable a.Valid := by
  unfold Role.Valid
  cases a with
  | fri _ _ _ last => cases last <;>
      simp only [NativeOwnership.Admitted,Address.Valid,Scope.Valid,Blocks,
        Last.At,NativeOwnership.Size] <;> infer_instance
  | _ => simp only [NativeOwnership.Admitted,Address.Valid,Scope.Valid,
      NativeOwnership.Size] <;> infer_instance

private def unpack (m : Bytes) : Role :=
  if m[3]? = some 97 then
    let (t,b) := (m.drop "No/audit/masked-quotient/v1".toUTF8.data.toList.length).splitAt 32
    let (u,c) := b.splitAt 32
    .quotient t u c
  else if m[3]? = some 103 then
    let (t,b) := (m.drop "No/gold/rotated-columns/v3".toUTF8.data.toList.length).splitAt 32
    let (u,b) := b.splitAt 32
    let (rot,b) := b.splitAt 32
    let (c,b) := b.splitAt 160
    let (v,b) := b.splitAt 96
    .extra t u rot c v (b[0]?.getD 0) (b[1]?.getD 0)
  else
    match NativeOwnership.parse .blake m with
    | some (.outside s i) => .outside s i
    | some (.weight s c i) => .weight s c i
    | some (.fri s c xs z) => .fri s c xs z
    | _ => .quotient [] [] []

def parse (m : Bytes) : Option Role :=
  let a := unpack m
  if a.Valid ∧ a.bytes = m then some a else none

open GoldRoleSeparation

theorem starts (a : Role) : Starts .late a.bytes := by
  refine ⟨a.tag.toUTF8.data.toList,?_,starts_tag a⟩
  cases a <;> simp [tags,Role.tag,tag]

theorem grouped {a : Role} (ok : a.Valid) : Issued .late a.bytes := by
  refine ⟨a.tag.toUTF8.data.toList,?_,starts_tag a,?_⟩
  · cases a <;> simp [tags,Role.tag,tag]
  rw [length ok]
  cases a with
  | fri s c ps z =>
    change (21 + (336 + 64 * ps.length)) % 64 = 37
    omega
  | _ => simp only [Role.tag,Role.size,Framing]; decide

private theorem chunk {x : Bytes} {n : Nat} (len : x.length = n) (y : Bytes) :
    (x ++ y).splitAt n = (x,y) := by
  rw [← len,List.splitAt_eq,List.take_left,List.drop_left]

private theorem unpack_eq {a : Role} (ok : a.Valid) : unpack a.bytes = a := by
  cases a with
  | outside s i =>
    have native : NativeOwnership.parse .blake (Role.outside s i).bytes = some (.outside s i) :=
      NativeOwnership.parse_iff.mpr ⟨ok,rfl,rfl⟩
    rw [unpack,if_neg (by change ¬some (116:UInt8) = some 97; decide),if_neg (by change ¬some (116:UInt8) = some 103; decide),native]
  | weight s c i =>
    have native : NativeOwnership.parse .blake (Role.weight s c i).bytes = some (.weight s c i) :=
      NativeOwnership.parse_iff.mpr ⟨ok,rfl,rfl⟩
    rw [unpack,if_neg (by change ¬some (113:UInt8) = some 97; decide),if_neg (by change ¬some (113:UInt8) = some 103; decide),native]
  | fri s c xs z =>
    have native : NativeOwnership.parse .blake (Role.fri s c xs z).bytes = some (.fri s c xs z) :=
      NativeOwnership.parse_iff.mpr ⟨ok,rfl,rfl⟩
    rw [unpack,if_neg (by change ¬some (102:UInt8) = some 97; decide),if_neg (by change ¬some (102:UInt8) = some 103; decide),native]
  | quotient t u c =>
    obtain ⟨a,b,_⟩ := ok
    rw [unpack,if_pos (by rfl)]
    simp only [Role.bytes,List.append_assoc,List.drop_left,chunk a,chunk b]
  | extra t u rot c v i j =>
    obtain ⟨a,b,d,e,f,_⟩ := ok
    rw [unpack,if_neg (by change ¬some (103:UInt8) = some 97; decide),if_pos (by rfl)]
    simp only [Role.bytes,List.append_assoc,List.drop_left,chunk a,chunk b,chunk d,chunk e,chunk f]
    rfl

theorem parse_iff {m : Bytes} {a : Role} :
    parse m = some a ↔ a.Valid ∧ a.bytes = m := by
  constructor
  · unfold parse
    dsimp only
    split
    · intro eq; cases eq; assumption
    · intro eq; contradiction
  · rintro ⟨ok,rfl⟩
    simp [parse,unpack_eq ok,ok]

theorem unique {a b : Role} (l : a.Valid) (r : b.Valid)
    (eq : a.bytes = b.bytes) : a = b :=
  Option.some.inj ((parse_iff.mpr ⟨l,eq⟩).symm.trans (parse_iff.mpr ⟨r,rfl⟩))

#print axioms grouped
#print axioms unique
end No.GoldLateRoles
