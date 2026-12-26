import GoldEarlyRegistry
import GoldRoleSeparation

/- Serialized early addresses for both deployed versions. A complete
   prior fold occupies 32 bytes of root and 24 of cubic response. The
   current request ends in either a root or a terminal, never both. -/
namespace No.GoldEarlyRole
open Encoding
open MerklePrefix (Pin)
open GoldCubic (E)
open GoldFri (Layer)
open GoldMerkle (cubic)
open GoldEarlyAgenda (weightInput foldInput finish pathInput)
open EarlyGeometry (depth outer)

private def utf8 (s : String) := s.toUTF8.data.toList
def agreementTag (masked : Bool) := utf8 (if masked then "No/gold/agreement/v3"
  else "No/gold/agreement/v1")
def friTag := utf8 "No/gold/fri/radix2/half/v1"

structure Seed where
  late : Pin
  helper : Pin
  mask : Option Pin

def Seed.base (s : Seed) : Bytes :=
  agreementTag s.mask.isSome ++ s.late.val ++ s.helper.val ++
    match s.mask with | none => [0] | some m => 1::m.val

inductive Role where
  | weights (s : Seed)
  | context (s : Seed)
  | fold (ctx : Pin) (d : Nat) (past : List Layer) (root : Pin)
  | paths (ctx : Pin) (d : Nat) (ls : List Layer) (terminal : E)

def header (ctx : Pin) (d : Nat) := GoldFri.start ctx.val (2^(d-1)) d

def bytes : Role → Bytes
  | .weights s => s.base ++ utf8 "weights"
  | .context s => s.base ++ utf8 "fri"
  | .fold ctx d past root => foldInput (finish (header ctx d) past) root
  | .paths ctx d ls term => finish (header ctx d) ls ++ cubic.emit term

def Valid : Role → Prop
  | .weights _ | .context _ => True
  | .fold _ d past _ => 9 ≤ d ∧ d ≤ 31 ∧ past.length < d
  | .paths _ d ls _ => 9 ≤ d ∧ d ≤ 31 ∧ ls.length = d

instance (r : Role) : Decidable (Valid r) := by cases r <;> unfold Valid <;> infer_instance

def blocks (ls : List Layer) := ls.flatMap fun x => x.1.val ++ cubic.emit x.2

theorem finish_eq (state : Bytes) (ls : List Layer) :
    finish state ls = state ++ blocks ls := by
  induction ls generalizing state with
  | nil => simp [finish,blocks]
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    simp only [finish,foldInput,ih,blocks,List.flatMap_cons,List.append_assoc]

private theorem cubic_size (c : E) : (cubic.emit c).length = 24 := by
  rw [GoldMerkle.cubic_bytes]
  simp [little_length]

theorem blocks_length (ls : List Layer) : (blocks ls).length = ls.length*56 := by
  induction ls with
  | nil => rfl
  | cons head tail ih =>
    unfold blocks at ih
    rw [blocks,List.flatMap_cons,List.length_append,List.length_append,
      head.1.property,cubic_size,List.length_cons,ih]
    omega

private def pin : BatchBytes.Reader Pin := fun b => do
  let (a,t) ← BatchBytes.block b
  return (NativeMerkle.pin a,t)

private theorem pin_read (a : Pin) (b : Bytes) : pin (a.val ++ b) = some (a,b) := by
  have eq := (BatchBytes.block_iff (x:=a.val) (tail:=b)).mpr ⟨a.property,rfl⟩
  simp [pin,eq,NativeMerkle.pin,a.property]

private def pair : BatchBytes.Reader Layer := fun b => do
  let (a,t) ← pin b
  let (beta,t) ← cubic.read t
  return ((a,beta),t)

private theorem read_blocks (ls : List Layer) (b : Bytes) :
    BatchBytes.many pair ls.length (blocks ls ++ b) = some (ls,b) := by
  induction ls with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨r,c⟩ := head
    have step : pair (blocks ((r,c)::tail) ++ b) = some ((r,c),blocks tail ++ b) := by
      have hit := (cubic.read_iff (x:=c) (tail:=blocks tail ++ b)).mpr rfl
      simp only [blocks] at hit
      simp [pair,blocks,List.append_assoc,pin_read,hit]
    simp [BatchBytes.many,step,ih]

private def readSeed (masked : Bool) (b : Bytes) : Option Role := do
  let (late,b) ← pin b
  let (helper,b) ← pin b
  let _::b := b | failure
  let (mask,suffix) ← if masked then do
      let (root,s) ← pin b
      pure (some root,s)
    else pure (none,b)
  let seed : Seed := ⟨late,helper,mask⟩
  return if suffix = utf8 "weights" then .weights seed else .context seed

private def readFri (b : Bytes) : Option Role := do
  let (ctx,b) ← pin b
  let d := (decode (b.take 8)).log2 - 1
  let body := b.drop 32
  let (past,last) ← BatchBytes.many pair (body.length/56) body
  if last.length = 32 then
    let (root,_) ← pin last
    return .fold ctx d past root
  else
    let (term,_) ← cubic.read last
    return .paths ctx d past term

private def candidate (b : Bytes) : Option Role :=
  if b.take 20 = agreementTag false then readSeed false (b.drop 20)
  else if b.take 20 = agreementTag true then readSeed true (b.drop 20)
  else readFri (b.drop 26)

-- The round-trip check enforces the tag, flag, public constants,
-- canonical field elements, fold count and exact end of the message.
def parse (b : Bytes) : Option Role := do
  let r ← candidate b
  guard (Valid r ∧ bytes r = b)
  return r

private theorem seedTag (v : Bool) (b : Bytes) :
    candidate (agreementTag v ++ b) = readSeed v b := by
  have len : (agreementTag v).length = 20 := by cases v <;> rfl
  have take : (agreementTag v ++ b).take 20 = agreementTag v := by rw [← len,List.take_left]
  have drop : (agreementTag v ++ b).drop 20 = b := by rw [← len,List.drop_left]
  rw [candidate,take,drop]
  cases v
  · exact if_pos rfl
  · rw [if_neg (by decide),if_pos rfl]

private theorem fri_tag (b : Bytes) :
    candidate (friTag ++ b) = readFri b := by
  have len : friTag.length = 26 := rfl
  have take : (friTag ++ b).take 20 = friTag.take 20 :=
    List.take_append_of_le_length (by omega)
  have drop : (friTag ++ b).drop 26 = b := by rw [← len,List.drop_left]
  rw [candidate,take,drop,if_neg (by decide),if_neg (by decide)]

private theorem header_eq (c : Pin) (d : Nat) (b : Bytes) :
    header c d ++ b = friTag ++ (c.val ++
      ((little 8 (4*2^(d-1)) ++ (little 8 512 ++ little 8 (2^32-1) ++
        little 8 (GoldMerkle.value (Goldilocks.radix d)))) ++ b)) := by
  simp only [header,GoldFri.start,friTag,utf8,List.append_assoc]

private theorem recoverDepth {d : Nat} (lo : 9 ≤ d) (hi : d ≤ 31) :
    (decode (little 8 (4*2^(d-1)))).log2 - 1 = d := by
  have eq : 4*2^(d-1) = 2^(d+1) := by
    rw [show d+1 = 2+(d-1) by omega,Nat.pow_add]
  have fit : 2^(d+1) < 256^8 := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (by omega : d+1 ≤ 32)) (by decide)
  rw [eq,roundtrip fit,Nat.log2_two_pow]; omega

private theorem payload (ctx : Pin) (d : Nat) (lo : 9 ≤ d) (hi : d ≤ 31)
    (ls : List Layer) (last : Bytes) (small : last.length < 56) :
    candidate (header ctx d ++ (blocks ls ++ last)) =
      if last.length = 32 then
        (pin last).map fun p => Role.fold ctx d ls p.1
      else (cubic.read last).map fun p => Role.paths ctx d ls p.1 := by
  let suffix := little 8 512 ++ little 8 (2^32-1) ++ little 8 (GoldMerkle.value (Goldilocks.radix d))
  let n := little 8 (4*2^(d-1))
  let b := blocks ls ++ last
  have take : ((n ++ suffix) ++ b).take 8 = n := by
    rw [List.append_assoc,← show n.length = 8 from little_length ..,List.take_left]
  have drop : ((n ++ suffix) ++ b).drop 32 = b := by
    have len : (n ++ suffix).length = 32 := by simp [n,suffix,little_length]
    rw [← len,List.drop_left]
  have size : b.length / 56 = ls.length := by
    unfold b
    rw [List.length_append,blocks_length]; omega
  rw [header_eq,fri_tag,readFri,pin_read]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [take,drop,size,read_blocks]
  simp only [n,recoverDepth lo hi,Option.bind_some]
  split <;> simp [Option.map_eq_bind] <;> rfl

private theorem decode_candidate (r : Role) (valid : Valid r) :
    candidate (bytes r) = some r := by
  cases r with
  | weights s =>
    obtain ⟨late,helper,_|mask⟩ := s <;>
      simp [bytes,Seed.base,List.append_assoc,seedTag,readSeed,pin_read]
  | context s =>
    have ne : utf8 "fri" ≠ utf8 "weights" := by decide
    obtain ⟨late,helper,_|mask⟩ := s <;>
      simp [bytes,Seed.base,List.append_assoc,seedTag,readSeed,pin_read,ne]
  | fold ctx d ls root =>
    obtain ⟨lo,hi,_⟩ := valid
    rw [bytes,foldInput,finish_eq,List.append_assoc,
      payload ctx d lo hi ls root.val (by rw [root.property]; decide),if_pos root.property]
    have got := pin_read root []
    rw [List.append_nil] at got
    rw [got]; rfl
  | paths ctx d ls term =>
    obtain ⟨lo,hi,_⟩ := valid
    rw [bytes,finish_eq,List.append_assoc,
      payload ctx d lo hi ls _ (by rw [cubic_size]; decide),if_neg (by rw [cubic_size]; decide)]
    rw [show cubic.read (cubic.emit term) = some (term,[]) from cubic.read_iff.mpr (by simp)]
    rfl

theorem roundtrip {r : Role} (valid : Valid r) : parse (bytes r) = some r := by
  simp [parse,decode_candidate r valid,valid,guard]

theorem parse_iff {r : Role} {b : Bytes} :
    parse b = some r ↔ Valid r ∧ bytes r = b := by
  constructor
  · intro ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,valid,done⟩ := Option.bind_eq_some_iff.mp ok
    cases done
    simpa [guard] using valid
  · rintro ⟨valid,rfl⟩
    exact roundtrip valid

theorem injective {a b : Role} (va : Valid a) (vb : Valid b)
    (eq : bytes a = bytes b) : a = b :=
  Option.some.inj ((roundtrip va).symm.trans ((congrArg parse eq).trans (roundtrip vb)))

def tag : Role → Bytes
  | .weights s | .context s => agreementTag s.mask.isSome
  | .fold .. | .paths .. => friTag

theorem tagged (r : Role) : tag r <+: bytes r := by
  cases r <;> simp only [tag,bytes,Seed.base,foldInput,finish_eq,List.append_assoc]
  · exact List.prefix_append ..
  · exact List.prefix_append ..
  · rw [header_eq]; exact List.prefix_append ..
  · rw [header_eq]; exact List.prefix_append ..

theorem starts (r : Role) : GoldRoleSeparation.Starts .early (bytes r) := by
  refine ⟨tag r,?_,tagged r⟩
  have hit (masked : Bool) : agreementTag masked ∈ GoldRoleSeparation.tags .early := by
    cases masked <;> decide
  cases r with
  | weights | context => exact hit _
  | fold | paths => exact (by decide : friTag ∈ GoldRoleSeparation.tags .early)

-- The serialized digest starts at offset 20 in agreement requests
-- and 26 in FRI requests. Neither original data nor a padded nonce
-- is a direct field of these shorter inputs.
def parent : Role → Pin
  | .weights s | .context s => s.late
  | .fold ctx .. | .paths ctx .. => ctx

theorem parent_at (r : Role) :
    ((bytes r).drop (tag r).length).take 32 = (parent r).val := by
  cases r with
  | weights s | context s =>
    simp only [tag,bytes,Seed.base,parent,List.append_assoc,List.drop_left]
    conv => lhs; arg 1; rw [← s.late.property]
    rw [List.take_left]
  | fold ctx _ _ _ | paths ctx _ _ _ =>
    simp only [tag,bytes,parent,foldInput,finish_eq,List.append_assoc]
    rw [header_eq,List.drop_left]
    conv => lhs; arg 1; rw [← ctx.property]
    rw [List.take_left]

#print axioms parse_iff
#print axioms injective
#print axioms starts
#print axioms parent_at
end No.GoldEarlyRole
