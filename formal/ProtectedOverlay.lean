import ProtectedWire
import ProtectedSuite
import SaltedOracle
import NativeJournal

/- Fix one nonce and tree geometry before sampling the protected leaves.
   The native field can depend on the early root. Its canonical header
   therefore stays inside the oracle key. Only the first 32 output bytes
   of a recognized BLAKE3 message are replaced. -/
namespace No.ProtectedOverlay
open Encoding ProtectedSuite ProtectedWire SaltedBatch SaltedMerkle

def key (p : Shape) (t : Tree) (i : Nat) (salt : Word) (payload : Bytes) : Key :=
  ⟨(t.tag,i),salt,p.header t ++ payload⟩

-- Address decoding is purely syntactic. The entire 32-byte native
-- modulus remains in the typed key. Certification belongs to selection.
structure Frame where
  nonce : Bytes
  freshSize : nonce.length = 32
  q : Word
  l : Nat
  g : Nat
  native : l+2 ≤ 17
  gold : g+2 ≤ 20

namespace Frame
variable (p : Frame)
abbrev base := ProtectedBatch.schedule p.l p.g
def header : Tree → Bytes
  | .trace => MerklePrefix.nativeHeader p.q.val (p.l+2) 5
  | .aux => MerklePrefix.nativeHeader p.q.val (p.l+2) 4
  | .bits => (GoldMerkle.early.format (p.g+2) (by have := p.gold; omega)).header
  | .helper => (GoldMerkle.late.format (p.g+2) (by have := p.gold; omega)).header
  | .mask => (GoldMerkle.cubic.format (p.g+2) (by have := p.gold; omega)).header

def message (t : Tree) (i : Nat) (salt : Word) (row : Bytes) :=
  leaf p.nonce t (p.header t) i (Shape.word salt) row

def typed (t : Tree) (i : Nat) (salt : Word) (row : Bytes) : Key :=
  ⟨(t.tag,i),salt,p.header t ++ row⟩

def ofShape (q : Shape) : Frame :=
  ⟨q.nonce,q.freshSize,⟨q.sel.field.q,Nat.lt_trans
    (PrimeCheck.range (PrimeCheck.test_iff.mp q.sel.passed).1).2.1 (by decide)⟩,
    q.l,q.g,q.native,q.gold⟩
end Frame

def Names (nonce : Bytes) (l g : Nat) (msg : Bytes) (k : Key) :=
  ∃ p : Frame, p.nonce = nonce ∧ p.l = l ∧ p.g = g ∧
    ∃ t : Tree, ∃ i < 2^p.base.height t.tag, ∃ salt payload,
      msg = p.message t i salt payload ∧ k = p.typed t i salt payload

private theorem header_length (p q : Frame) (t : Tree) :
    (p.header t).length = (q.header t).length := by
  cases t <;> simp only [Frame.header,MerklePrefix.nativeHeader,GoldMerkle.Code.format,
    List.length_append,little_length]

private theorem fit (p : Frame) {t : Tree} {i : Nat} (hi : i < 2^p.base.height t.tag) :
    i < 256^8 := by
  have bound : p.base.height t.tag ≤ 20 := by
    have := p.native
    have := p.gold
    simp only [Frame.base,ProtectedBatch.schedule]
    split <;> omega
  exact Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.pow_le_pow_right (by decide) bound) (by decide))

variable {nonce m n : Bytes} {l g : Nat} {k j : Key}

-- Conversely, a key cannot patch two distinct byte queries. Header
-- length is fixed by the role, even between different native fields.
theorem injective (a : Names nonce l g m k) (b : Names nonce l g n k) : m = n := by
  obtain ⟨p,hp,_,_,t,i,_,x,u,rfl,rfl⟩ := a
  obtain ⟨q,hq,_,_,w,r,_,y,v,rfl,eq⟩ := b
  simp only [Frame.typed,Key.mk.injEq,Prod.mk.injEq] at eq
  obtain ⟨⟨tags,rfl⟩,rfl,row⟩ := eq
  have same : t = w := by cases t <;> cases w <;> first | rfl | contradiction
  subst w
  obtain ⟨header,rfl⟩ := List.append_inj row (header_length p q t)
  rw [Frame.message,Frame.message,hp,hq,header]


private def readWord (bs : Bytes) : Word := Fin.ofNat (2^256) (decode (bs.take 32))

private theorem word_ok (w : Word) (tail : Bytes) :
    readWord (Shape.word w ++ tail) = w := by
  have width : (Shape.word w).length = 32 := little_length ..
  have take : (Shape.word w ++ tail).take 32 = Shape.word w :=
    width ▸ List.take_left
  apply Fin.ext
  rw [readWord,take,Shape.word,roundtrip (show w.val < 256^32 from w.isLt),
    Fin.val_ofNat,Nat.mod_eq_of_lt w.isLt]

private abbrev magic := "No/gold/salted-row/v3".toUTF8.data.toList
private abbrev nativeTag := "No/merkle/row/v1".toUTF8.data.toList

private def tree : Bytes → Tree
  | 1::0::_ => .trace
  | 1::1::_ => .aux
  | 2::0::_ => .helper
  | 2::1::_ => .mask
  | _ => .bits

private theorem tree_ok (t : Tree) (tail : Bytes) :
    tree (t.tag.stage.toUInt8 :: t.tag.purpose.toUInt8 :: tail) = t := by
  cases t <;> rfl

private abbrev Good (nonce : Bytes) (l g : Nat) :=
  nonce.length = 32 ∧ l+2 ≤ 17 ∧ g+2 ≤ 20

private def frame (nonce : Bytes) (l g : Nat) (ok : Good nonce l g) (body : Bytes) : Frame :=
  ⟨nonce,ok.1,readWord (body.drop nativeTag.length),l,g,ok.2.1,ok.2.2⟩

private theorem header_ok (p : Frame) (t : Tree) (tail : Bytes) :
    (frame p.nonce p.l p.g ⟨p.freshSize,p.native,p.gold⟩
      (p.header t ++ tail)).header t = p.header t := by
  have read (cols : Nat) :
      readWord ((MerklePrefix.nativeHeader p.q.val (p.l + 2) cols ++ tail).drop nativeTag.length) =
        p.q := by
    change readWord ((nativeTag ++ (Shape.word p.q ++ _)) ++ _ |>.drop nativeTag.length) = _
    rw [List.append_assoc,List.drop_left,List.append_assoc,word_ok]
  cases t <;> simp only [Frame.header,frame,read]

private theorem front (p : Frame) (t : Tree) (i : Nat) (s : Word) (row : Bytes) :
    p.message t i s row = p.message t i s [] ++ row := by
  simp only [Frame.message,leaf,List.append_nil,List.append_assoc]

-- Parse only the fixed-width fields. A final prefix check covers
-- malformed tags, truncated headers and any noncanonical encoding.
private def parse (p : Frame) (t : Tree) (body msg : Bytes) : Option Key :=
  let coords := body.drop (p.header t).length
  let i := decode (coords.take 8)
  let s := readWord (coords.drop 8)
  let pre := p.message t i s []
  if i < 2^p.base.height t.tag ∧ pre.isPrefixOf msg then
    some (p.typed t i s (msg.drop pre.length))
  else none

private theorem parse_hit (p : Frame) (t : Tree) (body : Bytes)
    (ok : parse p t body m = some k) : Names p.nonce p.l p.g m k := by
  unfold parse at ok
  dsimp only at ok
  split at ok
  · rename_i yes
    obtain ⟨hi,matched⟩ := yes
    obtain ⟨payload,rfl⟩ := List.isPrefixOf_iff_prefix.mp matched
    rw [List.drop_left] at ok
    exact ⟨p,rfl,rfl,rfl,t,_,hi,_,payload, (front p t _ _ payload).symm,
      (Option.some.inj ok).symm⟩
  · contradiction

private theorem parse_ok (p : Frame) (t : Tree) (s : Word) (row : Bytes) {i : Nat}
    (hi : i < 2^p.base.height t.tag) :
    parse p t (p.header t ++ (little 8 i ++ (Shape.word s ++ row))) (p.message t i s row) =
      some (p.typed t i s row) := by
  have cut (tail : Bytes) : (little 8 i ++ tail).take 8 = little 8 i ∧
      (little 8 i ++ tail).drop 8 = tail :=
    ⟨little_length 8 i ▸ List.take_left,little_length 8 i ▸ List.drop_left⟩
  unfold parse
  dsimp only
  rw [List.drop_left,(cut _).1,(cut _).2,word_ok,roundtrip (fit p hi)]
  have hit : (p.message t i s []).isPrefixOf (p.message t i s row) :=
    List.isPrefixOf_iff_prefix.mpr ⟨_,(front ..).symm⟩
  rw [if_pos ⟨hi,hit⟩,front p t i s row,List.drop_left]

def lookup (nonce : Bytes) (l g : Nat) (msg : Bytes) : Option Key :=
  if ok : Good nonce l g then
    let tags := (msg.drop magic.length).drop nonce.length
    let body := tags.drop 2
    parse (frame nonce l g ok body) (tree tags) body msg
  else none

private theorem full (p : Frame) (t : Tree) (s : Word) (row : Bytes) {i : Nat}
    (hi : i < 2^p.base.height t.tag) :
    lookup p.nonce p.l p.g (p.message t i s row) = some (p.typed t i s row) := by
  let ok : Good p.nonce p.l p.g := ⟨p.freshSize,p.native,p.gold⟩
  let tail := little 8 i ++ (Shape.word s ++ row)
  let body := p.header t ++ tail
  let f := frame p.nonce p.l p.g ok body
  have h : f.header t = p.header t := header_ok p t tail
  have tags : ((p.message t i s row).drop magic.length).drop p.nonce.length =
      t.tag.stage.toUInt8 :: t.tag.purpose.toUInt8 :: body := by
    change ((magic ++ ((p.nonce ++ _) ++ body)).drop magic.length).drop p.nonce.length = _
    rw [List.drop_left,List.append_assoc,List.drop_left]
    rfl
  have parsed := parse_ok f t s row (i:=i) hi
  have equal : f.message t i s row = p.message t i s row := by
    rw [Frame.message,Frame.message,h]; rfl
  have keyEq : f.typed t i s row = p.typed t i s row := by
    rw [Frame.typed,Frame.typed,h]
  rw [h,equal,keyEq] at parsed
  rw [lookup,dif_pos ok,tags]
  simp only [tree_ok]
  exact parsed

theorem lookup_iff : lookup nonce l g m = some k ↔ Names nonce l g m k := by
  constructor
  · intro hit
    unfold lookup at hit
    split at hit
    · exact parse_hit _ _ _ hit
    · contradiction
  · rintro ⟨p,rfl,rfl,rfl,t,i,hi,s,row,rfl,rfl⟩
    exact full p t s row hi

theorem functional (a : Names nonce l g m k) (b : Names nonce l g m j) : k = j :=
  Option.some.inj ((lookup_iff.mpr a).symm.trans (lookup_iff.mpr b))

theorem same_nonce {other : Bytes} {l' g' : Nat} {k' : Key}
    (left : lookup nonce l g m = some k) (right : lookup other l' g' m = some k') :
    nonce = other := by
  obtain ⟨a,na,_,_,ta,r,_,sa,va,ha,_⟩ := lookup_iff.mp left
  obtain ⟨b,nb,_,_,tb,t,_,sb,vb,hb,_⟩ := lookup_iff.mp right
  have eq := ha.symm.trans hb
  simp only [Frame.message,leaf,List.append_cancel_left_eq] at eq
  have key := (List.append_inj eq (by simp [SaltedMerkle.id,a.freshSize,b.freshSize])).1
  exact na.symm.trans ((List.append_inj key (a.freshSize.trans b.freshSize.symm)).1.trans nb)

-- All certified shapes have exactly the original message and key.
-- The raw observer cannot tell which auxiliary certificate was used.
theorem honest (p : Shape) (t : Tree) (i : Nat) (s : Word) (row : Bytes)
    (hi : i < 2^p.base.height t.tag) :
    lookup p.nonce p.l p.g (p.message t i s row) = some (key p t i s row) := by
  have found := full (Frame.ofShape p) t s row (i:=i) hi
  cases t <;> exact found

def install (base : NativeFri.Suite) (nonce : Bytes) (l g : Nat) (o : SaltedOracle.Oracle) :
    NativeFri.Suite where
  shake := base.shake
  b3 m n := match lookup nonce l g m with
    | none => base.b3 m n
    | some k => (Shape.word (o k) ++ (base.b3 m n).drop 32).take n

theorem fires (base : NativeFri.Suite) (p : Shape) (o : SaltedOracle.Oracle)
    (t : Tree) (salt : Word) (row : Bytes) {i : Nat} (hi : i < 2^p.base.height t.tag) :
    (install base p.nonce p.l p.g o).b3 (p.message t i salt row) 32 =
      Shape.word (o ⟨(t.tag,i),salt,p.header t ++ row⟩) := by
  have found : lookup p.nonce p.l p.g (p.message t i salt row) =
      some (key p t i salt row) :=
    honest p t i salt row hi
  simp [install,found,List.take_append,Shape.word,key,little_length]
  exact List.take_of_length_le (by simp [little_length])

theorem outside (base : NativeFri.Suite) (o : SaltedOracle.Oracle)
    (miss : ¬ ∃ k, Names nonce l g m k) (width : Nat) :
    (install base nonce l g o).b3 m width = base.b3 m width := by
  cases hit : lookup nonce l g m with
  | none => simp [install,hit]
  | some k => exact False.elim (miss ⟨k,lookup_iff.mp hit⟩)

theorem agrees (base : NativeFri.Suite) (nonce : Bytes) (l g : Nat) (o : SaltedOracle.Oracle) :
    Agrees base (install base nonce l g o) := by
  refine ⟨rfl,fun msg n safe => outside _ _ (fun h => safe ?_) n⟩
  obtain ⟨_,p,_,_,_,t,i,_,s,r,rfl,_⟩ := h
  exact List.prefix_append _ _

theorem length (base : NativeFri.Suite) (nonce : Bytes) (l g : Nat) (o : SaltedOracle.Oracle)
    (law : ∀ m n, (base.b3 m n).length = n) (msg : Bytes) (n : Nat) :
    ((install base nonce l g o).b3 msg n).length = n := by
  simp only [install]
  split
  · exact law _ _
  · rw [List.length_take,List.length_append,Shape.word,little_length,List.length_drop,law]
    omega

theorem xof (base : NativeFri.Suite) (nonce : Bytes) (l g : Nat) (o : SaltedOracle.Oracle)
    (law : NativeJoint.Xof base) : NativeJoint.Xof (install base nonce l g o) := by
  constructor
  · rintro (_|_) msg n
    · exact length base nonce l g o (law.size .blake) msg n
    · exact law.size .shake msg n
  · rintro (_|_) msg i j le
    · have coherent : (base.b3 msg j).take i = base.b3 msg i := law.coherent .blake msg i j le
      simp only [NativeJoint.stream, install]
      split
      · exact coherent
      · rw [List.take_take,Nat.min_eq_left le,← coherent,List.drop_take,
          List.take_append,List.take_append,List.take_take,Shape.word,little_length,
          Nat.min_self]
    · exact law.coherent .shake msg i j le

theorem scope (hit : lookup nonce l g m = some k) :
    nonce.length = 32 ∧ l+2 ≤ 17 ∧ g+2 ≤ 20 ∧
      (ProtectedBatch.schedule l g).live k.site := by
  obtain ⟨p,rfl,rfl,rfl,t,i,hi,s,r,rfl,rfl⟩ := lookup_iff.mp hit
  refine ⟨p.freshSize,p.native,p.gold,?_,hi⟩
  change t.tag ∈ ProtectedBatch.tags
  cases t <;> decide

-- A 32-byte digest interface suffices when no longer reads are made.
theorem proper (base : NativeFri.Suite) (nonce : Bytes) (l g : Nat) (o : SaltedOracle.Oracle)
    (law : NativeMerkle.Proper base) : NativeMerkle.Proper (install base nonce l g o) := by
  intro msg
  simp only [install]
  split
  · exact law msg
  · rw [List.length_take,List.length_append,Shape.word,little_length]
    omega

-- All bytes after the sampled digest are taken from the same
-- underlying XOF request, even for recognized protected inputs.
theorem suffix (base : NativeFri.Suite) (nonce : Bytes) (l g : Nat) (o : SaltedOracle.Oracle)
    (law : NativeJoint.Xof base) (msg : Bytes) (n : Nat) :
    ((install base nonce l g o).b3 msg n).drop 32 = (base.b3 msg n).drop 32 := by
  have size : (base.b3 msg n).length = n := law.size .blake msg n
  simp only [install]
  split
  · rfl
  next k _ =>
    have drop : (Shape.word (o k) ++ (base.b3 msg n).drop 32).drop 32 =
        (base.b3 msg n).drop 32 := by
      simpa only [Shape.word,little_length] using
        (List.drop_left (l₁:=Shape.word (o k)) (l₂:=(base.b3 msg n).drop 32))
    rw [List.drop_take,drop,List.take_of_length_le (by simp [size])]

theorem parent_eq (base : NativeFri.Suite) (nonce : Bytes) (l g : Nat) (o : SaltedOracle.Oracle)
    (t : Tree) (left right : Bytes) (n : Nat) :
    (install base nonce l g o).b3 (SaltedMerkle.parent nonce t left right) n =
      base.b3 (SaltedMerkle.parent nonce t left right) n := by
  unfold SaltedMerkle.parent MerklePrefix.node nodeTag
  rw [List.append_assoc]
  exact (agrees base nonce l g o).tagged "No/gold/salted-node/v3" (by unfold Reserved; decide) _ _

-- The causal oracle needs to agree only at occupied leaves. The parent
-- labels still describe calls on the original suite, at every tree ID.
theorem consistent (base : NativeFri.Suite) (p : Shape) (o : SaltedOracle.Oracle)
    (c : Coins) (w : SaltedBatch.Rows)
    (leaves : ∀ t i, i < 2^p.base.height t.tag →
      o (key p t i (c.opened (t.tag,i)) (w (t.tag,i))) = c.labels (t.tag,i))
    (nodes : ∀ t x y, base.b3 (parent p.nonce t (Shape.word x) (Shape.word y)) 32 =
      Shape.word (c.node t.tag x y)) :
    p.Consistent (fun msg => (install base p.nonce p.l p.g o).b3 msg 32) c w := by
  constructor
  · intro t i hi
    rw [fires base p o t _ _ hi]
    exact congrArg Shape.word (leaves t i hi)
  · intro t x y
    rw [parent_eq,nodes]

-- A syntactic native header may even carry an uncertified modulus.
-- Every role still checks the nonce, height and absolute index.
#guard
  let p : Frame := ⟨List.replicate 32 3,rfl,2,3,5,by decide,by decide⟩
  let read := lookup p.nonce p.l p.g
  ProtectedWire.order.all fun t =>
    let n := 2^p.base.height t.tag
    let m := p.message t (n-1) 7 [8,9]
    (match read m with
     | some k => k.site == (t.tag,n-1) && k.salt == 7 && k.row == p.header t ++ [8,9]
     | none => false) &&
    (read (p.message t n 7 [])).isNone && (read (m.drop 1)).isNone &&
    (lookup (List.replicate 32 0) p.l p.g m).isNone

#print axioms functional
#print axioms injective
#print axioms lookup_iff
#print axioms scope
#print axioms honest
#print axioms same_nonce
#print axioms fires
#print axioms agrees
#print axioms proper
#print axioms xof
#print axioms suffix
#print axioms parent_eq
#print axioms consistent
end No.ProtectedOverlay
