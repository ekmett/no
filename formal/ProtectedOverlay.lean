import ProtectedWire
import ProtectedSuite
import SaltedOracle
import NativeJournal

/- Fix one nonce and tree geometry before sampling the protected leaves.
   The native field can depend on the early root. Its canonical header
   therefore stays inside the oracle key. Only the first 32 output bytes
   of a recognized BLAKE3 message are replaced. -/
namespace No.ProtectedOverlay
open Classical Encoding ProtectedSuite ProtectedWire SaltedBatch SaltedMerkle
noncomputable section

def key (p : Shape) (t : Tree) (i : Nat) (salt : Word) (payload : Bytes) : Key :=
  ⟨(t.tag,i),salt,p.header t ++ payload⟩

-- Quantifying over shapes allows all certified native moduli at once.
-- The shape checks the nonce width and both height bounds. No decoded
-- witness or predicted field choice enters the classifier.
def Names (nonce : Bytes) (l g : Nat) (msg : Bytes) (k : Key) :=
  ∃ p : Shape, p.nonce = nonce ∧ p.l = l ∧ p.g = g ∧
    ∃ t : Tree, ∃ i < 2^p.base.height t.tag, ∃ salt payload,
      msg = p.message t i salt payload ∧ k = key p t i salt payload

private theorem header_length (p q : Shape) (t : Tree) :
    (p.header t).length = (q.header t).length := by
  cases t <;> simp only [Shape.header,MerklePrefix.nativeHeader,GoldMerkle.Code.format,
    List.length_append,little_length]

private theorem role {t u : Tree} (same : [t.tag.stage.toUInt8,t.tag.purpose.toUInt8] =
    [u.tag.stage.toUInt8,u.tag.purpose.toUInt8]) : t = u := by
  cases t <;> cases u <;> first | rfl | contradiction

private theorem fit (p : Shape) {t : Tree} {i : Nat} (hi : i < 2^p.base.height t.tag) :
    i < 256^8 := by
  have bound : p.base.height t.tag ≤ 20 := by
    have := p.native
    have := p.gold
    simp only [Shape.base,ProtectedBatch.schedule]
    split <;> omega
  exact Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.pow_le_pow_right (by decide) bound) (by decide))

variable {nonce m n : Bytes} {l g : Nat} {k j : Key}

theorem functional (a : Names nonce l g m k) (b : Names nonce l g m j) : k = j := by
  obtain ⟨p,hp,_,_,t,i,hi,x,u,rfl,rfl⟩ := a
  obtain ⟨q,hq,_,_,w,r,hr,y,v,eq,rfl⟩ := b
  simp only [Shape.message,leaf,SaltedMerkle.id,hp,hq,List.append_cancel_left_eq] at eq
  obtain ⟨tags,body⟩ := List.append_inj eq (by simp)
  obtain rfl := role (List.append_cancel_left tags)
  obtain ⟨header,tail⟩ := List.append_inj body (header_length p q t)
  obtain ⟨idx,rest⟩ := List.append_inj tail (by simp [little_length])
  have same := congrArg decode idx
  rw [roundtrip (fit p hi),roundtrip (fit q hr)] at same
  obtain ⟨salt,rfl⟩ := List.append_inj rest (by simp [Shape.word,little_length])
  have word := congrArg decode salt
  rw [Shape.word,Shape.word,roundtrip (show x.val < 256^32 from x.isLt),
    roundtrip (show y.val < 256^32 from y.isLt)] at word
  rw [key,key,header,same,Fin.ext word]

-- Conversely, a key cannot patch two distinct byte queries. Header
-- length is fixed by the role, even between different native fields.
theorem injective (a : Names nonce l g m k) (b : Names nonce l g n k) : m = n := by
  obtain ⟨p,hp,_,_,t,i,_,x,u,rfl,rfl⟩ := a
  obtain ⟨q,hq,_,_,w,r,_,y,v,rfl,eq⟩ := b
  simp only [key,Key.mk.injEq,Prod.mk.injEq] at eq
  obtain ⟨⟨tags,rfl⟩,rfl,row⟩ := eq
  have same : t = w := by cases t <;> cases w <;> first | rfl | contradiction
  subst w
  obtain ⟨header,rfl⟩ := List.append_inj row (header_length p q t)
  rw [Shape.message,Shape.message,hp,hq,header]

def lookup (nonce : Bytes) (l g : Nat) (msg : Bytes) : Option Key :=
  if h : ∃ k, Names nonce l g msg k then some h.choose else none

theorem lookup_iff : lookup nonce l g m = some k ↔ Names nonce l g m k := by
  unfold lookup
  split
  next hit =>
    exact ⟨fun h => Option.some.inj h ▸ hit.choose_spec,
      fun h => congrArg some (functional hit.choose_spec h)⟩
  next miss => exact ⟨by simp,fun h => False.elim (miss ⟨_,h⟩)⟩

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
    lookup_iff.mpr ⟨p,rfl,rfl,rfl,t,i,hi,salt,row,rfl,rfl⟩
  simp [install,found,List.take_append,Shape.word,key,little_length]
  exact List.take_of_length_le (by simp [little_length])

theorem outside (base : NativeFri.Suite) (o : SaltedOracle.Oracle)
    (miss : ¬ ∃ k, Names nonce l g m k) (width : Nat) :
    (install base nonce l g o).b3 m width = base.b3 m width := by
  simp [install,lookup,miss]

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

#print axioms functional
#print axioms injective
#print axioms lookup_iff
#print axioms scope
#print axioms fires
#print axioms agrees
#print axioms proper
#print axioms xof
#print axioms suffix
#print axioms parent_eq
#print axioms consistent
end
end No.ProtectedOverlay
