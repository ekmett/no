import ProtectedBatch
import SaltedMerkle

/- The v3 protected batches only. FRI trees and the envelope are separate.
   A lazy ideal leaf table must agree on the addressed leaf preimages.
   No property of a concrete hash is assumed or inferred. -/
namespace No.ProtectedWire
open Encoding SaltedBatch SaltedMerkle Merkle.Batch
open ProtectedBatch (schedule choice)
noncomputable section

def order : List Tree := [.bits,.trace,.aux,.helper,.mask]

theorem tags : order.map Tree.tag = ProtectedBatch.tags := rfl

structure Shape where
  nonce : Bytes
  freshSize : nonce.length = 32
  sel : NativeProjection.Selection
  l : Nat
  g : Nat
  native : l + 2 ≤ 17
  gold : g + 2 ≤ 20

namespace Shape
variable (p : Shape)

abbrev base := schedule p.l p.g
def batch (late early : List Nat) := p.base.select (choice p.l p.g late early)

-- For the cubic cell the column count in the header is one, while
-- its serialized payload contains all three base-field coordinates.
def header : Tree → Bytes
  | .trace => MerklePrefix.nativeHeader p.sel.field.q (p.l+2) 5
  | .aux => MerklePrefix.nativeHeader p.sel.field.q (p.l+2) 4
  | .bits => (GoldMerkle.early.format (p.g+2) (by have := p.gold; omega)).header
  | .helper => (GoldMerkle.late.format (p.g+2) (by have := p.gold; omega)).header
  | .mask => (GoldMerkle.cubic.format (p.g+2) (by have := p.gold; omega)).header

def word (w : Word) := little 32 w.val

def message (t : Tree) (i : Nat) (salt : Word) (row : Bytes) :=
  leaf p.nonce t (p.header t) i (word salt) row

private theorem key {nonce nonce' : Bytes} {t u : Tree}
    (fit : nonce.length = 32) (fit' : nonce'.length = 32)
    (eq : SaltedMerkle.id nonce t = SaltedMerkle.id nonce' u) : nonce = nonce' ∧ t = u := by
  obtain ⟨same,tags⟩ := List.append_inj eq (fit.trans fit'.symm)
  exact ⟨same,by cases t <;> cases u <;> first | rfl | contradiction⟩

private theorem word_unique {x y : Word} (eq : word x = word y) : x = y := by
  have hit := congrArg decode eq
  rw [word,word,roundtrip (show x.val < 256^32 from x.isLt),
    roundtrip (show y.val < 256^32 from y.isLt)] at hit
  exact Fin.ext hit

private theorem index {t : Tree} {i : Nat} (hi : i < 2^p.base.height t.tag) : i < 256^8 := by
  have fit : p.base.height t.tag ≤ 20 := by
    have := p.native
    have := p.gold
    simp only [base,schedule]; split <;> omega
  exact Nat.lt_of_lt_of_le hi <| Nat.le_trans (Nat.pow_le_pow_right (by decide) fit) (by decide)

-- These are injectivity statements about framed inputs, never digests.
theorem address {t u : Tree} {i j : Nat} {a b : Word} {x y : Bytes}
    (hi : i < 2^p.base.height t.tag) (hj : j < 2^p.base.height u.tag)
    (eq : p.message t i a x = p.message u j b y) :
    t = u ∧ i = j ∧ a = b ∧ x = y := by
  simp only [message,leaf,List.append_cancel_left_eq] at eq
  obtain ⟨kt,rest⟩ := List.append_inj eq (by simp [SaltedMerkle.id])
  obtain rfl := (key p.freshSize p.freshSize kt).2
  have h := List.append_cancel_left rest
  obtain ⟨ids,msg⟩ := List.append_inj h (by simp [little_length])
  have ij := congrArg decode ids
  rw [roundtrip (p.index hi),roundtrip (p.index hj)] at ij
  obtain ⟨salt,body⟩ := List.append_inj msg (by simp [word,little_length])
  exact ⟨rfl,ij,word_unique salt,body⟩

theorem node_address {t u : Tree} {a b x y : Word}
    (eq : parent p.nonce t (word a) (word b) = parent p.nonce u (word x) (word y)) :
    t = u ∧ a = x ∧ b = y := by
  unfold parent MerklePrefix.node nodeTag at eq
  obtain ⟨ids,h⟩ := List.append_inj eq (by simp [SaltedMerkle.id])
  obtain ⟨left,right⟩ := List.append_inj h (by simp [word,little_length])
  exact ⟨(key p.freshSize p.freshSize (List.append_cancel_left ids)).2,
    word_unique left,word_unique right⟩

theorem separated (t u : Tree) (i : Nat) (salt : Word) (row left right : Bytes) :
    p.message t i salt row ≠ parent p.nonce u left right := by
  intro eq
  have start := congrArg (List.take 20) eq
  change ("No/gold/salted-row/v3".toUTF8.data.toList.take 20) =
    ("No/gold/salted-node/v3".toUTF8.data.toList.take 20) at start
  exact (by decide : "No/gold/salted-row/v3".toUTF8.data.toList.take 20 ≠
    "No/gold/salted-node/v3".toUTF8.data.toList.take 20) start


variable (hash : Bytes → Bytes) (c : Coins) (w : SaltedBatch.Rows)

-- In the prior experiment c.opened supplies the entire salt tape
-- before the roots. Later only the selected salts travel on the wire.
structure Consistent : Prop where
  leaves : ∀ t i, i < 2^p.base.height t.tag →
    hash (p.message t i (c.opened (t.tag,i)) (w (t.tag,i))) = word (c.labels (t.tag,i))
  nodes : ∀ t x y, hash (parent p.nonce t (word x) (word y)) = word (c.node t.tag x y)

private def real (t : Tree) := digests hash p.nonce t (p.header t) (fun b : Bytes => b)
private def cells (t : Tree) (i : Nat) : Row Bytes :=
  (⟨word (c.opened (t.tag,i)),little_length ..⟩,w (t.tag,i))

private def labels (t : Tag) : Digests (Word × Bytes) Word :=
  ⟨fun a => c.labels (t,a.1),c.node t⟩
private def opened (t : Tag) (i : Nat) := (c.opened (t,i),w (t,i))

private theorem subtree (ok : p.Consistent hash c w) (t : Tree) {start h : Nat}
    (limit : start + 2^h ≤ 2^p.base.height t.tag) :
    Merkle.root (p.real hash t) (segment (cells c w t) start h) =
      word (Merkle.root (labels c t.tag) (segment (opened c w t.tag) start h)) := by
  induction h generalizing start with
  | zero => exact ok.leaves _ _ limit
  | succ h ih =>
    rw [Nat.pow_succ] at limit
    simp only [segment,Merkle.root,ih (start:=start) (by omega),ih (start:=start+2^h) (by omega)]
    simp only [real,digests,word,little_length,true_and,if_true]
    exact ok.nodes _ _ _

private def emitted (pkt : Packet (Row Bytes) Bytes) :=
  (pkt.commitment,encode (fun x => x.1.val ++ x.2) (fun x => x) pkt)

private def symbolic (pkt : Packet (Word × Bytes) Word) :=
  (pkt.commitment,encode (fun x => word x.1 ++ x.2) word pkt)

private def serial (v : Word × Bytes) := (word v.1,v.2)

def send (t : Tree) (ids : List Nat) :=
  (produce (p.real hash t) (cells c w t) (p.base.height t.tag) 2 ids).map emitted

private def image (s : Schedule) (t : Tag) :=
  (produce (labels c t) (opened c w t) (s.height t) (s.skip t) (s.ids t)).map symbolic

private theorem agree (ok : p.Consistent hash c w) (t : Tree) (late early : List Nat) :
    p.send hash c w t ((p.batch late early).ids t.tag) =
      (image c w (p.batch late early) t.tag).map serial := by
  have live : t.tag ∈ (p.batch late early).trees := by
    change t.tag ∈ ProtectedBatch.tags
    cases t <;> decide
  have valid := (p.batch late early).bounded _ live
  have inRange : InRange (p.base.height t.tag) (ordered ((p.batch late early).ids t.tag)) :=
    fun i mem => valid i (mem_ordered.mp mem)
  unfold send image
  rw [packet _ _ _ _ valid]
  change InRange (p.base.height t.tag) _ at valid
  rw [packet _ _ _ _ valid]
  simp only [Option.map_some,Option.some.injEq,serial,emitted,symbolic,encode]
  apply Prod.ext
  · exact p.subtree hash c w ok t (by simp)
  · simp only [List.flatMap_map]
    apply congrArg (List.append _)
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro a mem
    obtain ⟨lo,lt⟩ := route_range inRange 0 a mem
    rw [Nat.zero_add] at lo lt
    apply p.subtree hash c w ok t
    rw [Nat.shiftLeft_eq,← Nat.succ_mul]
    have h := Nat.mul_le_mul_right (2^a.1) lt
    rwa [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt lo)] at h

-- The native and Goldilocks parts are separated by other public framing
-- and FRI bytes. The order of roots differs from the order of openings.
structure Parts where
  roots : List Bytes
  native : Bytes
  gold : Bytes

def assemble : List (Option (Bytes × Bytes)) → Option Parts
  | [some b,some t,some a,some h,some m] =>
    some ⟨[b.1,t.1,a.1,h.1,m.1],t.2 ++ a.2,b.2 ++ h.2 ++ m.2⟩
  | _ => none

def serialize (v : Schedule.View) := assemble (v.map (Option.map serial))

def sendAll (late early : List Nat) :=
  let s := p.batch late early
  assemble (order.map fun t => p.send hash c w t (s.ids t.tag))

-- With no requests the same root is still committed. Authentication
-- contributes no bytes. The admissible FRI draw count is separate.
theorem empty (t : Tree) :
    p.send hash c w t [] =
      some (Merkle.root (p.real hash t) (segment (cells c w t) 0 (p.base.height t.tag)),[]) := by
  have none (n : Nat) : ∀ l, route l n [] = [] := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro l; rw [route]; exact ih (l+1)
  unfold send
  rw [packet _ _ _ _ (by simp [InRange])]
  simp [emitted,encode,show ordered [] = [] by rfl,none]

variable (late early : List Nat)

theorem wire (ok : p.Consistent hash c w) :
    p.sendAll hash c w late early =
      serialize ((p.batch late early).packets c w c.opened) := by
  rw [Schedule.packets_eq _ c w w c.opened (fun _ _ _ => rfl)]
  apply congrArg assemble
  change _ = ((p.batch late early).trees.map (image c w (p.batch late early))).map
    (Option.map serial)
  change _ = ((order.map Tree.tag).map (image c w (p.batch late early))).map
    (Option.map serial)
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun t _ => p.agree hash c w ok t late early)

theorem simulator (ok : p.Consistent hash c w) {v : SaltedBatch.Rows}
    (seen : (p.batch late early).Covers w v) :
    p.sendAll hash c w late early = serialize ((p.batch late early).simulate c v) := by
  rw [p.wire hash c w _ _ ok,Schedule.packets_eq _ _ _ _ _ seen]

-- The typed oracle uses one common prior salt tape. Restricting its
-- address law to the leaf calls made by the trees gives Consistent.
theorem from_real
    (leaves : ∀ (t : Tree) i salt payload, i < 2^p.base.height t.tag →
      hash (p.message t i salt payload) =
        word (p.base.real c w c.opened ⟨(t.tag,i),salt,payload⟩))
    (nodes : ∀ t x y, hash (parent p.nonce t (word x) (word y)) = word (c.node t.tag x y)) :
    p.Consistent hash c w := by
  refine ⟨?_,nodes⟩
  intro t i hi
  have mem : t.tag ∈ p.base.trees := by
    change t.tag ∈ ProtectedBatch.tags
    cases t <;> decide
  have live : p.base.live (t.tag,i) := ⟨mem,hi⟩
  rw [leaves _ _ _ _ hi]
  simp [Schedule.real,Schedule.salt,live]

theorem complete : ∃ result, p.sendAll hash c w late early = some result := by
  have available (t : Tree) :
      ∃ body, p.send hash c w t ((p.batch late early).ids t.tag) = some body := by
    have mem : t.tag ∈ (p.batch late early).trees := by
      change t.tag ∈ ProtectedBatch.tags
      cases t <;> decide
    have good : InRange (p.base.height t.tag) ((p.batch late early).ids t.tag) :=
      (p.batch late early).bounded _ mem
    simp only [send,packet _ _ _ _ good,Option.map_some]
    exact ⟨_,rfl⟩
  obtain ⟨_,b⟩ := available .bits
  obtain ⟨_,t⟩ := available .trace
  obtain ⟨_,a⟩ := available .aux
  obtain ⟨_,h⟩ := available .helper
  obtain ⟨_,m⟩ := available .mask
  simp only [sendAll,order,List.map_cons,List.map_nil,b,t,a,h,m,assemble]
  exact ⟨_,rfl⟩

open ScalarView
open Goldilocks (F)
open GoldCubic (E)
open PrimeField (Residue)
open SaltedBatch.Schedule (Roots Observer)
variable {P : Record.Plan} (script : Script P p.sel F E)
  (lp : Nat → Residue p.sel.field) (gp : Nat → F)
  (policy : Roots → AdaptiveScaled.Policy script.late)
  (weights : Roots → Script.Late p.sel → List E) (ask : Roots → script.Ask)
  (z : List LateMask.Coin → Script.Data F)
  (data : PaddingMask.Schedule.Data (Residue p.sel.field))

def payloadBytes : Tree → Nat
  | .bits => 64
  | .trace => 160
  | .aux => 128
  | .helper => 216
  | .mask => 24

private theorem gold_size {A : Type} (code : GoldMerkle.Code A) (a : A) :
    (code.emit a).length = code.degree*code.width*8 := by
  simp [GoldMerkle.Code.emit,GoldMerkle.Code.repr,Encoding.cells,List.length_flatMap,
    Function.comp_def,two_bytes,little_length,List.map_const',List.sum_replicate_nat]

private theorem aux_size {q : PrimeField.Modulus} (a : GoldRotatedLate.Aux q) :
    (GoldRotatedLate.auxBytes a).length = 128 := by
  let emit := fun x => little 32 (PrimeField.val q x)
  change (emit a.1 ++ [a.2 .x,a.2 .y,a.2 .z].flatMap emit).length = 128
  simp [emit,little_length]

theorem payload_size (x : script.Input) (t : Tree) (i : Nat) :
    (script.committed z data (ProtectedBatch.codec p.sel lp gp) x (t.tag,i)).length =
      payloadBytes t := by
  rcases x with ⟨d,bs,M,draw,m⟩
  cases t with
  | bits => exact gold_size GoldMerkle.early _
  | helper => exact gold_size GoldMerkle.late _
  | mask => exact gold_size GoldMerkle.cubic _
  | aux => exact aux_size _
  | trace =>
    simp [Script.committed,ProtectedBatch.codec,Tree.tag,BatchBytes.rowBytes,little_length,payloadBytes]

-- Use precisely the rows that generated the correlated arithmetic
-- observation. The full native and Goldilocks index lists enter here
-- before the Merkle sender sorts and deduplicates each tree.
theorem disclosure (roots : Roots) (x : script.Input)
    (points : ProtectedBatch.Samples script lp gp policy roots
      (AdaptiveMerkle.emit script policy weights ask z data roots x) p.l p.g late early)
    (ok : p.Consistent hash c (script.committed z data (ProtectedBatch.codec p.sel lp gp) x)) :
    let codec := ProtectedBatch.codec p.sel lp gp
    let obs := AdaptiveMerkle.emit script policy weights ask z data roots x
    p.sendAll hash c (script.committed z data codec x) late early =
      serialize ((p.batch late early).simulate c (Script.read codec obs)) :=
  p.simulator hash c _ late early ok
    (ProtectedBatch.covers script lp gp z data policy roots weights ask x points)

variable {A : Type} {n : Nat}
abbrev Observation (sel : NativeProjection.Selection) := Script.Observation sel F E

-- Index selection may use the public roots and the simulated view,
-- never the salts, authentication paths or external leaf replies.
def select (draw : Roots → Observation p.sel → List Nat × List Nat)
    (roots : Roots) (v : Observation p.sel) :=
  choice p.l p.g (draw roots v).1 (draw roots v).2

def present (see : Roots → Parents → Observation p.sel → Option Parts →
    Schedule.Reads A n) (roots : Roots) : Observer (Observation p.sel) A n :=
  fun parents v packets => see roots parents v (serialize packets)

/-- Fixed field and geometry. The selection and domain hypotheses for
    the underlying row simulation remain explicit. The observer gets
    both protected byte strings and the five roots in commitment order. -/
theorem prior (rand : script.Randomness)
    (draw : Roots → Observation p.sel → List Nat × List Nat)
    (background : Key → Word) (node : Parents)
    (see : Roots → Parents → Observation p.sel → Option Parts → Schedule.Reads A n)
    {raw : List (List LateMask.Coin)} {r : Rows.Witness (MaskedSound.layout P)}
    (honest : script.Represents r data)
    (good : ∀ bs ∈ raw, script.Honest r bs (z bs))
    (near : LateMask.Close 3 p.sel.field.q (raw.map (secret p.sel)) (ReserveView.seeds p.sel.field))
    (points : ∀ roots x, x ∈ script.inputs rand raw →
      let obs := AdaptiveMerkle.emit script policy weights ask z data roots x
      ProtectedBatch.Samples script lp gp policy roots obs p.l p.g
        (draw roots obs).1 (draw roots obs).2) :
    let codec := ProtectedBatch.codec p.sel lp gp
    LateMask.Close 1 (3*p.sel.field.q + 2^256*n)
      (p.base.prior_execution (script.inputs rand raw) (script.committed z data codec)
        (AdaptiveMerkle.emit script policy weights ask z data)
        (p.present see) (p.select draw) background node)
      (p.base.adaptive_model (p.base.draws background node) (AdaptiveMerkle.samples script rand)
        (AdaptiveMerkle.simulate script policy weights ask) (Script.read codec)
        (p.present see) (p.select draw)) := by
  intro codec
  apply p.base.prior _ _ _ _ _ _ _ _ _ _
    (AdaptiveMerkle.arithmetic r script rand policy weights ask z data honest good near)
  intro roots x mem
  exact ProtectedBatch.covers script lp gp z data policy roots weights ask x (points roots x mem)

#print axioms wire
#print axioms simulator
#print axioms empty
#print axioms complete
#print axioms address
#print axioms node_address
#print axioms separated
#print axioms from_real
#print axioms payload_size
#print axioms disclosure
#print axioms prior
end Shape
end
end No.ProtectedWire
