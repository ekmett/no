import ProtectedOracle
import SimulationStep

/- Five salted v3 commitments. The bits root is computed before the
   selected field is known. For openings, reduce just the missing
   subtrees with the original salts and absolute leaf indices. -/
namespace No.GoldPaddedTrees
open Encoding ProtectedPrefix
open ProtectedCausal (base)
open NativeProjection (Selection)
open SaltedBatch (Salts Coins Word)
open SaltedBatch.Schedule (Roots View)
open SaltedMerkle (Tree)
open ProtectedOracle (parents)
open GoldEnvelope (geometry)

private def header (q h : Nat) : Tree → Bytes
  | .bits => (GoldMerkle.early.format (min h 32) (Nat.min_le_right ..)).header
  | .trace => MerklePrefix.nativeHeader q h 5
  | .aux => MerklePrefix.nativeHeader q h 4
  | .helper => (GoldMerkle.late.format (min h 32) (Nat.min_le_right ..)).header
  | .mask => (GoldMerkle.cubic.format (min h 32) (Nat.min_le_right ..)).header

private def digest (p : Prefix) (msg : Bytes) : Word :=
  Fin.ofNat (2^256) (decode (p.hash.b3 msg 32))

private def label (p : Prefix) (q h : Nat) (salts : Salts) (t : Tree)
    (row : Nat → Bytes) (i : Nat) : Word :=
  if i < 2^h then
    digest p (SaltedMerkle.leaf p.nonce t (header q h t) i (word (salts (t.tag,i))) (row i))
  else 0

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (salts : Salts)
    (t : Tree) (row : Nat → Bytes) (rows : SaltedBatch.Rows)

private def reduce (q h : Nat) :=
  (SimulationStep.reduce (parents p) (fun a => label p q h salts t row a.2) t.tag 0 h).1

def bits := reduce p salts .bits row 0 (gold P + 2)

def root := reduce p salts t row sel.field.q ((base P).height t.tag)

theorem bits_eq : bits p P salts row = root p P sel salts .bits row := rfl

-- Close over the two heights once. In particular, do not recompute
-- the plan's retained layout at each hash call.
def coins : Coins :=
  let l := height P + 2
  let g := gold P + 2
  let atTree := fun h (t : Tree) => label p sel.field.q h salts t (fun i => rows (t.tag,i))
  let labels : Salts := fun (tag,i) => match tag.stage,tag.purpose with
    | 0,0 => atTree g .bits i
    | 1,0 => atTree l .trace i
    | 1,1 => atTree l .aux i
    | 2,0 => atTree g .helper i
    | 2,1 => atTree g .mask i
    | _,_ => 0
  ⟨salts,labels,fun _ => 0,parents p⟩

def roots : Roots :=
  ProtectedWire.order.map fun t => root p P sel salts t (fun i => rows (t.tag,i))

def packetsAt (rs : Roots) (late early : List Nat) : View :=
  let ids := ProtectedBatch.choice (height P) (gold P) late early
  SimulationStep.packets (parents p) (coins p P sel salts rows).labels
    ((base P).select ids) rs salts rows

def packets (late early : List Nat) : View :=
  packetsAt p P sel salts rows (roots p P sel salts rows) late early

private theorem at_tree (i : Nat) :
    (coins p P sel salts rows).labels (t.tag,i) =
      label p sel.field.q ((base P).height t.tag) salts t (fun j => rows (t.tag,j)) i := by
  cases t <;> rfl

theorem root_eq :
    root p P sel salts t (fun j => rows (t.tag,j)) =
      ProtectedSelection.labelRoot (base P) (coins p P sel salts rows).labels (parents p) t.tag := by
  unfold root reduce
  rw [SimulationStep.reduce_eq]
  exact ProtectedSelection.root_eq (s:=base P)
    (labels:=fun a => label p sel.field.q ((base P).height t.tag)
      salts t (fun j => rows (t.tag,j)) a.2)
    (other:=(coins p P sel salts rows).labels) (parents p) t.tag
    (fun i _ => (at_tree p P sel salts t rows i).symm)

theorem roots_eq :
    roots p P sel salts rows =
      (base P).roots (coins p P sel salts rows).labels (coins p P sel salts rows).node := by
  unfold roots
  change _ = (ProtectedWire.order.map Tree.tag).map
    (ProtectedSelection.labelRoot (base P) (coins p P sel salts rows).labels (parents p))
  rw [List.map_map]
  exact List.map_congr_left (fun t _ => root_eq p P sel salts t rows)

variable (nonce : p.nonce.length = 32) (lim : ProtectedSetup.Limits P)

private theorem header_eq :
    header sel.field.q ((base P).height t.tag) t = (geometry p sel nonce lim).header t := by
  have cap : gold P + 2 ≤ 32 := Nat.le_trans (geometry p sel nonce lim).gold (by decide)
  cases t <;> first | rfl |
    simp [header,base,ProtectedBatch.schedule,Tree.tag,Nat.min_eq_left cap] <;> rfl

theorem consistent (proper : NativeMerkle.Proper p.hash) :
    (geometry p sel nonce lim).Consistent (fun m => p.hash.b3 m 32) (coins p P sel salts rows) rows := by
  refine ⟨?_,ProtectedOracle.parent proper⟩
  intro t i hi
  change i < 2^(base P).height t.tag at hi
  rw [at_tree,label,if_pos hi,header_eq p P sel t nonce lim]
  let shape := geometry p sel nonce lim
  let msg := shape.message t i (salts (t.tag,i)) (rows (t.tag,i))
  have len : (p.hash.b3 msg 32).length = 32 := proper _
  have small : decode (p.hash.b3 msg 32) < 2^256 := by
    have bound := decode_lt (p.hash.b3 msg 32)
    rw [len] at bound
    exact bound
  change p.hash.b3 msg 32 = little 32 (decode (p.hash.b3 msg 32) % 2^256)
  rw [Nat.mod_eq_of_lt small]
  exact (show little 32 (decode (p.hash.b3 msg 32)) = p.hash.b3 msg 32 by
    simpa only [len] using little_decode (p.hash.b3 msg 32)).symm

theorem pinned :
    roots p P sel salts rows =
      (geometry p sel nonce lim).base.commit (coins p P sel salts rows) rows salts := by
  rw [SaltedBatch.Schedule.commit_eq]
  exact roots_eq p P sel salts rows

theorem packets_eq (late early : List Nat)
    (nonce : p.nonce.length = 32) (lim : ProtectedSetup.Limits P) :
    packets p P sel salts rows late early =
      ((geometry p sel nonce lim).batch late early).packets
        (coins p P sel salts rows) rows (coins p P sel salts rows).opened := by
  let s := (geometry p sel nonce lim).batch late early
  rw [packets,roots_eq,SaltedBatch.Schedule.packets_eq _ _ _ rows _ (fun _ _ _ => rfl)]
  exact SimulationStep.packets_eq (parents p) (coins p P sel salts rows).labels
    s salts rows (fun _ => 0)

-- The staged writer can reuse the roots already absorbed into its
-- challenge inputs. The proof of equality is a premise of this shortcut.
theorem packetsAt_eq (rs : Roots) (late early : List Nat)
    (nonce : p.nonce.length = 32) (lim : ProtectedSetup.Limits P)
    (same : rs = roots p P sel salts rows) :
    packetsAt p P sel salts rows rs late early =
      ((geometry p sel nonce lim).batch late early).packets
        (coins p P sel salts rows) rows salts := by
  rw [same]
  exact packets_eq p P sel salts rows late early nonce lim

theorem wire (late early : List Nat)
    (nonce : p.nonce.length = 32) (lim : ProtectedSetup.Limits P)
    (proper : NativeMerkle.Proper p.hash) :
    ProtectedWire.Shape.serialize (packets p P sel salts rows late early) =
      (geometry p sel nonce lim).sendAll (fun m => p.hash.b3 m 32)
        (coins p P sel salts rows) rows late early := by
  rw [packets_eq p P sel salts rows late early nonce lim,
    ProtectedWire.Shape.wire _ _ _ _ _ _ (consistent p P sel salts rows nonce lim proper)]

-- The same parent operation and salted leaf digests determine
-- all five roots, independently of reads on other hash inputs.
theorem hashes_eq {p q : Prefix} (node : parents p = parents q)
    (leaf : ∀ t hdr i salt data, p.hash.b3 (SaltedMerkle.leaf p.nonce t hdr i salt data) 32 =
      q.hash.b3 (SaltedMerkle.leaf q.nonce t hdr i salt data) 32) :
    bits p = bits q ∧ root p = root q := by
  have same (z : Salts) (u : Tree) (f : Nat → Bytes) (mod height : Nat) :
      reduce p z u f mod height = reduce q z u f mod height := by
    have eq : label p mod height z u f = label q mod height z u f := by
      funext i
      unfold label
      split
      · unfold digest
        rw [leaf]
      · rfl
    unfold reduce
    rw [eq,node]
  constructor
  · funext _ _ _
    exact same ..
  · funext _ _ _ _ _
    exact same ..

private theorem reduce_congr {q h : Nat} {row other : Nat → Bytes}
    (same : ∀ i, i < 2^h → row i = other i) :
    reduce p salts t row q h = reduce p salts t other q h := by
  have leaf : label p q h salts t row = label p q h salts t other := by
    funext i
    unfold label
    split
    · rw [same i ‹_›]
    · rfl
  unfold reduce
  rw [leaf]

theorem root_congr {row other : Nat → Bytes}
    (same : ∀ i, i < 2^(base P).height t.tag → row i = other i) :
    root p P sel salts t row = root p P sel salts t other :=
  reduce_congr p salts t same

theorem bits_congr {row other : Nat → Bytes}
    (same : ∀ i, i < 2^(gold P + 2) → row i = other i) :
    bits p P salts row = bits p P salts other :=
  reduce_congr p salts .bits same

variable {rows other : SaltedBatch.Rows}
    (same : ∀ i, (base P).live i → rows i = other i)

include same in
theorem coins_congr : coins p P sel salts rows = coins p P sel salts other := by
  have hit (t : Tree) (i : Nat) :
      label p sel.field.q ((base P).height t.tag) salts t (fun j => rows (t.tag,j)) i =
      label p sel.field.q ((base P).height t.tag) salts t (fun j => other (t.tag,j)) i := by
    have mem : t.tag ∈ (base P).trees := by
      change t.tag ∈ ProtectedBatch.tags
      cases t <;> decide
    unfold label
    split
    · dsimp only
      rw [same (t.tag,i) ⟨mem,‹_›⟩]
    · rfl
  unfold coins
  dsimp only
  congr 1
  funext ⟨⟨stage,purpose⟩,i⟩
  split
  · exact hit .bits i
  · exact hit .trace i
  · exact hit .aux i
  · exact hit .helper i
  · exact hit .mask i
  · rfl

include same in
theorem roots_congr : roots p P sel salts rows = roots p P sel salts other := by
  rw [roots_eq,roots_eq,coins_congr p P sel salts same]

include same in
theorem packets_congr (late early : List Nat) :
    packets p P sel salts rows late early = packets p P sel salts other late early := by
  let s := (base P).select (ProtectedBatch.choice (height P) (gold P) late early)
  let c := coins p P sel salts other
  have cover : s.Covers other rows := fun i live _ => (same i live).symm
  rw [packets,packets,packetsAt,packetsAt,roots_eq,roots_eq,coins_congr p P sel salts same]
  refine (SimulationStep.packets_eq (parents p) c.labels s salts rows c.background).trans ?_
  refine Eq.trans ?_ (SimulationStep.packets_eq (parents p) c.labels s salts other c.background).symm
  change s.simulate c rows = s.simulate c other
  rw [← SaltedBatch.Schedule.packets_eq s c other rows c.opened cover]
  exact SaltedBatch.Schedule.packets_eq _ _ _ _ _ (fun _ _ _ => rfl)

#print axioms bits_eq
#print axioms roots_eq
#print axioms consistent
#print axioms pinned
#print axioms packets_eq
#print axioms packetsAt_eq
#print axioms wire
#print axioms bits_congr
#print axioms root_congr
#print axioms coins_congr
#print axioms roots_congr
#print axioms packets_congr
end No.GoldPaddedTrees
