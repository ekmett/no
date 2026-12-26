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

-- A tree's internal edges carry the 32 bytes that will be supplied
-- to the next digest. Preserve the original reduction modulo 2^256
-- for arbitrary hash functions, even those returning the wrong size.
private def digestBytes (msg : Bytes) :=
  let b := p.hash.b3 msg 32
  if b.length = 32 then b else word (Fin.ofNat (2^256) (decode b))

private theorem digestBytes_eq (msg : Bytes) :
    digestBytes p msg = word (digest p msg) := by
  dsimp only [digestBytes]
  split
  · rename_i size
    have small := decode_lt (p.hash.b3 msg 32)
    rw [size] at small
    have fit : decode (p.hash.b3 msg 32) < 2^256 := small
    change _ = little 32 (decode (p.hash.b3 msg 32) % (2^256))
    rw [Nat.mod_eq_of_lt fit]
    simpa only [size] using (little_decode (p.hash.b3 msg 32)).symm
  · rfl

@[macro_inline] private def leafBytes (q h : Nat) : Nat → Bytes :=
  let size := 2^h
  let info := header q h t
  fun i => if i < size then
    digestBytes p (SaltedMerkle.leaf p.nonce t info i (word (salts (t.tag,i))) (row i))
  else word 0

private theorem leafBytes_eq (q h i : Nat) :
    leafBytes p salts t row q h i = word (label p q h salts t row i) := by
  simp only [leafBytes,label,digestBytes_eq]
  split <;> rfl

private def foldBytes (tag : Bytes) (leaf : Nat → Bytes) (start : Nat) : Nat → Bytes
  | 0 => leaf start
  | h+1 =>
    let x := foldBytes tag leaf start h
    let y := foldBytes tag leaf (start+2^h) h
    digestBytes p (tag ++ (x ++ y))

private def nodePrefix (tag : SaltedBatch.Tag) :=
  "No/gold/salted-node/v3".toUTF8.data.toList ++
    (p.nonce ++ [tag.stage.toUInt8,tag.purpose.toUInt8])

private theorem foldBytes_eq (labels : SimulationStep.Labels) (tag : SaltedBatch.Tag)
    (leaf : Nat → Bytes) (same : ∀ i, leaf i = word (labels (tag,i))) (start h : Nat) :
    foldBytes p (nodePrefix p tag) leaf start h =
      word (SimulationStep.reduce (parents p) labels tag start h).1 := by
  induction h generalizing start with
  | zero => exact same start
  | succ h ih =>
    rw [foldBytes,ih,ih,digestBytes_eq,SimulationStep.reduce]
    rfl

-- Convert only the final root back to the public word representation.
private def rootBytes (q h : Nat) : Word :=
  let b := foldBytes p (nodePrefix p t.tag) (leafBytes p salts t row q h) 0 h
  Fin.ofNat (2^256) (decode b)

private theorem decode_word (x : Word) : Fin.ofNat (2^256) (decode (word x)) = x := by
  have fit : x.val < 256^32 := x.isLt
  rw [word,roundtrip fit]
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

@[csimp] private theorem reduce_eq : reduce = rootBytes := by
  funext p salts t row q h
  dsimp only [rootBytes]
  have hit := foldBytes_eq p (fun a => label p q h salts t row a.2) t.tag
    (leafBytes p salts t row q h) (leafBytes_eq p salts t row q h) 0 h
  rw [hit,decode_word]
  rfl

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

-- The opening path uses the same subtrees, but needs their byte
-- representation directly. Rows, salts and sibling order are unchanged.
@[macro_inline] private def packetLeaf (tag : SaltedBatch.Tag) : Nat → Bytes :=
  let atTree := fun h (t : Tree) =>
    leafBytes p salts t (fun i => rows (t.tag,i)) sel.field.q h
  match tag.stage,tag.purpose with
  | 0,0 => atTree (gold P+2) .bits
  | 1,0 => atTree (height P+2) .trace
  | 1,1 => atTree (height P+2) .aux
  | 2,0 => atTree (gold P+2) .helper
  | 2,1 => atTree (gold P+2) .mask
  | _,_ => fun _ => word 0

private theorem packetLeaf_eq (tag : SaltedBatch.Tag) (i : Nat) :
    packetLeaf p P sel salts rows tag i = word ((coins p P sel salts rows).labels (tag,i)) := by
  simp only [packetLeaf,coins]
  split <;> first | rfl | (rename_i _ _ stage purpose; rw [stage,purpose]; exact leafBytes_eq ..)

private def packetBytes (rs : Roots) (late early : List Nat) : View :=
  let picks := ProtectedBatch.choice (height P) (gold P) late early
  let s := (base P).select picks
  (s.trees.zip rs).map fun (tag,digest) =>
    let ids := Merkle.Batch.ordered (s.ids tag)
    let path := Merkle.Batch.route 0 (s.height tag) ids
    let payload := ids.flatMap fun i => word (salts (tag,i)) ++ rows (tag,i)
    let subtree := foldBytes p (nodePrefix p tag) (packetLeaf p P sel salts rows tag)
    some (digest,payload ++ path.flatMap fun (k,i) => subtree (i <<< k) k)

@[csimp] private theorem packetsAt_fast : packetsAt = packetBytes := by
  funext p P sel salts rows rs late early
  simp only [packetsAt,SimulationStep.packets,packetBytes,
    foldBytes_eq p (coins p P sel salts rows).labels _ _ (packetLeaf_eq p P sel salts rows _)]

#print axioms reduce_eq
#print axioms packetsAt_fast

-- Cache a single level while visiting children in the usual order.
-- Each subtree contributes one packed digest. No rows or messages
-- are saved in the array. All references belong to this one proof.
namespace Frontier

variable (tag : Bytes) (leaf : Nat → Bytes) (cut : Nat)

private def block (i : Nat) := foldBytes p tag leaf (i <<< cut) cut

private def collect : Nat → Array ByteArray → Bytes × Array ByteArray
  | 0, saved =>
    let b := block p tag leaf cut saved.size
    (b,saved.push ⟨b.toArray⟩)
  | m+1, saved =>
    let (x,saved) := collect m saved
    let (y,saved) := collect m saved
    (digestBytes p (tag ++ (x ++ y)),saved)

private def Valid (saved : Array ByteArray) :=
  ∀ i b, saved[i]? = some b → b.data.toList = block p tag leaf cut i

private theorem advance (i m k : Nat) :
    (i + 2^m) <<< k = (i <<< k) + 2^(k+m) := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.add_mul,Nat.pow_add,Nat.mul_comm (2^m)]

private theorem collected (m : Nat) (saved : Array ByteArray)
    (valid : Valid p tag leaf cut saved) :
    let (root,more) := collect p tag leaf cut m saved
    root = foldBytes p tag leaf (saved.size <<< cut) (cut+m) ∧
    more.size = saved.size + 2^m ∧ Valid p tag leaf cut more := by
  induction m generalizing saved with
  | zero =>
    simp only [collect,Array.size_push,Nat.pow_zero]
    refine ⟨rfl,trivial,?_⟩
    intro i b hit
    rw [Array.getElem?_push] at hit
    split at hit
    · rename_i eq
      cases hit
      simp [eq]
    exact valid _ _ hit
  | succ m ih =>
    obtain ⟨left,len,ok⟩ := ih saved valid
    obtain ⟨right,size,done⟩ := ih _ ok
    rw [collect]
    refine ⟨?_,?_,done⟩
    · rw [Nat.add_succ,foldBytes,left,right,len,advance]
    · rw [size,len,Nat.pow_succ]; omega

-- Look up only complete aligned subtrees. The fallback also covers
-- any out-of-range query, independently of the schedule's range proof.
private def load (saved : Array ByteArray) (i : Nat) :=
  match saved[i]? with
  | some b => b.data.toList
  | none => block p tag leaf cut i

private theorem above (s : Array ByteArray) (valid : Valid p tag leaf cut s) (i m : Nat) :
    foldBytes p tag (load p tag leaf cut s) i m =
      foldBytes p tag leaf (i <<< cut) (cut+m) := by
  induction m generalizing i with
  | zero =>
    rw [foldBytes,load]
    split
    · exact valid _ _ (by assumption)
    · rfl
  | succ m ih =>
    simp only [foldBytes]
    rw [ih,ih,advance]
    rfl

private def lookup (s : Array ByteArray) (k i : Nat) : Bytes :=
  if cut ≤ k then foldBytes p tag (load p tag leaf cut s) (i <<< (k-cut)) (k-cut)
  else foldBytes p tag leaf (i <<< k) k

private theorem lookup_eq (s : Array ByteArray) (valid : Valid p tag leaf cut s) (k i : Nat) :
    lookup p tag leaf cut s k i = foldBytes p tag leaf (i <<< k) k := by
  unfold lookup
  split
  · rename_i le
    rw [above _ _ _ _ _ valid,Nat.add_sub_of_le le,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le,Nat.shiftLeft_eq]
  · rfl

abbrev Nodes := Nat → Nat → Bytes

-- The policy is a payload budget, independent of the proof laws.
-- One level per tree, with at most a MiB of digests across all trees.
private def levels := (2^20 / (ProtectedWire.order.length * 32) : Nat).log2

theorem capacity (m : Nat) (fit : m ≤ levels) :
    ProtectedWire.order.length * 32 * 2^m ≤ 2^20 :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) fit)) (by decide)

-- A stored digest is always exactly one word, including a result
-- produced by the fallback for an irregular hash implementation.
private theorem packed (q h : Nat) :
    let m := min h levels
    let k := h - m
    let source := leafBytes p salts t row q h
    let cells := (collect p (nodePrefix p t.tag) source k m #[]).2
    ProtectedWire.order.length * 32 * cells.size ≤ 2^20 ∧
      ∀ b ∈ cells, b.size = 32 := by
  intro m k source cells
  obtain ⟨_,count,valid⟩ := collected p (nodePrefix p t.tag) source k m #[] (by simp [Valid])
  constructor
  · unfold cells
    rw [count,Array.size_empty,Nat.zero_add]
    exact capacity m (Nat.min_le_right ..)
  intro b mem
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
  have eq := valid i b hit
  have size := foldBytes_eq p (fun a => label p q h salts t row a.2) t.tag source
    (leafBytes_eq p salts t row q h) (i <<< k) k
  rw [block,size] at eq
  simpa [ByteArray.size,word,little_length] using congrArg List.length eq

private def make (limit height : Nat) : Word × Nodes :=
  let m := min height limit
  let k := height - m
  let (b,s) := collect p tag leaf k m #[]
  (Fin.ofNat (2^256) (decode b),lookup p tag leaf k s)

private theorem make_eq (limit height : Nat) :
    make p tag leaf limit height =
      (Fin.ofNat (2^256) (decode (foldBytes p tag leaf 0 height)),
        fun k i => foldBytes p tag leaf (i <<< k) k) := by
  let m := min height limit
  obtain ⟨root,_,ok⟩ := collected p tag leaf (height-m) m #[] (by simp [Valid])
  simp only [Array.size_empty,Nat.zero_shiftLeft,Nat.sub_add_cancel (show m ≤ height from Nat.min_le_left ..)] at root
  unfold make
  apply Prod.ext
  · dsimp only
    rw [root]
  · funext k i
    exact lookup_eq _ _ _ _ _ ok k i

def nodes (q : Nat) : Nodes :=
  let leaf := leafBytes p salts t row q ((base P).height t.tag)
  fun k i => foldBytes p (nodePrefix p t.tag) leaf (i <<< k) k

-- Both implementations use the same suite, ordered rows and salts.
abbrev Commit := Prefix → Record.Plan → Salts → Tree → (Nat → Bytes) → Nat → Word × Nodes

def direct (q : Nat) : Word × Nodes :=
  (reduce p salts t row q ((base P).height t.tag),nodes p P salts t row q)

def save (q : Nat) : Word × Nodes :=
  let h := (base P).height t.tag
  make p (nodePrefix p t.tag) (leafBytes p salts t row q h) levels h

theorem save_eq : save = direct := by
  funext p P salts t row q
  rw [save,make_eq,direct,reduce_eq]
  rfl

def openings (rs : Roots) (late early : List Nat) (get : Tree → Nodes) : View :=
  let picks := ProtectedBatch.choice (height P) (gold P) late early
  let s := (base P).select picks
  (ProtectedWire.order.zip rs).map fun (tree,digest) =>
    let tag := tree.tag
    let ids := Merkle.Batch.ordered (s.ids tag)
    let path := Merkle.Batch.route 0 (s.height tag) ids
    let payload := ids.flatMap fun i => word (salts (tag,i)) ++ rows (tag,i)
    some (digest,payload ++ path.flatMap fun (k,i) => get tree k i)

theorem openings_eq (rs : Roots) (late early : List Nat) :
    openings P salts rows rs late early
      (fun t => nodes p P salts t (fun i => rows (t.tag,i)) sel.field.q) =
      packetsAt p P sel salts rows rs late early := by
  rw [packetsAt_fast]
  dsimp only [openings,packetBytes,SaltedBatch.Schedule.select]
  have ids : (base P).trees = ProtectedWire.order.map Tree.tag := rfl
  rw [ids,List.zip_map_left,List.map_map]
  apply List.map_congr_left
  rintro ⟨t,d⟩ _
  cases t <;> rfl

#print axioms collected
#print axioms lookup_eq
#print axioms packed
#print axioms capacity
#print axioms save_eq
#print axioms openings_eq
end Frontier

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
