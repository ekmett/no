import CheckedPaths
import Encoding

/- The FRI opening stream has no count or index fields. The verifier
   knows the dimensions and derives the indices from the draws. -/
namespace No.BatchBytes
open Encoding Merkle.Batch CheckedPaths

abbrev Reader (A : Type) := Bytes → Option (A × Bytes)

variable {A F : Type}

def block : Reader Bytes := fun b =>
  let head := b.take 32
  if head.length = 32 then some (head,b.drop 32) else none

theorem block_iff {b x tail} : block b = some (x,tail) ↔ x.length = 32 ∧ b = x ++ tail := by
  constructor
  · unfold block
    dsimp only
    split
    · intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨by assumption,(List.take_append_drop _ _).symm⟩
    · intro h; contradiction
  · rintro ⟨len,rfl⟩
    simp [block,← len]

-- The field implementation supplies the conversion from canonical
-- residue to field element. A digest, by contrast, is an opaque block.
def readCell (q : Nat) (cast : Nat → F) : Reader F := fun b => do
  let (bytes,tail) ← block b
  let x := decode bytes
  if x < q then some (cast x,tail) else none

theorem cell_iff {q : Nat} (fit : q ≤ 256^32) {cast : Nat → F} {b y tail} :
    readCell q cast b = some (y,tail) ↔
      ∃ x < q, y = cast x ∧ b = little 32 x ++ tail := by
  constructor
  · intro ok
    obtain ⟨⟨head,rest⟩,read,success⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨len,rfl⟩ := block_iff.mp read
    dsimp only at success
    split at success
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj success)
      exact ⟨decode head,by assumption,rfl,by rw [← len,little_decode]⟩
    · contradiction
  · rintro ⟨x,lt,rfl,rfl⟩
    have read : block (little 32 x ++ tail) = some (little 32 x,tail) :=
      block_iff.mpr ⟨little_length _ _,rfl⟩
    simp [readCell,read,roundtrip (Nat.lt_of_lt_of_le lt fit),lt]

def readRow (q : Nat) (cast : Nat → F) : Reader (Air.Row F) := fun b => do
  let (x,b) ← readCell q cast b
  let (y,b) ← readCell q cast b
  let (z,b) ← readCell q cast b
  let (add,b) ← readCell q cast b
  let (mul,b) ← readCell q cast b
  return (⟨x,y,z,add,mul⟩,b)

def many (read : Reader A) : Nat → Reader (List A)
  | 0 => fun b => some ([],b)
  | n+1 => fun b => do
    let (x,b) ← read b
    let (xs,b) ← many read n b
    return (x::xs,b)

structure Batch (A : Type) where
  rows : List A
  path : List Bytes
  deriving DecidableEq

def readBatch (read : Reader A) (height : Nat) (ids : List Nat) : Reader (Batch A) := fun b => do
  let ks := ordered ids
  let (rows,b) ← many read ks.length b
  let (path,b) ← many block (route 0 height ks).length b
  return (⟨rows,path⟩,b)

private def scanBatch (read : Reader A) (height : Nat) (ids : List Nat) : Reader (Batch A) := fun b => do
  let ks := ordered ids
  let (rows,b) ← many read ks.length b
  let (path,b) ← many block (routeSize height ks) b
  return (⟨rows,path⟩,b)

-- The scanner uses the same sibling count even on failed reads.
@[csimp] theorem readBatch_eq : @readBatch = @scanBatch := by
  funext A read height ids b
  simp only [readBatch,scanBatch,routeSize_eq _ _ _ (increasing ids)]

#print axioms readBatch_eq

-- A single batch leaves the next batch untouched. Only the outer
-- proof reader requires an empty suffix.
def exactRead (read : Reader A) (b : Bytes) : Option A := do
  let (x,rest) ← read b
  if rest.isEmpty then some x else none

theorem exact_iff {read : Reader A} {b x} :
    exactRead read b = some x ↔ read b = some (x,[]) := by
  cases h : read b with
  | none => simp [exactRead,h]
  | some r => obtain ⟨_,_ | _⟩ := r <;> simp [exactRead,h]

def RoundTrip (read : Reader A) (emit : A → Bytes) (x : A) :=
  ∀ tail, read (emit x ++ tail) = some (x,tail)

theorem cell_roundtrip {q : Nat} {cast : Nat → F} {repr : F → Nat} {x : F}
    (fit : q ≤ 256^32) (lt : repr x < q) (eq : cast (repr x) = x) :
    RoundTrip (readCell q cast) (fun x => little 32 (repr x)) x :=
  fun _ => (cell_iff fit).mpr ⟨_,lt,eq.symm,rfl⟩

def rowBytes (emit : F → Bytes) (r : Air.Row F) :=
  [r.x,r.y,r.z,r.add,r.mul].flatMap emit

theorem row_roundtrip {q} {cast : Nat → F} {emit : F → Bytes}
    (cell : ∀ x, RoundTrip (readCell q cast) emit x) (r : Air.Row F) :
    RoundTrip (readRow q cast) (rowBytes emit) r := by
  intro tail
  simp [readRow,rowBytes,cell _ _]

private theorem many_roundtrip {read : Reader A} {emit : A → Bytes} {xs : List A}
    (each : ∀ x ∈ xs, RoundTrip read emit x) :
    RoundTrip (many read xs.length) (List.flatMap emit) xs := by
  intro tail
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp each
    simp [many,here _,ih rest]

theorem batch_roundtrip {read : Reader A} {emit : A → Bytes} {height ids}
    (p : Packet A Bytes) (rows : p.rows.length = (ordered ids).length)
    (path : p.path.length = (route 0 height (ordered ids)).length)
    (cells : ∀ x ∈ p.rows, RoundTrip read emit x)
    (digests : ∀ x ∈ p.path, x.length = 32) (tail : Bytes) :
    readBatch read height ids (encode emit id p ++ tail) = some (⟨p.rows,p.path⟩,tail) := by
  have blocks : ∀ x ∈ p.path, RoundTrip block id x := fun x hx _ =>
    block_iff.mpr ⟨digests x hx,rfl⟩
  simp only [readBatch,encode,List.append_assoc,← rows,← path,many_roundtrip cells _,
    many_roundtrip blocks _,Option.bind_eq_bind,Option.bind_some]
  rfl

def Batch.index (p : Batch A) (ids : List Nat) : Rows A :=
  (ordered ids).zip p.rows

def Batch.root (p : Batch A) (h : Digests A Bytes) (height : Nat) (ids : List Nat) :
    Option Bytes := do
  let (r,rest) ← recover h height ids p.rows p.path
  if rest.isEmpty then some r else none

theorem root_iff {p : Batch A} {h : Digests A Bytes} {height ids d} :
    p.root h height ids = some d ↔ recover h height ids p.rows p.path = some (d,[]) := by
  cases e : recover h height ids p.rows p.path with
  | none => simp [Batch.root,e]
  | some r => obtain ⟨_,_ | _⟩ := r <;> simp [Batch.root,e]

def readRoot (read : Reader A) (h : Digests A Bytes) (height : Nat) (ids : List Nat) :
    Reader (Batch A × Bytes) := fun b => do
  let (p,rest) ← readBatch read height ids b
  let d ← p.root h height ids
  return ((p,d),rest)

theorem parsed_lookup {read : Reader A} {h : Digests A Bytes} {row : Nat → A}
    {height ids b p tail}
    (ok : readRoot read h height ids b = some ((p,Merkle.root h (segment row 0 height)),tail))
    (localHashes : Bound h row height ids p.rows p.path) :
    Matches ids (p.index ids) row := by
  obtain ⟨⟨opening,rest⟩,_,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,eq,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  exact Matches.recovered localHashes (root_iff.mp eq)

theorem honest {read : Reader A} {emit : A → Bytes} {h : Digests A Bytes} {row : Nat → A}
    {height skip ids p} (range : InRange height ids) (nonempty : ∃ i, i ∈ ids)
    (sent : produce h row height skip ids = some p)
    (cells : ∀ x ∈ p.rows, RoundTrip read emit x) (digests : ∀ x ∈ p.path, x.length = 32)
    (tail : Bytes) :
    readRoot read h height ids (encode emit id p ++ tail) =
      some ((⟨p.rows,p.path⟩,p.commitment),tail) := by
  have lengths : p.rows.length = (ordered ids).length ∧
      p.path.length = (route 0 height (ordered ids)).length := by
    obtain rfl := Option.some.inj ((packet h row _ _ range).symm.trans sent)
    simp
  have ok : (Batch.mk p.rows p.path).root h height ids = some p.commitment :=
    root_iff.mpr (by simpa using recover_prefix h row range nonempty sent [])
  simp [readRoot,batch_roundtrip p lengths.1 lengths.2 cells digests,ok]

-- The first root is public. The proof carries only the later roots,
-- then the terminal cell, then all scalar batches, then the table.
inductive Layers (F : Type) where
  | last (terminal : F)
  | step (root : Bytes) (beta : F) (cells : Batch F) (tail : Layers F)

def Layers.rounds : Layers F → Nat
  | .last _ => 0
  | .step _ _ _ tail => tail.rounds + 1

def Layers.openings (ids : List Nat) : Layers F → Openings F
  | .last c => .last c
  | .step _ beta cells tail =>
    .step (cells.index (paired (tail.rounds+1) ids)) beta (tail.openings ids)

def readLayers (cell : Reader F) (ids : List Nat) (c : F) :
    List (Bytes × F) → Reader (Layers F)
  | [] => fun b => some (.last c,b)
  | (r,beta)::rs => fun b => do
    let (p,b) ← readBatch cell (rs.length+2) (paired (rs.length+1) ids) b
    let (tail,b) ← readLayers cell ids c rs b
    return (.step r beta p tail,b)

structure Proof (F : Type) where
  claim : Air.Row F
  layers : Layers F
  table : Batch (Air.Row F)

-- Fold challenges and query indices are supplied by the transcript
-- sampler. The number of challenges fixes the public domain size.
def proof (q : Nat) (cast : Nat → F) (initial : Bytes) (betas : List F) (ids : List Nat) :
    Reader (Proof F) := fun b => do
  guard (!betas.isEmpty)
  let (claim,b) ← readRow q cast b
  let (roots,b) ← many block (betas.length-1) b
  let (terminal,b) ← readCell q cast b
  let (layers,b) ← readLayers (readCell q cast) ids terminal ((initial::roots).zip betas) b
  let (table,b) ← readBatch (readRow q cast) (betas.length+1) (paired betas.length ids) b
  return (⟨claim,layers,table⟩,b)

def Layers.authenticate (h : Nat → Digests F Bytes) (ids : List Nat) : Layers F → Bool
  | .last _ => true
  | .step d _ p tail =>
    let height := tail.rounds+2
    decide (p.root (h height) height (paired (tail.rounds+1) ids) = some d) &&
      tail.authenticate h ids

-- One hash family for the scalar layers and one for the five-column
-- table. The residual verifier wraps the table root before comparing
-- it with the public commitment. Expanded traces use the identity.
structure Commitments (F : Type) where
  initial : Bytes
  table : Bytes
  scalar : Nat → Digests F Bytes
  trace : Digests (Air.Row F) Bytes
  wrap : Bytes → Bytes

def Proof.raw (p : Proof F) (c : Commitments F) (ids : List Nat) :=
  p.table.root c.trace (p.layers.rounds+1) (paired p.layers.rounds ids)

def Proof.claimAt (p : Proof F) : Extraction.Slot → F
  | .x => p.claim.x
  | .y => p.claim.y
  | .z => p.claim.z
  | .add => p.claim.add
  | .mul => p.claim.mul

variable [Lean.Grind.Field F]

-- The prior transcript fixes roots, challenges and terminal scalar.
-- Binding is needed only on the decoded hash calls. No fold equation
-- or agreement of opened cells is a premise.
inductive Fixed (h : Nat → Digests F Bytes) (ids : List Nat) :
    F → F → Sampling.Transcript F → Layers F → Prop where
  | last {g s c} : Fixed h ids g s (.constant c) (.last c)
  | step {g s v beta t d p tail} :
      d = Merkle.root (h (tail.rounds+2)) (segment (fun i => v (s*g^i)) 0 (tail.rounds+2)) →
      Bound (h (tail.rounds+2)) (fun i => v (s*g^i)) (tail.rounds+2)
        (paired (tail.rounds+1) ids) p.rows p.path →
      Fixed h ids (g*g) (s*s) t tail →
      Fixed h ids g s (.step v beta t) (.step d beta p tail)

omit [Lean.Grind.Field F] in
theorem depth_eq (ids : List Nat) (ls : Layers F) :
    depth (ls.openings ids) = ls.rounds := by
  induction ls with
  | last => rfl
  | step _ _ _ _ ih => rw [Layers.openings,depth,ih,Layers.rounds]

theorem Fixed.auth {h : Nat → Digests F Bytes} {ids g s t ls} (fixed : Fixed h ids g s t ls)
    (ok : ls.authenticate h ids) : Auth ids g s t (ls.openings ids) := by
  induction fixed with
  | last => exact .last
  | step root localHashes _ ih =>
    rw [Layers.authenticate,Bool.and_eq_true,decide_eq_true_eq,root] at ok
    rw [Layers.openings]
    refine .step ?_ (ih ok.2)
    rw [depth_eq]
    exact Matches.recovered localHashes (root_iff.mp ok.1)

def TableBound (p : Proof F) (c : Commitments F) (ids : List Nat) (row : Nat → Air.Row F) :=
  let k := p.layers.rounds
  let root := Merkle.root c.trace (segment row 0 (k+1))
  c.table = c.wrap root ∧
  (∀ d, p.raw c ids = some d → c.wrap d = c.wrap root → d = root) ∧
  Bound c.trace row (k+1) (paired k ids) p.table.rows p.table.path

variable [DecidableEq F]

def verify (q : Nat) (cast : Nat → F) (c : Commitments F) (betas : List F)
    (ids : List Nat) (g s : F) (n : Nat) (u : F) (weights : List F) (bytes : Bytes) : Bool :=
  match exactRead (proof q cast c.initial betas ids) bytes with
  | none => false
  | some p =>
    p.layers.authenticate c.scalar ids &&
    decide ((p.raw c ids).map c.wrap = some c.table) &&
    check ids g s (p.layers.openings ids) (p.table.index (paired p.layers.rounds ids))
      n u p.claimAt weights

-- Direct input to CheckedPaths.dominated. A malformed proof cannot
-- contribute an accepting observation.
theorem observed {q : Nat} {cast : Nat → F} {c : Commitments F} {betas ids g s n u weights bytes}
    {t : Sampling.Transcript F} {a : F → Air.Row F} {claim : Extraction.Slot → F}
    (fixed : ∀ p, exactRead (proof q cast c.initial betas ids) bytes = some p →
      Fixed c.scalar ids g s t p.layers ∧ TableBound p c ids (fun i => a (s*g^i)) ∧
        p.claimAt = claim)
    (ok : verify q cast c betas ids g s n u weights bytes = true) :
    Observed ids g s t a n u claim weights true := by
  unfold verify at ok
  split at ok
  · contradiction
  rename_i p parsed
  obtain ⟨prior,⟨table,wrap,binding⟩,claims⟩ := fixed p parsed
  simp only [Bool.and_eq_true,decide_eq_true_eq,table] at ok
  obtain ⟨⟨layers,raw⟩,checks⟩ := ok
  obtain ⟨d,read,eq⟩ := Option.map_eq_some_iff.mp raw
  rw [wrap d read eq] at read
  refine ⟨_,p.table.index (paired p.layers.rounds ids),prior.auth layers,?_,?_⟩
  · rw [depth_eq]
    exact Matches.recovered binding (root_iff.mp read)
  · rw [← claims]
    exact checks.symm

-- A two-round proof with coincident draws. [3,7] has four absent
-- siblings over three levels. [1,3] has two over two levels. The
-- digest blocks deliberately exceed the cell modulus.
private def large := List.replicate 32 (255 : UInt8)
private def exampleBytes :=
  let cells := fun xs : List Nat => xs.flatMap (little 32)
  let hashes := fun n => (List.replicate n large).flatten
  cells [1,2,3,4,5] ++ large ++ cells [6] ++
    cells [7,8] ++ hashes 4 ++ cells [9,10] ++ hashes 2 ++
    cells [11,12,13,14,15,16,0,1,2,3] ++ hashes 4

private def exampleRead := proof 17 id large [1,2] [3,3]

#guard match exactRead exampleRead exampleBytes with
  | some ⟨claim,.step _ 1 a (.step d 2 b (.last 6)),table⟩ =>
    claim.mul == 5 && d == large && a.rows == [7,8] && b.rows == [9,10] &&
      table.rows.map Air.Row.x == [11,16] && table.path.length == 4
  | _ => false
#guard (exactRead exampleRead (exampleBytes.dropLast)).isNone
#guard (exactRead exampleRead (exampleBytes ++ [0])).isNone
#guard (exactRead exampleRead (little 32 17 ++ exampleBytes.drop 32)).isNone
#guard (readCell 257 id ([0,1] ++ List.replicate 30 0 ++ [99])) == some (256,[99])
#guard (readBatch (readCell 17 id) 1 [1] (little 32 5 ++ large.dropLast)).isNone

#print axioms cell_iff
#print axioms exact_iff
#print axioms parsed_lookup
#print axioms honest
#print axioms Fixed.auth
#print axioms observed
end No.BatchBytes
