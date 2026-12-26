import MerkleCalls
import SaltedBatch

/- Padded trees use independent 32-byte salts and distinct tree identities.
   The underlying row codec and the shape of the batch are unchanged.
   These are byte and binding statements, with no sampling assumption. -/
namespace No.SaltedMerkle
open Encoding MerklePrefix Merkle.Batch

inductive Tree where
  | bits | trace | aux | helper | mask
  deriving DecidableEq

def Tree.tag : Tree → SaltedBatch.Tag
  | .bits => ⟨0,0⟩
  | .trace => ⟨1,0⟩
  | .aux => ⟨1,1⟩
  | .helper => ⟨2,0⟩
  | .mask => ⟨2,1⟩

def id (nonce : Bytes) (t : Tree) := nonce ++ [t.tag.stage.toUInt8,t.tag.purpose.toUInt8]

def leaf (nonce : Bytes) (t : Tree) (header : Bytes) (i : Nat) (salt payload : Bytes) :=
  "No/gold/salted-row/v3".toUTF8.data.toList ++
    (id nonce t ++ (header ++ (little 8 i ++ (salt ++ payload))))

def nodeTag (nonce : Bytes) (t : Tree) :=
  "No/gold/salted-node/v3".toUTF8.data.toList ++ id nonce t

def parent (nonce : Bytes) (t : Tree) := node (nodeTag nonce t)

abbrev Row (A : Type) := Pin × A

variable {A : Type}

def read (reader : BatchBytes.Reader A) : BatchBytes.Reader (Row A) := fun b => do
  let (salt,rest) ← BatchBytes.block b
  if fit : salt.length = 32 then
    let (row,tail) ← reader rest
    return ((⟨salt,fit⟩,row),tail)
  else failure

def format (nonce : Bytes) (t : Tree) (f : Format A) : Schema (Row A) where
  height := f.height
  leaf i x := leaf nonce t f.header i x.1.val (cells f.limbs (f.repr x.2))
  nodeTag := nodeTag nonce t
  zero := (⟨List.replicate 32 0,by simp⟩,f.zero)
  unique_leaf := by
    intro i x y eq
    simp only [leaf,List.append_cancel_left_eq] at eq
    obtain ⟨salt,row⟩ := List.append_inj eq (x.1.property.trans y.1.property.symm)
    exact Prod.ext (Subtype.ext salt) (f.unique_leaf (i:=i) (by rw [Format.leaf,Format.leaf,row]))

def digests (hash : Bytes → Bytes) (nonce : Bytes) (t : Tree) (header : Bytes)
    (emit : A → Bytes) : Digests (Row A) Bytes :=
  ⟨fun (i,s,x) => hash (leaf nonce t header i s.val (emit x)), fun x y =>
    if x.length = 32 ∧ y.length = 32 then hash (parent nonce t x y) else []⟩

theorem framing (hash : Bytes → Pin) (nonce : Bytes) (t : Tree) (f : Format A)
    (emit : A → Bytes) (same : ∀ x, emit x = cells f.limbs (f.repr x)) :
    digests (fun m => (hash m).val) nonce t f.header emit =
      (format nonce t f).hashes hash := by
  rw [funext same]
  rfl

theorem read_iff {reader : BatchBytes.Reader A} {b tail x} {s : Pin} :
    read reader b = some ((s,x),tail) ↔
      ∃ rest, b = s.val ++ rest ∧ reader rest = some (x,tail) := by
  constructor
  · intro ok
    obtain ⟨⟨salt,rest⟩,seen,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨len,rfl⟩ := BatchBytes.block_iff.mp seen
    dsimp only at more
    rw [dif_pos len] at more
    obtain ⟨⟨a,t⟩,parsed,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    exact ⟨_,rfl,parsed⟩
  · rintro ⟨rest,rfl,parsed⟩
    have head : BatchBytes.block (s.val ++ rest) = some (s.val,rest) := BatchBytes.block_iff.mpr ⟨s.property,rfl⟩
    simp [read,head,s.property,parsed]

def project (rows : CheckedPaths.Rows (Row A)) : CheckedPaths.Rows A :=
  rows.map fun (i,_,row) => (i,row)

theorem lookup (rows : CheckedPaths.Rows (Row A)) (i : Nat) :
    (project rows).lookup i = (rows.lookup i).map Prod.snd := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,s,a⟩ := x
    simp only [project,List.map_cons,List.lookup]
    cases i == j
    · exact ih
    · rfl

-- Both variants use the same receiver. Forget each salt only after
-- checking the whole indexed leaf against the supplied root.
def receive (nonce : Option Bytes) (t : Tree) (f : Format A)
    (reader : BatchBytes.Reader A) (hash : Bytes → Pin) (root : Pin)
    (ids : List Nat) (input : Bytes) : History × Option (CheckedPaths.Rows A × Bytes) :=
  match nonce with
  | none => MerkleCalls.receive reader f.schema hash root ids input
  | some n =>
    if n.length = 32 then
      let checked := MerkleCalls.receive (read reader) (format n t f) hash root ids input
      (checked.1,checked.2.map fun (rows,b) => (project rows,b))
    else ([],none)

variable {G : Type} [Lean.Grind.Field G] {suite : NativeFri.Suite}

noncomputable def fixed (nonce : Option Bytes) (t : Tree) (f : Format A)
    (pre : History) (root : Pin) (g s : G) (x : G) :=
  match nonce with
  | none => NativeMerkle.points pre f.schema .raw root.val g s x
  | some n => (NativeMerkle.points pre (format n t f) .raw root.val g s x).2

theorem stable {pre : History} {root : Pin}
    (decl : Event.declare root ∈ pre) (later : History) (nonce : Option Bytes)
    (t : Tree) (f : Format A) (g s : G) :
    fixed nonce t f (later ++ pre) root g s = fixed nonce t f pre root g s := by
  have d : Event.declare (NativeMerkle.pin root.val) ∈ pre := by
    simpa [NativeMerkle.pin,root.property] using decl
  funext x
  cases nonce <;> simp only [fixed,NativeMerkle.stable d later]

theorem authenticated {nonce : Option Bytes} {t : Tree} {f : Format A}
    {reader : BatchBytes.Reader A} {root : Pin} {ids : List Nat} {input tail : Bytes}
    {rows : CheckedPaths.Rows A} {g s : G} {pre later : History}
    (valid : NativeMerkle.Proper suite) (safe : Safe (later ++ pre)) (decl : Event.declare root ∈ pre)
    (sep : (Coset.points (2^f.height) g s).Nodup) (range : InRange f.height ids)
    (calls : (receive nonce t f reader (NativeMerkle.digest valid) root ids input).1 ⊆ later ++ pre)
    (ok : (receive nonce t f reader (NativeMerkle.digest valid) root ids input).2 = some (rows,tail)) :
    CheckedPaths.Matches ids rows (fun i => fixed nonce t f pre root g s (s*g^i)) := by
  cases nonce with
  | none =>
    exact MerkleCalls.authenticated (f:=f.schema) (reader:=reader)
      (input:=input) (tail:=tail) valid safe decl sep range calls ok
  | some n =>
    rw [receive] at ok calls
    split at ok <;> try contradiction
    rename_i len
    rw [if_pos len] at calls
    dsimp only at ok
    obtain ⟨⟨raw,rest⟩,hit,done⟩ := Option.map_eq_some_iff.mp ok
    cases done
    have seen := MerkleCalls.authenticated (f:=format n t f) (g:=g) (s:=s)
      valid safe decl sep range calls hit
    intro i hi
    rw [lookup,seen i hi]
    rfl

def emit (write : A → Bytes) (r : Row A) := r.1.val ++ write r.2

theorem roundtrip {reader : BatchBytes.Reader A} {write : A → Bytes} (r : Row A)
    (ok : BatchBytes.RoundTrip reader write r.2) :
    BatchBytes.RoundTrip (read reader) (emit write) r := by
  intro tail
  apply read_iff.mpr
  exact ⟨_,List.append_assoc ..,ok tail⟩

-- The payload is canonical iff its unsalted reader is.
theorem canonical {reader : BatchBytes.Reader A} {write : A → Bytes}
    (ok : ∀ {b x rest}, reader b = some (x,rest) ↔ b = write x ++ rest)
    {b x tail} :
    read reader b = some (x,tail) ↔ b = emit write x ++ tail := by
  obtain ⟨s,a⟩ := x
  rw [read_iff]
  simp [ok,emit]

#print axioms read_iff
#print axioms authenticated
#print axioms canonical
end No.SaltedMerkle
