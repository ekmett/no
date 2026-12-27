import GoldFri
import SaltedMerkle

/- The Rust agreement proof stream consists of the FRI prefix, the two
   base-field tables and an optional cubic mask batch, with exact EOF.
   The mix context and the roots are public inputs to this stage. -/
namespace No.GoldTables
open Encoding MerklePrefix GoldMerkle Merkle.Batch
open CheckedPaths (Matches)
open Goldilocks (F)
open GoldCubic (E)
open EarlyGeometry (depth)

abbrev First := Fin 8 → F
abbrev Last := Fin 27 → F
abbrev Eval := E → First → Last → First → Last → E → E
abbrev Mix := Nat → Eval

structure Roots where
  first : Pin
  last : Pin
  mask : Option Pin
  saltNonce : Option Bytes := none

structure Opening (A : Type) where
  calls : History
  rows : CheckedPaths.Rows A

structure Packet where
  fri : GoldFri.Packet
  first : Opening First
  last : Opening Last
  mask : Opening E

def table {A : Type} (hash : GoldFri.Hash) (nonce : Option Bytes) (tree : SaltedMerkle.Tree)
    (c : Code A) (k : Nat)
    (root : Pin) (ids : List Nat) (input : Bytes) : Option (Opening A × Bytes) := do
  if fit : k+2 ≤ 32 then
    let digest := fun m => NativeMerkle.pin (hash m 32)
    let (calls,check) := SaltedMerkle.receive nonce tree (c.format (k+2) fit) c.read digest root ids input
    let (rows,rest) ← check
    return (⟨calls,rows⟩,rest)
  else failure

def blind (hash : GoldFri.Hash) (nonce : Option Bytes) (k : Nat) (mask : Option Pin)
    (ids : List Nat) (input : Bytes) : Option (Opening E × Bytes) :=
  match mask with
  | none => some (⟨[],[]⟩,input)
  | some root => table hash nonce .mask cubic k root ids input

def readChecked (hash : GoldFri.Hash) (n : Nat) (context : Bytes) (r : Roots)
    (proof : Bytes) : Option Packet := do
  let (fri,rest) ← GoldFri.readChecked hash n context proof
  let k := n.log2
  let ids := indices k fri.draws
  let (first,rest) ← table hash r.saltNonce .bits early k r.first ids rest
  let (last,rest) ← table hash r.saltNonce .helper late k r.last ids rest
  let (mask,rest) ← blind hash r.saltNonce k r.mask (paired (k+1) fri.draws) rest
  guard (rest.isEmpty && r.mask.isSome == r.saltNonce.isSome)
  return ⟨fri,first,last,mask⟩

-- The mixer gets only authenticated cells and the public point. Fail
-- closed if *either* side of a lookup is absent. Repeated draws reuse
-- the same indexed rows, including rotations across the domain boundary.
def Packet.cell (p : Packet) (r : Roots) (i : Nat) :=
  if r.mask.isSome then p.mask.rows.lookup i else some 0

def Packet.atRow (p : Packet) (P : Nat) (r : Roots) (mix : Mix) (i : Nat) : Option E := do
  let j := rotate (depth P) i
  let first ← p.first.rows.lookup i
  let last ← p.last.rows.lookup i
  let nextFirst ← p.first.rows.lookup j
  let nextLast ← p.last.rows.lookup j
  let m ← p.cell r i
  return mix i (point P i) first last nextFirst nextLast m

-- Sampling is still with replacement. Repeated signed indices perform
-- the same pure comparison against the same authenticated cells.
private def every (ids : List Nat) (test : Nat → Bool) := ids.all test

private def once (ids : List Nat) (test : Nat → Bool) := (ordered ids).all test

@[csimp] private theorem every_eq : every = once := by
  funext ids test
  exact Bool.eq_iff_iff.mpr (by simp only [every,once,List.all_eq_true,mem_ordered])

def Packet.check (p : Packet) (P : Nat) (r : Roots) (mix : Mix) : Bool :=
  every (paired (depth P+1) p.fri.draws) fun i =>
    (p.atRow P r mix i).any fun value => decide (p.fri.mixed.lookup i = some value)

-- Several draws and rotations can read the same row. Insert from
-- right to left so even duplicate keys follow List.lookup exactly.
private def index {A : Type} (rows : CheckedPaths.Rows A) : Std.HashMap Nat A :=
  rows.foldr (fun (i,v) m => m.insert i v) {}

private theorem index_eq {A : Type} (rows : CheckedPaths.Rows A) (i : Nat) :
    (index rows)[i]? = rows.lookup i := by
  induction rows with
  | nil => simp [index]
  | cons pair rest ih =>
    obtain ⟨j,x⟩ := pair
    simp only [index,List.foldr_cons,Std.HashMap.getElem?_insert,List.lookup_cons]
    by_cases same : j = i
    · simp [same]
    · simpa [beq_eq_false_iff_ne.mpr (Ne.symm same),same,index] using ih

private def indexed (p : Packet) (P : Nat) (r : Roots) (mix : Mix) : Bool :=
  let first := index p.first.rows
  let last := index p.last.rows
  let mask := index p.mask.rows
  let mixed := index p.fri.mixed
  every (paired (depth P+1) p.fri.draws) fun i =>
    let j := rotate (depth P) i
    let row : Option E := do
      let a ← first[i]?
      let b ← last[i]?
      let c ← first[j]?
      let d ← last[j]?
      let m ← if r.mask.isSome then mask[i]? else some 0
      return mix i (point P i) a b c d m
    row.any fun value => decide (mixed[i]? = some value)

@[csimp] theorem check_indexed : Packet.check = indexed := by
  funext p P r mix
  cases h : r.mask.isSome <;> simp [Packet.check,indexed,Packet.atRow,Packet.cell,index_eq,h]

#print axioms check_indexed

def composition (mix : Eval) (g : E) (first : E → First) (last : E → Last)
    (mask : E → E) (x : E) :=
  mix x (first x) (last x) (first (g*x)) (last (g*x)) (mask x)

structure Prefixes where
  first : History
  last : History
  mask : History
  folds : Nat → History

def Declared (pre log : History) (root : Pin) :=
  (∃ later, log = later ++ pre) ∧ Event.declare root ∈ pre

structure Logged (r : Roots) (pre : Prefixes) (log : History) (p : Packet) : Prop where
  first : Declared pre.first log r.first
  last : Declared pre.last log r.last
  mask : ∀ root, r.mask = some root → Declared pre.mask log root
  issued : GoldFri.Issued pre.folds log p.fri.commitments
  firstCalls : p.first.calls ⊆ log
  lastCalls : p.last.calls ⊆ log
  maskCalls : p.mask.calls ⊆ log
  friCalls : p.fri.calls ⊆ log

variable {suite : NativeFri.Suite} {log : History} {P : Nat} {r : Roots}
  {p : Packet} {pre : Prefixes} {context proof : Bytes}

noncomputable def fixed {A : Type} (nonce : Option Bytes) (tree : SaltedMerkle.Tree)
    (c : Code A) (P : Nat) (fit : depth P ≤ 30) (pre : History) (root : Pin) :=
  SaltedMerkle.fixed nonce tree (c.format (depth P+2) (Nat.add_le_add_right fit 2))
    pre root (EarlyGeometry.outer enc P) (EarlyGeometry.shift enc)

theorem stable {A : Type} {pre : History} {root : Pin} (decl : Event.declare root ∈ pre)
    (later : History) (nonce : Option Bytes) (tree : SaltedMerkle.Tree)
    (c : Code A) (P : Nat) (fit : depth P ≤ 30) :
    fixed nonce tree c P fit (later ++ pre) root = fixed nonce tree c P fit pre root :=
  SaltedMerkle.stable decl later nonce tree _ _ _

private theorem matched {A : Type} {nonce : Option Bytes} {tree : SaltedMerkle.Tree}
     {c : Code A} {ids : List Nat} {opening : Opening A}
    {input rest : Bytes} {root : Pin} {prior : History}
    (fit : depth P ≤ 30) (valid : NativeMerkle.Proper suite)
    (safe : Safe log) (decl : Declared prior log root)
    (logged : opening.calls ⊆ log) (range : InRange (depth P+2) ids)
    (ok : table suite.b3 nonce tree c (depth P) root ids input = some (opening,rest)) :
    Matches ids opening.rows (fun i => fixed nonce tree c P fit prior root (point P i)) := by
  obtain ⟨⟨later,rfl⟩,decl⟩ := decl
  have eq : (fun m => NativeMerkle.pin (suite.b3 m 32)) = NativeMerkle.digest valid := by
    funext m
    simp [NativeMerkle.pin,NativeMerkle.digest,valid m]
  rw [table, dif_pos (Nat.add_le_add_right fit 2), eq] at ok
  obtain ⟨⟨rows,tail⟩,hit,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  exact SaltedMerkle.authenticated (f:=c.format _ (Nat.add_le_add_right fit 2)) valid safe decl (GoldMerkle.distinct P fit) range logged hit

noncomputable def maskAt (P : Nat) (fit : depth P ≤ 30) (pre : Prefixes)
    (r : Roots) : E → E :=
  match r.mask with
  | none => fun _ => 0
  | some root => fixed r.saltNonce .mask cubic P fit pre.mask root

structure Observed (P : Nat) (fit : depth P ≤ 30) (pre : Prefixes)
    (r : Roots) (p : Packet) : Prop where
  first : Matches (indices (depth P) p.fri.draws) p.first.rows
    (fun i => fixed r.saltNonce .bits early P fit pre.first r.first (point P i))
  last : Matches (indices (depth P) p.fri.draws) p.last.rows
    (fun i => fixed r.saltNonce .helper late P fit pre.last r.last (point P i))
  mask : ∀ i ∈ paired (depth P+1) p.fri.draws,
    p.cell r i =
      some (maskAt P fit pre r (point P i))

theorem observed (fit : depth P ≤ 30) (valid : NativeMerkle.Proper suite)
    (safe : Safe log) (calls : Logged r pre log p)
    (ok : readChecked suite.b3 (2^depth P) context r proof = some p) :
    (∃ tail, GoldFri.readChecked suite.b3 (2^depth P) context proof = some (p.fri,tail)) ∧
    Observed P fit pre r p := by
  unfold readChecked at ok
  rw [Nat.log2_two_pow] at ok
  obtain ⟨⟨fri,s⟩,prefixRead,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨x,t⟩,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨y,u⟩,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨z,v⟩,hz,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  refine ⟨⟨s,prefixRead⟩,matched fit valid safe calls.first calls.firstCalls (range _ _) hx,
    matched fit valid safe calls.last calls.lastCalls (range _ _) hy,?_⟩
  intro i hi
  unfold maskAt Packet.cell
  unfold blind at hz
  cases eq : r.mask with
  | none => rfl
  | some root =>
    rw [eq] at hz
    exact matched fit valid safe (calls.mask root eq) calls.maskCalls (paired_range _ _) hz i hi

noncomputable def evaluation (P : Nat) (fit : depth P ≤ 30) (pre : Prefixes)
    (r : Roots) (eval : Eval) : E → E :=
  composition eval (EarlyGeometry.g enc P) (fixed r.saltNonce .bits early P fit pre.first r.first)
    (fixed r.saltNonce .helper late P fit pre.last r.last) (maskAt P fit pre r)

theorem composed (fit : depth P ≤ 30) {mix : Mix} {eval : Eval}
    (agree : ∀ i < 2^(depth P + 2), mix i (point P i) = eval (point P i))
    (seen : Observed P fit pre r p) (ok : p.check P r mix) :
    GoldFri.Composed P p.fri (evaluation P fit pre r eval) := by
  have hit (i : Nat) (hi : i ∈ paired (depth P+1) p.fri.draws) :
      p.fri.mixed.lookup i = some (evaluation P fit pre r eval (point P i)) := by
    have low : i ∈ indices (depth P) p.fri.draws := List.mem_append_left _ hi
    have high : rotate (depth P) i ∈ indices (depth P) p.fri.draws :=
      List.mem_append_right _ (List.mem_map_of_mem hi)
    have h := List.all_eq_true.mp ok i hi
    simp only [Packet.atRow,seen.first i low,seen.last i low,seen.first _ high,
      seen.last _ high,seen.mask i hi,Option.bind_eq_bind,Option.bind_some,
      GoldMerkle.next P fit,agree i (paired_range _ _ i hi)] at h
    exact of_decide_eq_true h
  intro i mem small
  have low := hit i (List.mem_flatMap.mpr ⟨i,mem,by simp [Nat.mod_eq_of_lt small]⟩)
  have high := hit (i+2^(depth P+1)) (List.mem_flatMap.mpr ⟨i,mem,by simp [Nat.mod_eq_of_lt small]⟩)
  rw [opposite P fit] at high
  exact ⟨low,high⟩

theorem checked (fit : depth P ≤ 30) {mix : Mix} {eval : Eval}
    (agree : ∀ i < 2^(depth P + 2), mix i (point P i) = eval (point P i))
    (valid : NativeMerkle.Proper suite)
    (safe : Safe log) (calls : Logged r pre log p)
    (ok : readChecked suite.b3 (2^depth P) context r proof = some p)
    (pass : p.check P r mix) :
    let t := GoldFri.transcript pre.folds p.fri.terminal p.fri.commitments
      (EarlyGeometry.outer enc P) GoldFri.shift
    let points := p.fri.draws.map (point P)
    Sampling.bound t = 2*2^depth P-1 ∧
      points ∈ Sampling.draws (EarlyGeometry.pairs enc P) 512 ∧
      ∀ x ∈ points, Combined.Checked t (evaluation P fit pre r eval) x := by
  obtain ⟨⟨_,read⟩,seen⟩ := observed fit valid safe calls ok
  exact GoldFri.checked valid safe calls.issued calls.friCalls read (composed fit agree seen pass)

#print axioms every_eq
#print axioms observed
#print axioms composed
#print axioms checked
end No.GoldTables
