import MerkleCalls
import GoldCubic
import EarlyGeometry

/- The Goldilocks row codec and indexed batch receiver. A fixed table
   is extracted from the history at root declaration. The assumption on
   hashes is local to recorded requests, as in MerklePrefix.batch. -/
namespace No.GoldMerkle
open Encoding MerklePrefix Merkle.Batch CheckedPaths
open Goldilocks (F p modulus)
open GoldCubic (E)

def value := PrimeField.val modulus

def word : BatchBytes.Reader F := fun bytes => do
  let block := bytes.take 8
  let x := decode block
  guard (block.length == 8 && x < p)
  return (Goldilocks.encoding.cast x, bytes.drop 8)

theorem word_iff {b tail x} :
    word b = some (x,tail) ↔ b = little 8 (value x) ++ tail := by
  constructor
  · intro ok
    unfold word at ok
    dsimp only at ok
    obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp only [guard, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at pass
    split at pass
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      have len : (b.take 8).length = 8 := h.1
      have dec := little_decode (b.take 8)
      rw [len] at dec
      rw [value,Goldilocks.encoding,PrimeField.val_cast,show modulus.q = p by rfl,
        Nat.mod_eq_of_lt h.2,dec,List.take_append_drop]
    · contradiction
  · rintro rfl
    have lt : value x < p := PrimeField.val_lt _ x
    have good := Nat.lt_trans lt (by decide : p < 256^8)
    have len := little_length 8 (value x)
    have left : (little 8 (value x) ++ tail).take 8 = little 8 (value x) := by
      conv => lhs; arg 1; rw [← len]
      exact List.take_left
    have right : (little 8 (value x) ++ tail).drop 8 = tail := by
      conv => lhs; arg 1; rw [← len]
      exact List.drop_left
    have w : Goldilocks.encoding.cast (value x) = x := PrimeField.cast_val _ _
    simp [word,guard,left,right,len,roundtrip good,lt,w]

private theorem many_iff {b tail xs} (n : Nat) :
    BatchBytes.many word n b = some (xs,tail) ↔
      xs.length = n ∧ b = cells 4 (xs.map value) ++ tail := by
  induction n generalizing b xs with
  | zero =>
    cases xs <;> simp [BatchBytes.many,cells,eq_comm]
  | succ n ih =>
    constructor
    · intro ok
      obtain ⟨⟨x,t⟩,hx,next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨ys,u⟩,hy,done⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
      obtain ⟨len,rfl⟩ := (ih).mp hy
      simp [len,word_iff.mp hx,cells,two_bytes]
    · rintro ⟨len,rfl⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have h := (ih (xs:=xs) (b:=cells 4 (xs.map value) ++ tail)).mpr
          ⟨Nat.succ.inj len, rfl⟩
        have hx := (word_iff (x:=x) (tail:=cells 4 (xs.map value) ++ tail)).mpr rfl
        simp only [BatchBytes.many,List.map_cons,cells,List.flatMap_cons,two_bytes,
          List.append_assoc] at h hx ⊢
        rw [hx]
        simp [h]

-- A cubic cell has three coordinates in the order 1,t,t². Its tag
-- is different from a row containing three independent base cells.
structure Code (A : Type) where
  degree : Nat
  width : Nat
  fit : degree*width < 256^8
  put : A → Fin (degree*width) → F
  get : (Fin (degree*width) → F) → A
  left : ∀ x, get (put x) = x
  right : ∀ xs, put (get xs) = xs

def base (w : Nat) (fit : w < 256^8) : Code (Fin w → F) where
  degree := 1
  width := w
  fit := by simpa using fit
  put x i := x ⟨i.val,by simpa using i.isLt⟩
  get x i := x ⟨i.val,by simp⟩
  left _ := rfl
  right _ := rfl

def early := base 8 (by decide)
def late := base 27 (by decide)

def cubic : Code E where
  degree := 3
  width := 1
  fit := by decide
  put x i := if i = 0 then x.c0 else if i = 1 then x.c1 else x.c2
  get x := ⟨x 0,x 1,x 2⟩
  left _ := rfl
  right xs := by
    funext i
    have : i = 0 ∨ i = 1 ∨ i = 2 := by exact (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases this with rfl | rfl | rfl <;> rfl

variable {A : Type}

def Code.repr (c : Code A) (x : A) := (List.ofFn (c.put x)).map value

def Code.emit (c : Code A) (x : A) := cells 4 (c.repr x)

def Code.read (c : Code A) : BatchBytes.Reader A := fun b => do
  let (xs,t) ← BatchBytes.many word (c.degree*c.width) b
  return (c.get (fun i => xs[i.val]?.getD 0),t)

theorem Code.read_iff (c : Code A) {b tail x} :
    c.read b = some (x,tail) ↔ b = c.emit x ++ tail := by
  constructor
  · intro ok
    obtain ⟨⟨xs,t⟩,h,done⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    obtain ⟨len,rfl⟩ := (many_iff _).mp h
    simp only [emit,repr,c.right]
    have eq : List.ofFn (fun i : Fin (c.degree*c.width) => xs[i.val]?.getD 0) = xs := by
      apply List.ext_getElem (by simp [len])
      intro i _ hi
      simp [List.getElem?_eq_getElem hi]
    rw [eq]
  · rintro rfl
    have got := (many_iff (c.degree*c.width) (xs:=List.ofFn (c.put x))
      (b:=c.emit x ++ tail) (tail:=tail)).mpr ⟨List.length_ofFn,rfl⟩
    simp [read,got,c.left]

theorem Code.unique (c : Code A) (x y : A) (eq : c.repr x = c.repr y) : x = y := by
  have same : c.read (c.emit x ++ []) = some (y,[]) :=
    c.read_iff.mpr (by rw [emit,emit,eq])
  rw [c.read_iff.mpr rfl] at same
  exact (Prod.mk.inj (Option.some.inj same)).1

def Code.format (c : Code A) (h : Nat) (fit : h ≤ 32) : Format A where
  q := p
  height := h
  width := c.degree*c.width
  header := "No/gold/merkle/row/v1".toUTF8.data.toList ++
    (little 8 c.degree ++ (little 8 (2^h) ++ little 8 c.width))
  limbs := 4
  fits := by decide
  size := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) fit) (by decide)
  columns := c.fit
  repr := c.repr
  arity := by simp [Code.repr]
  cells := by
    intro x y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact PrimeField.val_lt _ _
  unique := c.unique
  zero := c.get (fun _ => 0)
  blank := by
    simp only [repr,c.right]
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_replicate]
    rfl

theorem Code.leaf (c : Code A) (h : Nat) (fit : h ≤ 32) (i : Nat) (x : A) :
    (c.format h fit).leaf i x = "No/gold/merkle/row/v1".toUTF8.data.toList ++
      little 8 c.degree ++ little 8 (2^h) ++ little 8 c.width ++ little 8 i ++ c.emit x := by
  simp only [Format.leaf,format,emit,List.append_assoc]

theorem cubic_bytes (x : E) :
    cubic.emit x = little 8 (value x.c0) ++ little 8 (value x.c1) ++ little 8 (value x.c2) := by
  change cells 4 [value x.c0,value x.c1,value x.c2] = _
  simp only [cells,List.flatMap_cons,List.flatMap_nil,two_bytes,List.append_nil,List.append_assoc]

-- The verifier supplies a set of addresses. readBatch sorts, removes
-- duplicates and consumes only the corresponding rows and sibling path.
-- The first component records the actual receiver hash calls.
def receive (c : Code A) (h : Nat) (fit : h ≤ 32) (hash : Bytes → Pin) (root : Pin)
    (ids : List Nat) (input : Bytes) : History × Option (Rows A × Bytes) :=
  if c.width = 0 then ([],none) else
  match BatchBytes.readBatch c.read h ids input with
  | none => ([],none)
  | some (batch,rest) =>
    let result := MerkleCalls.collect (c.format h fit) hash .raw ids batch
    (result.1, if result.2 = some root.val then some (batch.index ids,rest) else none)

variable {G : Type} [Lean.Grind.Field G] {suite : NativeFri.Suite}

noncomputable def oracle (c : Code A) (h : Nat) (fit : h ≤ 32)
    (pre : History) (root : Pin) (g s : G) :=
  NativeMerkle.points pre (c.format h fit) .raw root.val g s

-- Histories have the latest event first. Only the prechallenge suffix
-- enters oracle, regardless of how many other trials precede this read.
theorem authenticated {c : Code A} {h : Nat} {fit : h ≤ 32} {root : Pin}
    {ids : List Nat} {input tail : Bytes} {rows : Rows A} {g s : G}
    {pre later : History} (valid : NativeMerkle.Proper suite)
    (safe : Safe (later ++ pre)) (decl : Event.declare root ∈ pre)
    (sep : (Coset.points (2^h) g s).Nodup) (range : InRange h ids)
    (calls : (receive c h fit (NativeMerkle.digest valid) root ids input).1 ⊆ later ++ pre)
    (ok : (receive c h fit (NativeMerkle.digest valid) root ids input).2 = some (rows,tail)) :
    Matches ids rows (fun i => oracle c h fit pre root g s (s*g^i)) := by
  unfold receive at ok calls
  split at ok <;> try contradiction
  rename_i width
  rw [if_neg width] at calls
  split at ok <;> try contradiction
  rename_i batch rest read
  rw [read] at calls
  dsimp only at ok calls
  split at ok <;> try contradiction
  rename_i passed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  have pin : NativeMerkle.pin root.val = root := by
    simp [NativeMerkle.pin,root.property]
  have declared : Event.declare (NativeMerkle.pin root.val) ∈ pre := by rwa [pin]
  rw [MerkleCalls.erase] at passed
  have logged := MerkleCalls.calls valid root.property (List.mem_append_right later declared)
    calls passed
  have hit := NativeMerkle.calls_match (g:=g) (s:=s) safe sep range logged passed
  rw [NativeMerkle.stable declared later] at hit
  exact hit

-- Logarithm k refers to the trace length n. Table queries read both
-- signs in the fourfold domain and the corresponding next rows. The
-- mask and each FRI layer use only the signed addresses.
def rotate (k i : Nat) := (i+4) % (2^(k+2))

def indices (k : Nat) (ids : List Nat) :=
  let signs := paired (k+1) ids
  signs ++ signs.map (rotate k)

theorem range (k : Nat) (ids : List Nat) : InRange (k+2) (indices k ids) := by
  intro i hi
  rcases List.mem_append.mp hi with left | right
  · exact paired_range _ _ i left
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp right
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

open EarlyGeometry
abbrev enc := GoldCubic.encoding

def point (P i : Nat) := shift enc * outer enc P ^ i

private theorem rotated (a b c : G) : a * (b*c) = c * (a*b) := by grind
private theorem neg (a b : G) : a * (b * -1) = -(a*b) := by grind

theorem next (P : Nat) (fit : depth P ≤ 30) (i : Nat) :
    point P (rotate (depth P) i) = g enc P * point P i := by
  have turn := FFT.root_cycle (outer_ok enc P fit)
  have mod : (outer enc P)^((i+4)%2^(depth P+2)) = (outer enc P)^(i+4) := by
    conv => rhs; arg 2; rw [← Nat.mod_add_div (i+4) (2^(depth P+2))]
    rw [Lean.Grind.Semiring.pow_add (outer enc P),← Coset.power_power,turn]
    have unit (k : Nat) : (1:E)^k = 1 := by
      induction k with
      | zero => exact Lean.Grind.Semiring.pow_zero _
      | succ n ih => rw [Lean.Grind.Semiring.pow_succ,ih,Lean.Grind.Semiring.one_mul]
    rw [unit,Lean.Grind.Semiring.mul_one]
  unfold point rotate g
  rw [mod,Lean.Grind.Semiring.pow_add]
  exact rotated ..

theorem opposite (P : Nat) (fit : depth P ≤ 30) (i : Nat) :
    point P (i + 2^(depth P+1)) = -point P i := by
  have h := half enc P fit
  rw [← Nat.pow_succ'] at h
  unfold point
  rw [Lean.Grind.Semiring.pow_add,h]
  exact neg ..

-- A trial may have arbitrary other calls. Every premise concerns
-- the actual byte receiver and one common declaration-time prefix.
structure Trial (valid : NativeMerkle.Proper suite) (c : Code A) (h : Nat) (fit : h ≤ 32)
    (root : Pin) (pre : History) (ids : List Nat) (rows : Rows A) where
  later : History
  input : Bytes
  tail : Bytes
  safe : Safe (later ++ pre)
  declared : Event.declare root ∈ pre
  logged : (receive c h fit (NativeMerkle.digest valid) root ids input).1 ⊆ later ++ pre
  checked : (receive c h fit (NativeMerkle.digest valid) root ids input).2 = some (rows,tail)

variable (P : Nat) (fit : depth P ≤ 30) {pre : History} {root : Pin}
    {c : Code A} {ids : List Nat} {rows : Rows A} {valid : NativeMerkle.Proper suite}

noncomputable def fixed (c : Code A) (P : Nat) (fit : depth P ≤ 30) (pre : History)
    (root : Pin) := oracle c (depth P+2) (Nat.add_le_add_right fit 2) pre root (outer enc P) (shift enc)

include fit in
theorem distinct : (Coset.points (2^(depth P+2)) (outer enc P) (shift enc)).Nodup := by
  rw [Nat.pow_succ']
  exact Coset.distinct (k:=depth P+1) (outer_ok enc P fit) GoldCubic.odd (shift_nonzero enc)

theorem tables
    (trial : Trial valid c (depth P+2) (Nat.add_le_add_right fit 2) root pre (indices (depth P) ids) rows) :
    Matches (indices (depth P) ids) rows (fun i => fixed c P fit pre root (point P i)) := by
  exact authenticated valid trial.safe trial.declared (distinct P fit)
    (range _ _) trial.logged trial.checked

theorem mask {cells : Rows E}
    (trial : Trial valid cubic (depth P+2) (Nat.add_le_add_right fit 2) root pre (paired (depth P+1) ids) cells) :
    Matches (paired (depth P+1) ids) cells (fun i => fixed cubic P fit pre root (point P i)) := by
  exact authenticated valid trial.safe trial.declared (distinct P fit)
    (paired_range _ _) trial.logged trial.checked

theorem signed
    (trial : Trial valid c (depth P+2) (Nat.add_le_add_right fit 2) root pre
      (indices (depth P) ids) rows) {i} (hi : i ∈ ids) (lt : i < 2^(depth P+1)) :
    let t := fixed c P fit pre root
    let j := i + 2^(depth P+1)
    rows.lookup i = some (t (point P i)) ∧
    rows.lookup j = some (t (-point P i)) ∧
    rows.lookup (rotate (depth P) i) = some (t (g enc P * point P i)) ∧
    rows.lookup (rotate (depth P) j) = some (t (g enc P * (-point P i))) := by
  intro t j
  have hits := tables P fit trial
  have both {l} (mem : l ∈ paired (depth P+1) ids) :
      rows.lookup l = some (t (point P l)) ∧
      rows.lookup (rotate (depth P) l) = some (t (g enc P * point P l)) := by
    refine ⟨hits _ (List.mem_append_left _ mem),?_⟩
    rw [← next P fit l]
    exact hits _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  have pos := both (l:=i) (List.mem_flatMap.mpr ⟨i,hi,by simp [Nat.mod_eq_of_lt lt]⟩)
  have neg := both (l:=j) (List.mem_flatMap.mpr ⟨i,hi,by simp [j,Nat.mod_eq_of_lt lt]⟩)
  have step : point P j = -point P i := opposite P fit i
  rw [step] at neg
  exact ⟨pos.1,neg.1,pos.2,neg.2⟩

-- Both histories extend the same prefix. The sets of draws need not
-- coincide, and a rotated read may meet a direct read in another trial.
theorem same {ids' : List Nat} {rows' : Rows (Fin 8 → F)}
    {first : Rows (Fin 8 → F)}
    (one : Trial valid early (depth P+2) (Nat.add_le_add_right fit 2) root pre
      (indices (depth P) ids) first)
    (two : Trial valid early (depth P+2) (Nat.add_le_add_right fit 2) root pre
      (indices (depth P) ids') rows')
    {i} (a : i ∈ indices (depth P) ids) (b : i ∈ indices (depth P) ids') :
    first.lookup i = rows'.lookup i :=
  (tables P fit one i a).trans (tables P fit two i b).symm

theorem roundtrip (c : Code A) (x : A) : BatchBytes.RoundTrip c.read c.emit x :=
  fun _ => c.read_iff.mpr rfl

#guard word (little 8 p) == none
#guard word (little 7 1) == none
#guard
  let x := GoldCubic.ofTriple (1,p-1,42)
  let bytes := little 8 1 ++ little 8 (p-1) ++ little 8 42
  cubic.emit x == bytes && cubic.read (bytes ++ [7]) == some (x,[7]) &&
    cubic.read (little 8 0 ++ little 8 p ++ little 8 0) == none
#guard
  let x := GoldCubic.ofTriple (1,2,3)
  let row := fun i : Fin 3 => Goldilocks.encoding.cast (i.val+1)
  let triple := base 3 (by decide)
  cubic.emit x == triple.emit row &&
    (cubic.format 4 (by decide)).leaf 3 x != (triple.format 4 (by decide)).leaf 3 row

#print axioms Code.read_iff
#print axioms authenticated
#print axioms signed
#print axioms mask
#print axioms same
end No.GoldMerkle
