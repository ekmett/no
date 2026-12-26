import Std.Data.TreeMap.Lemmas
import OpenLawFocus
import OpenLawRows
import ChoiceRows
import RawDistinct

/- Label only the rows mentioned by the comparison. Substitution acts
   on the open terms before lookup. A comparison never traverses the
   product of the two sets of callers. -/
namespace No.OpenLaw.Related
set_option autoImplicit false
open Explicit (Raw)
open ChoiceRelation (Endpoint)
open EventText.CoreReduct (visit)

variable {q : Request} {s : Service q} {a t body : Raw} {m : Menu}
  {e : Side s a t} {js : List Nat}

private theorem member_bound {ns : List Nat} {i n j : Nat}
    (valid : ChoiceTape.Within ns js) (atRow : ns[i]? = some n)
    (chosen : js[i]? = some j) : j < n := by
  induction valid generalizing i with
  | nil => simp at chosen
  | cons lt _ ih =>
    cases i with
    | zero => cases atRow; cases chosen; exact lt
    | succ i => exact ih atRow chosen

-- A constant constrains the opposite side's row. Its repeated
-- value is independent of which ordinal was chosen there.
structure Column (m : Menu) (e : Side s a t) where
  path : Path
  pos : Nat
  items : List Raw
  atRow : m.rowAt path = some pos
  atTable : m.fields[pos]? = some items
  selected : e.path = some path ∨ e.path = none

private def column (m : Menu) (e : Side s a t) (other : Option Path) :
    Option (Column m e) := do
  let p ← e.path <|> other
  let ⟨i,row⟩ ← (m.rowAt p).attach
  let ⟨items,table⟩ ← (m.fields[i]?).attach
  if seen : e.path = some p ∨ e.path = none then return ⟨p,i,items,row,table,seen⟩
  failure

def Column.values (d : Column m e) := d.items.map e.value

private theorem Column.reduct (d : Column m e) (hit : m.choices body = some js) :
    ∃ j u, js[d.pos]? = some j ∧ d.values[j]? = some u ∧ e.run body = some u := by
  obtain ⟨j,pick,position⟩ := Menu.slot_selected hit d.atRow d.atTable
  have bound : j < d.items.length :=
    member_bound (Menu.chosen hit).2 (by simp [Menu.widths,d.atTable]) pick
  let x := d.items[j]
  have got : d.items[j]? = some x := List.getElem?_eq_getElem bound
  refine ⟨j,e.value x,pick,by simp [values,got],?_⟩
  have same := d.selected
  cases e with
  | constant => rfl
  | selected c =>
    have path : c.path = d.path := Option.some.inj (same.resolve_right (by simp [Side.path]))
    simp [Side.run,Side.value,path,position,got]

-- Group by the ordinary structural hash, retaining all full keys.
-- Insertion prepends without comparing terms. The recorded group size
-- bounds the number of structural comparisons at a later lookup.
private structure Bucket where
  entries : List (Raw × Nat) := []
  count : Nat := 0
  size : entries.length = count := by rfl

private abbrev Table := Std.TreeMap UInt64 Bucket

private def bucket (d : Table) (t : Raw) : Bucket := d[hash t]?.getD {}

private def lookup (d : Table) (t : Raw) := (bucket d t).entries.lookup t

private def insert (d : Table) (x : Raw) (i : Nat) : Table :=
  let b := bucket d x
  d.insert (hash x) ⟨(x,i)::b.entries,b.count+1,by simp [b.size]⟩

private theorem lookup_insert (d : Table) (x y : Raw) (i : Nat) :
    lookup (insert d y i) x = if y = x then some i else lookup d x := by
  by_cases same : y = x
  · subst y; simp [lookup,bucket,insert]
  by_cases h : hash y = hash x <;>
    simp [lookup,bucket,insert,List.lookup_cons,Std.TreeMap.getElem?_insert,h,same,beq_eq_false_iff_ne.mpr (Ne.symm same)]

-- Reverse-check every lookup. The out-of-range result is unreachable
-- on either row, because every indexed term has a position.
private structure Names where
  index : Table
  back : Array Raw

private def Names.label (d : Names) (t : Raw) :=
  let i := (lookup d.index t).getD d.back.size
  if d.back[i]? = some t then i else d.back.size

private def index (xs : List (Raw × Nat)) (start : Table) :=
  xs.foldl (fun d v => insert d v.1 v.2) start

-- Repeated terms, including constant endpoints, can replace an earlier
-- index only with another position of the very same expression.
private theorem indexed {xs : List Raw} {rows : List (Raw × Nat)} {d : Table}
    (stored : ∀ (x : Raw) (i : Nat), lookup d x = some i → xs[i]? = some x)
    (valid : ∀ v ∈ rows, xs[v.2]? = some v.1)
    (x : Raw) (hit : x ∈ rows.map Prod.fst ∨ (lookup d x).isSome) :
    ∃ i, lookup (index rows d) x = some i ∧ xs[i]? = some x := by
  induction rows generalizing d with
  | nil =>
    obtain ⟨i,atI⟩ := Option.isSome_iff_exists.mp (hit.resolve_left (by simp))
    exact ⟨i,atI,stored x i atI⟩
  | cons t ts ih =>
    rcases t with ⟨y,j⟩
    simp only [List.forall_mem_cons] at valid
    apply ih (d:=insert d y j) _ valid.2
    · simp only [List.map_cons,List.mem_cons] at hit
      rw [lookup_insert]
      split <;> simp_all <;> grind
    · intro z i h
      rw [lookup_insert] at h
      split at h
      · rename_i eq
        cases h
        exact eq ▸ valid.1
      · exact stored z i h

private def names (xs : List Raw) : Names := ⟨index xs.zipIdx ∅,xs.toArray⟩

private theorem kept {xs : List Raw} {x : Raw} (hit : x ∈ xs) :
    (names xs).back[(names xs).label x]? = some x := by
  have good : ∀ v ∈ xs.zipIdx, xs[v.2]? = some v.1 := by
    intro v inList
    obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp inList
    simp [List.getElem?_zipIdx] at atJ
    obtain ⟨t,slot,eq⟩ := atJ
    subst v
    exact slot
  obtain ⟨i,found,slot⟩ := indexed (d:=∅) (by simp [lookup,bucket]) good x (.inl (by simpa))
  simp [names,Names.label,found,slot]

private theorem Names.exact {d : Names} {x : Raw} (hit : d.back[d.label x]? = some x)
    (y : Raw) : d.label x = d.label y ↔ x = y := by
  refine ⟨fun same => ?_,fun eq => congrArg d.label eq⟩
  rw [same,label] at hit
  split at hit
  · rename_i eq
    exact Option.some.inj (hit.symm.trans eq)
  · simp at hit

private def Column.mark (d : Column m e) (k : Names) (xs : List Raw) : Endpoint :=
  ⟨d.pos,xs.map k.label⟩

private theorem Column.fits (d : Column m e) (k : Names) :
    (d.mark k d.values).Fits m.widths := by
  simp [mark,Endpoint.Fits,values,Menu.widths,d.atTable]

private theorem Column.observed (d : Column m e) (k : Names)
    (hit : m.choices body = some js) :
    ∃ x ∈ d.values, e.run body = some x ∧ (d.mark k d.values).lookup js = some (k.label x) := by
  obtain ⟨j,x,slot,seen,red⟩ := d.reduct hit
  exact ⟨x,List.mem_of_getElem? seen,red,by simp [mark,Endpoint.lookup,slot,seen]⟩

variable {c : Claim}

structure Pair (m : Menu) (r : Test s c) where
  left : Column m r.left
  right : Column m r.right

structure Labeled (m : Menu) (r : Test s c) where
  row : ChoiceRelation.Observation
  dimensions : row.left.Fits m.widths ∧ row.right.Fits m.widths
  exact : ∀ {body js}, m.choices body = some js → (row.Agrees js ↔ r.Agrees body)

-- A pinned expression is independent of the digit. Index and compare it
-- only once, then replicate its proven label over the opposite row.
private def Column.keys (d : Column m e) :=
  match e with
  | .constant .. => [t]
  | .selected .. => d.values

private theorem Column.mem {d : Column m e} {x} (hit : x ∈ d.values) : x ∈ d.keys := by
  cases e with
  | constant =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact List.mem_cons_self
  | selected => exact hit

private def Column.label (d : Column m e) (k : Names) (xs : List Raw) : Endpoint :=
  match e with
  | .constant .. => ⟨d.pos,List.replicate d.items.length (k.label t)⟩
  | .selected .. => d.mark k xs

private theorem Column.label_eq (d : Column m e) (k : Names) :
    d.label k d.keys = d.mark k d.values := by
  cases e <;> simp [label,mark,values,keys,Function.comp_def,Side.value,List.map_const']

-- Exact labels on the entire union. In particular two different right
-- expressions absent on the left still have different labels.
private theorem Pair.label_exact {r : Test s c} (d : Pair m r) {x : Raw}
    (hit : x ∈ d.left.values ∨ x ∈ d.right.values) (y : Raw) :
    let k := names (d.left.keys ++ d.right.keys)
    k.label x = k.label y ↔ x = y :=
  Names.exact (kept (List.mem_append.mpr (hit.imp Column.mem Column.mem))) y

private def Pair.mark {r : Test s c} (d : Pair m r) (xs ys : List Raw) (k : Names)
    (l : xs = d.left.keys) (h : ys = d.right.keys) (idx : k = names (xs ++ ys)) :
    Labeled m r :=
  ⟨⟨d.left.label k xs,d.right.label k ys⟩,by
    rw [l,h,Column.label_eq,Column.label_eq]
    exact ⟨d.left.fits k,d.right.fits k⟩,by
    intro body js hit
    obtain ⟨x,mem,lhs,first⟩ := d.left.observed k hit
    obtain ⟨y,_,rhs,second⟩ := d.right.observed k hit
    change (∃ n, (d.left.label k xs).lookup js = some n ∧
      (d.right.label k ys).lookup js = some n) ↔ _
    rw [l,h,Column.label_eq,Column.label_eq]
    simp [first,second,Test.Agrees,lhs,rhs,eq_comm]
    rw [idx,l,h]
    exact d.label_exact (.inl mem) y⟩

-- Each reference pays for a full syntax walk, including repeated
-- mentions of one component. A variable permutation replaces one
-- node by one node. Account for reversing and scanning that vector,
-- plus structural hashing, before constructing the new terms.
private def pay (price fuel : Nat) (x : Raw) : Option Nat := do
  let n := fuel / price
  let rest ← visit x n
  return fuel - (n-rest)*price

private def Column.reserve (d : Column m e) (fuel : Nat) : Option Nat :=
  match e with
  | .selected op => d.items.foldlM (pay (8 + 2*op.args.length)) fuel
  | .constant .. => do
    let n := d.items.length
    guard (n ≤ fuel)
    pay 8 (fuel-n) t

private def prepare (m : Menu) (n : Nat) (r : Test s c) (fuel : Nat) :
    Option (Pair m r × Nat) := do
  let length := (r.left.path.getD []).length + (r.right.path.getD []).length
  let price := (2+length)*(n+1)
  guard (price ≤ fuel)
  let x ← column m r.left r.right.path
  let y ← column m r.right r.left.path
  let left ← x.reserve (fuel-price)
  let left ← y.reserve left
  return (⟨x,y⟩,left)

-- A failed hash lookup still costs a tree lookup. Charge all possible
-- full-key comparisons inside the actual group and one reverse check.
private def compareCost (d : Names) (fuel : Nat) (t : Raw) : Option Nat :=
  pay ((bucket d.index t).count+1) fuel t

private def Pair.reserve {r : Test s c} (p : Pair m r) (fuel : Nat) :
    Option ((Unit → Labeled m r) × Nat) := do
  let xs := p.left.keys
  let ys := p.right.keys
  let n := xs.length + ys.length
  let price := (1 + n.log2) * (4*n)
  guard (price ≤ fuel)
  let k := names (xs ++ ys)
  let after ← xs.foldlM (compareCost k) (fuel-price)
  let left ← ys.foldlM (compareCost k) after
  return ((fun _ => p.mark xs ys k rfl rfl rfl),left)

-- Both preflight passes retain the corresponding checked test at
-- exactly the same position (accumulating results in reverse order).
private def advance {α : Type} {P : Entry s → Type} (entry : α → Entry s)
    (step : ∀ x, Nat → Option (P (entry x) × Nat))
    (state : List (Sigma P) × Nat) (x : α) : Option (List (Sigma P) × Nat) := do
  let (y,fuel) ← step x state.2
  return (⟨entry x,y⟩ :: state.1,fuel)

private theorem covered {α : Type} {P : Entry s → Type} {entry : α → Entry s}
    {step : ∀ x, Nat → Option (P (entry x) × Nat)}
    {xs : List α} {initial out : List (Sigma P) × Nat}
    (hit : xs.foldlM (advance entry step) initial = some out) :
    out.1.map Sigma.fst = (xs.map entry).reverse ++ initial.1.map Sigma.fst := by
  induction xs generalizing initial with
  | nil => cases hit; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at hit
    obtain ⟨v,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp one
    cases eq
    rw [ih rest]
    simp

structure Conditions (m : Menu) (b : Batch s) where
  tests : List ChoiceRelation.Observation
  remaining : Nat
  fits : ChoiceRelation.WellFormed m.widths tests
  exact : ∀ {body js}, m.choices body = some js →
    (ChoiceRelation.Valid m.widths tests js ↔ ∀ e ∈ b.reversed, e.2.Agrees body)

-- First reserve all substitutions, then all full-key comparisons.
-- Construct no numeric row until the complete list fits.
def conditions (m : Menu) (b : Batch s) (fuel : Nat) : Option (Conditions m b) := do
  let n := m.fields.length
  let prep := advance (P:=fun e : Entry s => Pair m e.2) id fun e => prepare m n e.2
  let ⟨(xs,rest),one⟩ ← (b.reversed.foldlM prep ([],fuel)).attach
  let count := advance (P:=fun e : Entry s => Unit → Labeled m e.2)
    (fun x : (e : Entry s) × Pair m e.2 => x.1) fun x => x.2.reserve
  let ⟨(rows,left),two⟩ ← (xs.foldlM count ([],rest)).attach
  have same : rows.map Sigma.fst = b.reversed := by
    have first : xs.map Sigma.fst = b.reversed.reverse := by simpa using covered one
    simpa [first] using covered two
  let tests := rows.reverse.map fun x => (x.2 ()).row
  return ⟨tests,left,⟨m.width_pos,by
    intro obs hit
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp hit
    exact (row.2 ()).dimensions⟩,by
    intro body js hit
    simp only [ChoiceRelation.Valid,(Menu.chosen hit).2,true_and,tests,List.forall_mem_map]
    conv => rhs; rw [← same]
    simp only [List.mem_reverse,List.forall_mem_map]
    exact forall_congr' fun d => forall_congr' fun _ => (d.2 ()).exact hit⟩

#print axioms conditions
end No.OpenLaw.Related
