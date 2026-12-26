import Applications
import LFRelativeTape

/- Correspond only original, named object declarations. Relative LF
   numbers the declarations of types and objects together. The event
   reader uses separate object slots and a tagged key space. -/
namespace No.LFProducer
set_option autoImplicit false
open Explicit (Raw)
open EventText (objectKey)
open LFRelative (Entry Preflight)
variable {source path : String} {old : Applications.Target source path}
    {p : Preflight source path}

structure Table where
  keys : Array Nat
  slots : Array (Option Nat)

-- Preserve declaration order in both directions. This pass proposes
-- the two arrays. The independent check below reads each pair back.
private def index (ds : List Entry) : Table := Id.run do
  let mut keys := #[]
  let mut slots := #[]
  for d in ds do
    match d.ty with
    | .universe => slots := slots.push none
    | _ =>
      let k := slots.size + 3
      slots := slots.push (some keys.size)
      keys := keys.push k
  return ⟨keys,slots⟩

private def matchesAt (t : Table) (ds : Array Entry) (j : Nat) (name : String) : Bool :=
  (t.keys[j]?).any fun k =>
    decide (3 ≤ k) && t.slots[k-3]?.join == some j &&
    (ds[k-3]?).any (fun d => d.name == name && d.ty != .universe)

private def aligned (t : Table) (ds : Array Entry) (os : List (String × EventText.Form)) :=
  os.zipIdx.all (fun x => matchesAt t ds x.2 x.1.1)

structure Names (old : Applications.Target source path) (p : Preflight source path) where
  table : Table
  goal : old.header.name = p.s.name
  size : table.keys.size = old.header.objects.length
  rows : aligned table p.s.decls.toArray old.header.objects

def names (old : Applications.Target source path) (p : Preflight source path) :
    Option (Names old p) := do
  let t := index p.s.decls
  if h : old.header.name = p.s.name ∧ t.keys.size = old.header.objects.length ∧
      aligned t p.s.decls.toArray old.header.objects then
    return ⟨t,h.1,h.2.1,h.2.2⟩
  failure

namespace Names
variable (n : Names old p)

def key (j : Nat) := n.table.keys[j]?

def slot (k : Nat) : Option Nat := do
  let j ← n.table.slots[k-3]?.join
  guard (n.key j == some k)
  return j

def toEvent (k : Nat) := (n.slot k).map objectKey

def toRelative (k : Nat) : Option Nat := do
  guard (k % 3 = 2)
  n.key (k/3)

-- The two subtrees share one allowance for expanded occurrences.
-- Bound references are copied only under their original binder.
private def walk (f : Nat → Option Nat) : Nat → Nat → Nat → Raw → Option (Raw × Nat)
  | 0,_,_,_ | _,_,0,_ => none
  | _+1,d,fuel+1,.var i => if i < d then some (.var i,fuel) else none
  | _+1,_,fuel+1,.atom i => (f i).map fun j => (.atom j,fuel)
  | h+1,d,fuel+1,.lam b => (walk f h (d+1) fuel b).map fun x => (.lam x.1,x.2)
  | h+1,d,fuel+1,.app a b => do
    let (u,left) ← walk f h d fuel a
    let (v,rest) ← walk f h d left b
    return (.app u v,rest)
  | _,_,_,_ => none

def forward (a : Raw) := (walk n.toEvent 256 0 32768 a).map Prod.fst
def backward (a : Raw) := (walk n.toRelative 256 0 32768 a).map Prod.fst

#print axioms names
#print axioms forward
#print axioms backward

private theorem checked {j k : Nat} (hit : n.key j = some k) :
    3 ≤ k ∧ n.table.slots[k-3]?.join = some j ∧
    ∃ d f, p.s.decls[k-3]? = some d ∧ d.ty ≠ .universe ∧
      old.header.objects[j]? = some (d.name,f) := by
  have bound := (Array.getElem?_eq_some_iff.mp hit).choose
  rw [n.size] at bound
  have item := List.getElem?_eq_getElem bound
  have pair := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    (show 0 ≤ j ∧ old.header.objects[j - 0]? = some old.header.objects[j] from ⟨Nat.zero_le _,item⟩)
  have pass := List.all_eq_true.mp n.rows _ pair
  unfold key at hit
  simp [matchesAt,hit,Option.any_eq_true] at pass
  obtain ⟨⟨ge,back⟩,d,fd,eq,obj⟩ := pass
  exact ⟨ge,back,d,old.header.objects[j].2,fd,obj,by rw [eq,item]⟩

theorem total {j : Nat} (lt : j < old.header.objects.length) :
    ∃ k, n.key j = some k := by
  rw [← n.size] at lt
  exact ⟨_,Array.getElem?_eq_getElem lt⟩

theorem named {j k : Nat} (hit : n.key j = some k) :
    ∃ i d f, k = i+3 ∧ p.s.decls[i]? = some d ∧
      old.header.objects[j]? = some (d.name,f) := by
  obtain ⟨ge,_,d,f,fd,_,item⟩ := n.checked hit
  exact ⟨k-3,d,f,by omega,fd,item⟩

theorem slot_key {j k : Nat} : n.slot k = some j ↔ n.key j = some k := by
  simp [slot,Option.bind_eq_some_iff,guard]
  exact fun hit => (n.checked hit).2.1

theorem toEvent_iff {j k : Nat} : n.toEvent k = some j ↔ n.toRelative j = some k := by
  simp only [toEvent,Option.map_eq_some_iff,n.slot_key,toRelative,Option.bind_eq_bind,Option.bind_eq_some_iff,
    guard,objectKey]
  constructor
  · rintro ⟨i,hit,rfl⟩
    rw [if_pos (by omega),show (3*i+2)/3 = i by omega]
    exact ⟨(),rfl,hit⟩
  · rintro ⟨u,ok,hit⟩
    split at ok
    · exact ⟨_,hit,by omega⟩
    · contradiction

private theorem flip {f g : Nat → Option Nat}
    (inv : ∀ i j, f i = some j → g j = some i)
    {h d fuel rest : Nat} {a b : Raw}
    (ok : walk f h d fuel a = some (b,rest)) : walk g h d fuel b = some (a,rest) := by
  induction h generalizing d fuel a b rest with
  | zero => simp [walk] at ok
  | succ h ih =>
    cases fuel with
    | zero => simp [walk] at ok
    | succ fuel =>
      cases a <;> simp only [walk,Option.map_eq_some_iff,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok <;>
        try contradiction
      case var i =>
        split at ok
        · cases ok; simp [walk, *]
        · contradiction
      case atom i =>
        obtain ⟨j,hit,eq⟩ := ok
        cases eq
        simp [walk,inv _ _ hit]
      case lam a =>
        obtain ⟨⟨v,k⟩,hit,eq⟩ := ok
        cases eq
        simp [walk,ih hit]
      case app x y =>
        obtain ⟨⟨u,k⟩,l,⟨v,m⟩,r,eq⟩ := ok
        cases eq
        simp [walk,ih l,ih r]

theorem forward_backward {a b : Raw} (ok : n.backward a = some b) :
    n.forward b = some a := by
  obtain ⟨⟨_,rest⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Option.map_eq_some_iff.mpr ⟨_,flip (fun _ _ => n.toEvent_iff.mpr) hit,rfl⟩

theorem backward_forward {a b : Raw} (ok : n.forward a = some b) :
    n.backward b = some a := by
  obtain ⟨⟨_,rest⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Option.map_eq_some_iff.mpr ⟨_,flip (fun _ _ => n.toEvent_iff.mp) hit,rfl⟩

#print axioms total
#print axioms named
#print axioms slot_key
#print axioms forward_backward
#print axioms backward_forward

-- Each occurrence retains its binder or the exact visible source name.
inductive Aligned (s : LFRelative.Source) (h : EventText.Header) : Nat → Raw → Raw → Prop where
  | bound {i d} : i < d → Aligned s h d (.var i) (.var i)
  | global {d i j x f} :
      s.decls[i]? = some x → x.ty ≠ .universe → h.objects[j]? = some (x.name,f) →
      Aligned s h d (.atom (i+3)) (.atom (objectKey j))
  | lam {d a b} : Aligned s h (d+1) a b → Aligned s h d (.lam a) (.lam b)
  | app {d a b x y} : Aligned s h d a b → Aligned s h d x y →
      Aligned s h d (.app a x) (.app b y)

private theorem alignedWalk
    {h d fuel rest : Nat} {a b : Raw}
    (ok : walk n.toEvent h d fuel a = some (b,rest)) :
    Aligned p.s old.header d a b := by
  induction h generalizing d fuel a b rest with
  | zero => simp [walk] at ok
  | succ h ih =>
    cases fuel with
    | zero => simp [walk] at ok
    | succ fuel =>
      cases a <;> simp only [walk,Option.map_eq_some_iff,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok <;>
        try contradiction
      case var i =>
        split at ok
        · cases ok; exact .bound (by assumption)
        · contradiction
      case atom i =>
        obtain ⟨j,hit,eq⟩ := ok
        cases eq
        obtain ⟨slot,hs,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨ge,_,_,_,fd,obj,item⟩ := n.checked (n.slot_key.mp hs)
        rw [← Nat.sub_add_cancel ge]
        exact .global fd obj item
      case lam a =>
        obtain ⟨⟨v,k⟩,hit,eq⟩ := ok
        cases eq
        exact .lam (ih hit)
      case app x y =>
        obtain ⟨⟨u,k⟩,l,⟨v,m⟩,r,eq⟩ := ok
        cases eq
        exact .app (ih l) (ih r)

theorem forward_aligned {a b : Raw} (ok : n.forward a = some b) :
    Aligned p.s old.header 0 a b := by
  obtain ⟨⟨_,_⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact n.alignedWalk hit

theorem backward_aligned {a b : Raw} (ok : n.backward a = some b) :
    Aligned p.s old.header 0 b a := n.forward_aligned (n.forward_backward ok)

#print axioms forward_aligned
#print axioms backward_aligned
end Names
end No.LFProducer
