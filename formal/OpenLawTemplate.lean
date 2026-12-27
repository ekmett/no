import OpenLawObservation
import PermutationInverse
import LFRelativeUsage

/- A hole reads a linear position. The ordered list across the complete
   neutral includes its head. Fixed syntax is copied exactly, including
   any erased occurrences of a variable that is also live elsewhere. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open Permutation (addresses)

inductive Template where
  | hole (ty : Raw)
  | fixed (term : Raw)
  | proj (side : Bool) (t : Template)
  | app (f x : Template)
  deriving DecidableEq

namespace Template

def demand : Template → List Raw
  | .hole a => [a]
  | .fixed _ => []
  | .proj _ t => t.demand
  | .app f x => f.demand ++ x.demand

def place : Template → List (Option Nat) → Option (Raw × List (Option Nat))
  | .hole _,some i::xs => some (.var i,xs)
  | .hole _,_ => none
  | .fixed t,xs => some (t,xs)
  | .proj side t,xs => do
    let (v,ys) ← t.place xs
    return (.proj side v,ys)
  | .app f x,xs => do
    let (g,ys) ← f.place xs
    let (v,zs) ← x.place ys
    return (.app g v,zs)

def fill (p : Template) (slots order : List Nat) : Option Raw := do
  let (t,[]) ← p.place (addresses slots order) | failure
  return t

def extract : Template → Raw → Option (List Nat)
  | .hole _,.var i => some [i]
  | .fixed u,t => if t = u then some [] else none
  | .proj side p,.proj other t => if side = other then p.extract t else none
  | .app f x,.app g v => return (← f.extract g) ++ (← x.extract v)
  | _,_ => none

variable {p : Template} {x : Raw} {is js slots : List Nat}
  {xs ys : List (Option Nat)}

theorem place_iff :
    p.place xs = some (x,ys) ↔ ∃ is, p.extract x = some is ∧ xs = is.map some ++ ys := by
  induction p generalizing x xs ys with
  | hole a =>
    cases x <;> cases xs with
    | nil => simp [extract,place]
    | cons i xs => cases i <;> simp [extract,place,eq_comm]
  | fixed t => simp [extract,place,eq_comm,and_assoc]
  | proj side p ih =>
    cases x <;> simp [place,extract,Option.bind_eq_some_iff,ih,and_assoc]
    constructor
    · rintro ⟨_,_,h,rfl,rfl,rfl⟩; exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩; exact ⟨_,_,h,rfl,rfl,rfl⟩
  | app f y l r =>
    cases x <;> simp [place,extract,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_,mid,lf,rx,rfl⟩
      obtain ⟨a,left,rfl⟩ := l.mp lf
      obtain ⟨b,right,rfl⟩ := r.mp rx
      exact ⟨_,⟨_,left,_,right,rfl⟩,by simp⟩
    · rintro ⟨_,⟨a,left,b,right,rfl⟩,rfl⟩
      exact ⟨_,b.map some ++ ys,l.mpr ⟨a,left,by simp⟩,r.mpr ⟨b,right,rfl⟩,rfl⟩

def rank (slots : List Nat) (i : Nat) : Option Nat :=
  if i ∈ slots then some (slots.idxOf i) else none

theorem rank_iff {i j : Nat} (nd : slots.Nodup) :
    rank slots i = some j ↔ slots[j]? = some i := by
  induction slots generalizing j with
  | nil => simp [rank]
  | cons k ks ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    by_cases h : i = k
    · subst i
      cases j <;> simp [rank]
      intro hit
      exact fresh (List.mem_of_getElem? hit)
    cases j <;> simp [rank,List.idxOf_cons,h,Ne.symm h,beq_eq_false_iff_ne.mpr (Ne.symm h)]
    rename_i m
    simpa [rank] using ih (j:=m) distinct

theorem ranks_iff (nd : slots.Nodup) :
    is.mapM (rank slots) = some js ↔ addresses slots js = is.map some := by
  induction is generalizing js with
  | nil => cases js <;> simp [addresses]
  | cons i is ih =>
    cases js <;> simp [List.mapM_cons,Option.bind_eq_some_iff,addresses]
    simp [rank_iff nd,ih,addresses]

def read (p : Template) (slots : List Nat) (x : Raw) : Option (List Nat) := do
  (← p.extract x).mapM (rank slots)

theorem fill_iff (nd : slots.Nodup) :
    p.fill slots js = some x ↔ p.read slots x = some js := by
  simp [fill,read,Option.bind_eq_some_iff,ranks_iff nd,place_iff]
  constructor
  · rintro ⟨a,_|bs,⟨is,h,eq⟩,r⟩
    · cases r; exact ⟨_,h,by simpa using eq⟩
    · contradiction
  · rintro ⟨xs,h,eq⟩; exact ⟨_,[],⟨_,h,by simpa using eq⟩,rfl⟩

#print axioms fill_iff
end Template
end No.OpenLaw
