import LFRelativePlan

/- A bounded tree of ground applications. A rule names a genuine LF
   declaration. An arm instead points into the public table of sites.
   Site numbers are activation addresses, independent of LF names. -/
namespace No.LFRelative.Ground
set_option autoImplicit false
open Explicit (Raw)

structure Rule where
  head : Nat
  args : List (Kernel.Grade × Nat)
  out : Nat
  deriving DecidableEq

def Rule.needs (r : Rule) := r.args.map Prod.snd

mutual
inductive Derives (rs : List Rule) : Nat → Nat → Raw → Prop where
  | node {r : Rule} {h : Nat} {ts : List Raw} :
      r ∈ rs → Args rs h r.needs ts →
      Derives rs r.out (h+1) (Eliminators.apps (.atom r.head) ts)

inductive Args (rs : List Rule) : Nat → List Nat → List Raw → Prop where
  | nil {h : Nat} : Args rs h [] []
  | cons {h k : Nat} {t : Raw} {ks : List Nat} {ts : List Raw} :
      Derives rs k h t → Args rs h ks ts → Args rs h (k::ks) (t::ts)
end

abbrev Heights := Nat → Nat

def Ranks (rs : List Rule) (level : Heights) : Prop :=
  ∀ k h, (∃ t, Derives rs k h t) ↔ 0 < level k ∧ level k ≤ h

structure Arm where
  head : Nat
  kids : List Nat
  deriving DecidableEq, Repr

structure Site where
  goal : Nat
  height : Nat
  parent : Nat
  arms : List Arm
  deriving DecidableEq, Repr

abbrev Table := List Site

def height (ss : Table) : Nat := (ss[0]?.map Site.height).getD 0

def layout (ss : Table) : Select.Layout :=
  [[[0]] :: ss.zipIdx.map (fun (s,i) => [i] :: s.arms.map Arm.kids)]

def viable (level : Heights) (h : Nat) (r : Rule) : Bool :=
  0 < h && r.needs.all fun k => decide (0 < level k ∧ level k < h)

def options (rs : List Rule) (level : Heights) (k h : Nat) : List Rule :=
  rs.filter (fun r => decide (r.out = k) && viable level h r)

def Fits (ss : Table) (arm : Arm) (r : Rule) : Prop :=
  arm.head = r.head ∧ arm.kids.mapM (fun j => ss[j]?.map Site.goal) = some r.needs

structure Good (rs : List Rule) (level : Heights) (g : Nat) (ss : Table) : Prop where
  positive : 0 < level g
  root : ∃ s, ss[0]? = some s ∧ s.goal = g ∧ s.height = height ss
  live {i : Nat} {s : Site} : ss[i]? = some s → s.arms ≠ []
  unique {i : Nat} {s : Site} : ss[i]? = some s → (s.arms.map Arm.head).Nodup
  sound {i : Nat} {s : Site} {arm : Arm} : ss[i]? = some s → arm ∈ s.arms →
    ∃ r ∈ options rs level s.goal s.height, Fits ss arm r
  complete {i : Nat} {s : Site} {r : Rule} : ss[i]? = some s → r ∈ options rs level s.goal s.height →
    ∃ arm ∈ s.arms, Fits ss arm r
  nodup {i : Nat} {s : Site} {arm : Arm} : ss[i]? = some s → arm ∈ s.arms → arm.kids.Nodup
  child {i : Nat} {s : Site} {arm : Arm} {j : Nat} : ss[i]? = some s → arm ∈ s.arms → j ∈ arm.kids →
    ∃ v, ss[j]? = some v ∧ i < j ∧ v.parent = i ∧ v.height + 1 = s.height

#print axioms Good.child
end No.LFRelative.Ground
