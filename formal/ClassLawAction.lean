import ClassEqualityCaller
import ClassLawSource
import RefinementSignature

/- Check the function in the old registration. Neither the motive nor
   the eliminator being introduced can contribute a name to that check.
   Every constructor is then tested with the very same function. -/
namespace No.ClassLaw
set_option autoImplicit false
open EventText
open Classes (Registration hiddenKey)
open ClassEqualitySource (Request)
open ModuleClassDeclarations (Certificate)
open ModuleClassTransitions (stateTy outer)
open RefineSource (Expr)
open Explicit (Raw)
open Eliminators (Scoped Ref refs Forward)
open ClassEvaluation (environment measure reduce)

variable {src : ModuleSource.Source} (q : Request src) (c : Certificate q.assembly.probe)
    (k : Nat) (fn : Expr)

def context : ClassEqualityCaller.Context src := ⟨q.state,q.scope,q.bound,q.assembly,k,fn⟩

def endo (k : Nat) := Index.Ty.arr .one (stateTy k) (stateTy k)

-- Bound references and all slots starting at the private eliminator
-- are forbidden, including in arguments erased by the usage checker.
private def prior (r : Registration) : Ref → Bool
  | .bound _ => false
  | .global key => decide (key < hiddenKey r) && ((Foundation.signature r).globals key).isSome

structure Action where
  term : Raw
  flow : Usage.Flow
  called : ClassEqualityCaller.Valid (context q k fn) c term true (endo k)
  closed : Scoped 0 term
  earlier : ∀ j, Ref.global j ∈ refs 0 term → j < hiddenKey c.registration ∧
    ((Foundation.signature c.registration).globals j).isSome
  typed : (Foundation.signature c.registration).check
    (Foundation.action (Form.atom k).dataRaw) term = some flow
  used : Usage.run flow [] = some []
  under : ∃ u, {Foundation.signature c.registration with locals := [(.zero,(Form.atom k).dataRaw)]}.check
    (Foundation.action (Form.atom k).dataRaw) term = some u

-- Reserve the name-table work before constructing the proposal.
private def reserve (cost : Nat) : Nat → Expr → Nat → Option Nat
  | 0,_,_ => none
  | _+1,.name _,left => if cost ≤ left then some (left-cost) else none
  | n+1,.app f x,left+1 => do reserve cost n x (← reserve cost n f left)
  | _,_,_ => none

def action (inv : ModuleClassHeads.Inventory q.assembly c) (budget : Nat) :
    Option (Action q c k fn × Nat) := do
  let paid ← reserve (ModuleClassHeads.cost inv (outer c) k) 256 fn budget
  let (term,_) ← ClassEqualityCaller.build q inv 256 k fn
  let (⟨true,called⟩,left) ← ClassEqualityCaller.replay (context q k fn) c inv term paid (endo k)
    | failure
  if old : (refs 0 term).all (prior c.registration) then
    let σ := Foundation.signature c.registration
    let a := (Form.atom k).dataRaw
    let ⟨flow,checked⟩ ← (σ.check (Foundation.action a) term).attach
    if used : Usage.run flow [] = some [] then
      let ⟨u,under⟩ ← ({σ with locals := [(.zero,a)]}.check (Foundation.action a) term).attach
      have all := List.all_eq_true.mp old
      have closed : Scoped 0 term := fun j hit => False.elim (Bool.false_ne_true (all (.bound j) hit))
      return (⟨term,flow,called,closed,fun j hit => by simpa [prior] using all (.global j) hit,
        checked,used,⟨u,under⟩⟩,left)
  failure

variable {q c k fn}

-- Carry the remaining fuel across branches. A computation pays for
-- the terminal test too. Neither duplicate laws nor adjacent branches
-- receive a fresh allowance.
inductive Checks (a : Action q c k fn) : List (Nat × Raw) → Nat → Nat → Prop where
  | nil {fuel} : Checks a [] fuel fuel
  | cons {x xs fuel used left} :
      measure (environment c.registration) (min fuel 256) (.app a.term (.atom x.1)) =
        some (.atom x.1,used) →
      Checks a xs (fuel-used) left → Checks a (x::xs) fuel left

variable {a : Action q c k fn} {xs : List (Nat × Raw)} {fuel left : Nat}

theorem Checks.spent (h : Checks a xs fuel left) : xs.length + left ≤ fuel := by
  induction h with
  | nil => simp
  | @cons x xs fuel used left hit _ ih =>
    obtain ⟨le,exactCost⟩ := ClassEvaluation.measured hit
    have pos : 0 < used := by
      apply Nat.lt_of_not_ge
      intro missing
      have zero := (exactCost 0).mpr missing
      simp [ClassEvaluation.reduce_zero] at zero
    rw [List.length_cons]
    omega

theorem Checks.fixed (h : Checks a xs fuel left) :
    ∀ x ∈ xs, Forward (Foundation.signature c.registration).env
      (.app a.term (.atom x.1)) (.atom x.1) := by
  induction h with
  | nil => simp
  | cons hit _ ih =>
    obtain ⟨le,exactCost⟩ := ClassEvaluation.measured hit
    exact List.forall_mem_cons.mpr ⟨Foundation.class_forward
      (ClassEvaluation.forward ((exactCost 256).mpr (Nat.le_trans le (Nat.min_le_right ..)))),ih⟩

private def every (a : Action q c k fn) :
    (xs : List (Nat × Raw)) → (fuel : Nat) → Option {left // Checks a xs fuel left}
  | [],fuel => some ⟨fuel,.nil⟩
  | x::xs,fuel => do
    let ⟨(value,used),hit⟩ ← (measure (environment c.registration) (min fuel 256)
      (.app a.term (.atom x.1))).attach
    if ok : value = .atom x.1 then
      let ⟨left,tail⟩ ← every a xs (fuel-used)
      return ⟨left,.cons (by rw [ok] at hit; exact hit) tail⟩
    failure

def fixed (a : Action q c k fn) (d : DataBlock) (fuel : Nat) :
    Option {left // Checks a d.family.ctors fuel left} := do
  guard (d.ctors.length ≤ fuel)
  every a d.family.ctors fuel

-- The old signature must suffice to perform every constructor check
-- before either of the new slots is installed.
structure Checked (q : Request src) (c : Certificate q.assembly.probe) (law : Law) where
  source : Resolved q law
  resolved : resolve q law = some source
  fn : Action q c source.atom law.fn
  budget : Nat
  rest : Nat
  tested : Checks fn source.data.family.ctors budget rest

def All (q : Request src) (c : Certificate q.assembly.probe) (laws : List Law) :=
  ∀ law ∈ laws, Nonempty (Checked q c law)

private def visit (q : Request src) (c : Certificate q.assembly.probe)
    (inv : ModuleClassHeads.Inventory q.assembly c) :
    (laws : List Law) → Nat → Option {_left : Nat // All q c laws}
  | [],fuel => some ⟨fuel,by simp [All]⟩
  | law::laws,fuel => do
    -- Pay for the head table and all branch names before resolving.
    let charge := (1 + law.arms.length) * ModuleClassHeads.cost inv (outer c) 0
    guard (charge ≤ fuel)
    let ⟨s,hit⟩ ← (resolve q law).attach
    let (f,next) ← action q c s.atom law.fn inv (fuel-charge)
    guard (next ≤ fuel-charge)
    let ⟨rest,steps⟩ ← fixed f s.data next
    let ⟨left,tail⟩ ← visit q c inv laws rest
    return ⟨left,List.forall_mem_cons.mpr ⟨⟨⟨s,hit,f,next,rest,steps⟩⟩,tail⟩⟩

def check (q : Request src) (c : Certificate q.assembly.probe)
    (laws : List Law) (fuel : Nat) : Option {_left : Nat // All q c laws} := do
  match laws with
  | [] => return ⟨fuel,by simp [All]⟩
  | law::rest => visit q c (← ModuleClassHeads.inventory q.assembly c) (law::rest) fuel

#print axioms action
#print axioms Checks.spent
#print axioms Checks.fixed
#print axioms fixed
#print axioms check
end No.ClassLaw
