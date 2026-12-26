import LFGroundOpen
import LFGroundRules

/- Open a nonempty linear telescope and reuse the closed rule extractor
   on the original declarations. Locals are numbered from the innermost
   binder. The first local head follows every user declaration. -/
namespace No.LFRelative.Ground.Open
set_option autoImplicit false
open Explicit (Raw)
open Usage (Flow)
open Kernel (Grade)
open Eliminators (apps)

private def terminal (s : Source) (k : Nat) : Source :=
  {s with goal := .atom k, binders := []}

def extract (s : Source) : Option Spec := do
  let (bs,k) ← components s.decls.toArray s.decls.length s.goal
  guard (bs ≠ [] ∧ (∀ b ∈ bs, b.1 = .one) ∧
    s.binders.length = bs.length ∧ ∀ b ∈ s.binders, b ∈ ["arrow","pi","implicit"])
  let (rules,g) ← Ground.extract (terminal s k)
  return ⟨rules,(bs.map Prod.snd).reverse,g,3+s.decls.length⟩

mutual
inductive Calls (p : Spec) : Nat → Raw → Flow → Prop where
  | var {i k : Nat} : p.locals[i]? = some k → Calls p k (.var i) (.read i)
  | global {r : Rule} {ts : List Raw} {u : Flow} :
      r ∈ p.rules → CallArgs p r.args ts .skip u → Calls p r.out (apps (.atom r.head) ts) u

inductive CallArgs (p : Spec) : List (Grade × Nat) → List Raw → Flow → Flow → Prop where
  | nil {u : Flow} : CallArgs p [] [] u u
  | cons {q : Grade} {k : Nat} {x : Raw} {v : Flow} {bs : List (Grade × Nat)}
      {ts : List Raw} {u w : Flow} :
      Calls p k x v → CallArgs p bs ts (.seq u (Quantitative.arg q v)) w →
      CallArgs p ((q,k)::bs) (x::ts) u w
end

variable {s : Source} {p : Spec} {r : Rule}

def linear (ks : List Nat) : List (Grade × Nat) := ks.map fun k => (.one,k)

private theorem recover {bs : List (Grade × Nat)} (all : ∀ b ∈ bs, b.1 = .one) :
    linear (bs.map Prod.snd) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨q,k⟩ := b
    obtain ⟨rfl,tail⟩ := List.forall_mem_cons.mp all
    exact congrArg ((Grade.one,k) :: ·) (ih tail)

private theorem split (ok : extract s = some p) :
    Ground.extract (terminal s p.goal) = some (p.rules,p.goal) ∧
    p.cut = 3+s.decls.length ∧ p.locals ≠ [] ∧
    s.goal = bind (linear p.locals.reverse) p.goal ∧
    (∀ k ∈ p.locals, Nominal s s.decls.length k) ∧
    s.binders.length = p.locals.length ∧ ∀ b ∈ s.binders, b ∈ ["arrow","pi","implicit"] := by
  simp [extract,guard,Option.bind_eq_some_iff,-List.mem_cons] at ok
  obtain ⟨bs,k,opened,⟨ne,grades,len,tags⟩,rs,g,closed,rfl⟩ := ok
  have same : k = g := Raw.atom.inj (Ground.exact_goal closed)
  subst g
  obtain ⟨atGoal,_,domains⟩ := components_ok opened
  have eq := recover (bs:=bs) (fun b => grades b.1 b.2)
  refine ⟨closed,rfl,by simp [ne],by simpa [eq] using atGoal,?_,by simpa using len,tags⟩
  intro a ha
  simp at ha
  obtain ⟨q,mem⟩ := ha
  exact domains (q,a) mem

variable (ok : extract s = some p)
include ok

-- Ground.rule_at and Ground.complete apply to this same declaration list.
theorem declarations :
    Ground.extract {s with goal := .atom p.goal, binders := []} = some (p.rules,p.goal) :=
  (split ok).1

theorem head_lt (mem : r ∈ p.rules) : r.head < p.cut := by
  obtain ⟨i,d,slot,head,_⟩ := Ground.rule_at (split ok).1 mem
  have lt : i < s.decls.length := (List.getElem?_eq_some_iff.mp slot).choose
  rw [head,(split ok).2.1,Nat.add_comm i]
  exact Nat.add_lt_add_left lt _

theorem declared (mem : r ∈ p.rules) :
    s.signature.globals r.head = some (bind r.args r.out) :=
  Ground.declared (s:=terminal s p.goal) (split ok).1 mem

theorem goal : s.goal = bind (linear p.locals.reverse) p.goal :=
  (split ok).2.2.2.1

theorem scope :
    p.cut = 3+s.decls.length ∧ p.locals ≠ [] ∧ Nominal s s.decls.length p.goal ∧
    (∀ k ∈ p.locals, Nominal s s.decls.length k) ∧
    s.binders.length = p.locals.length ∧ ∀ b ∈ s.binders, b ∈ ["arrow","pi","implicit"] := by
  obtain ⟨closed,cut,ne,_,rest⟩ := split ok
  exact ⟨cut,ne,Ground.goal_nominal (s:=terminal s p.goal) closed,rest⟩

#print axioms extract
#print axioms declarations
#print axioms head_lt
#print axioms declared
#print axioms goal
#print axioms scope
end No.LFRelative.Ground.Open
