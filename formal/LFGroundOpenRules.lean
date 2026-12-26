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

-- Only the goal telescope is linear throughout. Each local function
-- retains the grades of its own list of nominal parameters.
private def domains (rows : Array Entry) : Raw → Option (List Domain × Nat)
  | .atom k => some ([],k)
  | .pi .one a b => do
    let (args,out) ← components rows rows.size a
    let (ds,k) ← domains rows b
    return (⟨args,out⟩::ds,k)
  | _ => none

-- A written binder contributes one tag followed by the tags of its
-- domain, before the next outer binder.
def tags (ds : List Domain) := (ds.map fun d => 1 + d.args.length).sum

def extract (s : Source) : Option Spec := do
  let (ds,k) ← domains s.decls.toArray s.goal
  guard (ds ≠ [] ∧ s.binders.length = tags ds ∧
    ∀ b ∈ s.binders, b ∈ ["arrow","pi","implicit"])
  let (rules,g) ← Ground.extract (terminal s k)
  return ⟨rules,ds.reverse,g,3+s.decls.length⟩

inductive Head (p : Spec) : Raw → Flow → List (Grade × Nat) → Nat → Prop where
  | global {r : Rule} : r ∈ p.rules → Head p (.atom r.head) .skip r.args r.out
  | var {i : Nat} {d : Domain} : p.locals[i]? = some d →
      Head p (.var i) (.read i) d.args d.out

mutual
inductive Calls (p : Spec) : Nat → Raw → Flow → Prop where
  | apply {term : Raw} {start : Flow} {bs : List (Grade × Nat)} {k : Nat}
      {ts : List Raw} {u : Flow} :
      Head p term start bs k → CallArgs p bs ts start u → Calls p k (apps term ts) u

inductive CallArgs (p : Spec) : List (Grade × Nat) → List Raw → Flow → Flow → Prop where
  | nil {u : Flow} : CallArgs p [] [] u u
  | cons {q : Grade} {k : Nat} {x : Raw} {v : Flow} {bs : List (Grade × Nat)}
      {ts : List Raw} {u w : Flow} :
      Calls p k x v → CallArgs p bs ts (.seq u (Quantitative.arg q v)) w →
      CallArgs p ((q,k)::bs) (x::ts) u w
end

variable {s : Source} {p : Spec} {r : Rule}

def linear (ds : List Domain) (goal : Nat) : Raw :=
  ds.foldr (fun d t => .pi .one (bind d.args d.out) t) (.atom goal)

def Known (s : Source) (d : Domain) :=
  Nominal s s.decls.length d.out ∧ ∀ x ∈ d.args, Nominal s s.decls.length x.2

private theorem domains_ok {t : Raw} {ds : List Domain} {k : Nat}
    (ok : domains s.decls.toArray t = some (ds,k)) :
    t = linear ds k ∧ ∀ d ∈ ds, Known s d := by
  induction t using domains.induct generalizing ds with
  | case1 k => cases ok; exact ⟨rfl,by simp⟩
  | case2 a b ih =>
    simp [domains,Option.bind_eq_some_iff] at ok
    obtain ⟨bs,out,read,ds,tail,rfl⟩ := ok
    obtain ⟨rfl,known⟩ := components_ok read
    obtain ⟨rfl,rest⟩ := ih tail
    exact ⟨rfl,List.forall_mem_cons.mpr ⟨known,rest⟩⟩
  | case3 => simp_all [domains]

private theorem split (ok : extract s = some p) :
    Ground.extract (terminal s p.goal) = some (p.rules,p.goal) ∧
    p.cut = 3+s.decls.length ∧ p.locals ≠ [] ∧
    s.goal = linear p.locals.reverse p.goal ∧ (∀ d ∈ p.locals, Known s d) ∧
    s.binders.length = tags p.locals.reverse ∧
    ∀ b ∈ s.binders, b ∈ ["arrow","pi","implicit"] := by
  simp [extract,guard,Option.bind_eq_some_iff,-List.mem_cons] at ok
  obtain ⟨ds,k,opened,⟨ne,len,names⟩,rs,g,closed,rfl⟩ := ok
  have same : k = g := Raw.atom.inj (Ground.exact_goal closed)
  subst g
  obtain ⟨atGoal,known⟩ := domains_ok opened
  exact ⟨closed,rfl,by simp [ne],by simpa using atGoal,by simpa using known,by simpa using len,names⟩

private theorem atomic_domains {rows : Array Entry} {t : Raw} {k : Nat}
    {bs : List (Grade × Nat)}
    (hit : components rows rows.size t = some (bs,k)) (grades : ∀ b ∈ bs, b.1 = .one) :
    domains rows t = some ((bs.map Prod.snd).map (fun i => ⟨[],i⟩),k) := by
  induction t using components.induct rows rows.size generalizing bs with
  | case1 =>
    rw [components] at hit
    split at hit <;> try contradiction
    cases hit
    rfl
  | case2 => simp_all [components]
  | case3 q i t ih =>
    simp [components,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨name,bs,tail,rfl⟩ := hit
    obtain ⟨rfl,all⟩ := List.forall_mem_cons.mp grades
    rw [domains,components,if_pos name]
    simp [ih tail all]
  | case4 => simp_all [components]

-- An atomic source keeps its original rule list, local numbering, goal
-- and first local address. Each old local has an empty argument list.
theorem atomic {bs : List (Grade × Nat)} {k g : Nat} {rs : List Rule}
    (opened : components s.decls.toArray s.decls.length s.goal = some (bs,k))
    (valid : bs ≠ [] ∧ (∀ b ∈ bs, b.1 = .one) ∧ s.binders.length = bs.length ∧
      ∀ b ∈ s.binders, b ∈ ["arrow","pi","implicit"])
    (closed : Ground.extract {s with goal := .atom k, binders := []} = some (rs,g)) :
    extract s = some ⟨rs,(bs.map Prod.snd).reverse.map (fun i => ⟨[],i⟩),g,3+s.decls.length⟩ := by
  obtain ⟨ne,grades,len,names⟩ := valid
  have ds := atomic_domains (rows:=s.decls.toArray) (by simpa using opened) grades
  have n (bs : List (Grade × Nat)) : tags ((bs.map Prod.snd).map (fun i => ⟨[],i⟩)) = bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [tags] at ih ⊢; omega
  rw [extract,ds]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [show Ground.extract (terminal s k) = _ from closed]
  simp [guard,ne,n,len,List.map_reverse,-List.map_map,-List.mem_cons]
  rw [if_pos names]
  rfl

#print axioms atomic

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

theorem goal : s.goal = linear p.locals.reverse p.goal :=
  (split ok).2.2.2.1

theorem scope :
    p.cut = 3+s.decls.length ∧ p.locals ≠ [] ∧ Nominal s s.decls.length p.goal ∧
    (∀ d ∈ p.locals, Known s d) ∧
    s.binders.length = tags p.locals.reverse ∧ ∀ b ∈ s.binders, b ∈ ["arrow","pi","implicit"] := by
  obtain ⟨closed,cut,ne,_,rest⟩ := split ok
  exact ⟨cut,ne,Ground.goal_nominal (s:=terminal s p.goal) closed,rest⟩

#print axioms extract
#print axioms declarations
#print axioms head_lt
#print axioms declared
#print axioms goal
#print axioms scope
end No.LFRelative.Ground.Open
