import Descent
import StlcUsage

/- A typed rule tree for dependent outputs. Generating a tree from a
   source signature and validating that translation is separate. A leaf
   can be missing, and result matching can fail in any continuation. -/
namespace No.Totality

inductive Body {I : Type} (O : I → Type) (root : I) where
  | fail
  | done (out : O root)
  | call (arg : I) (next : O arg → Body O root)

variable {I : Type} {O : I → Type} {root : I}

def perform (recur : ∀ i, Option (O i)) : Body O root → Option (O root)
  | .fail => none
  | .done out => some out
  | .call child next => do
    let result ← recur child
    perform recur (next result)

def run (rules : ∀ i, Body O i) : Nat → ∀ i, Option (O i)
  | 0,_ => none
  | n+1,i => perform (run rules n) (rules i)

-- No missing leaf, a smaller argument for each recursive call and
-- exhaustive continuation for every typed output of that call.
inductive Ready (rank : I → Nat) {i : I} : Body O i → Prop where
  | done : Ready rank (.done out)
  | call : rank child < rank i → (∀ y, Ready rank (k y)) →
      Ready rank (.call child k)

-- Each instance of each completed clause must construct valid evidence.
-- This induction may use the postcondition of earlier calls.
inductive Builds (R : ∀ i, O i → Prop) {i : I} : Body O i → Prop where
  | done : R i out → Builds R (.done out)
  | call : (∀ y, R child y → Builds R (k y)) → Builds R (.call child k)

theorem perform_ok {R : ∀ i, O i → Prop} {rank : I → Nat} {body : Body O root}
    {recur : ∀ i, Option (O i)}
    (safe : Ready rank body) (evidence : Builds R body)
    (smaller : ∀ i, rank i < rank root → ∃ out, recur i = some out ∧ R i out) :
    ∃ out, perform recur body = some out ∧ R root out := by
  induction safe with
  | done =>
    cases evidence with
    | done h => exact ⟨_,rfl,h⟩
  | @call child k lt _ next =>
    cases evidence with
    | call valid =>
      obtain ⟨out,success,h⟩ := smaller child lt
      simpa only [perform,success,Option.bind_some] using next out (valid out h)

theorem total {rules : ∀ i, Body O i} {rank : I → Nat} {R : ∀ i, O i → Prop}
    (safe : ∀ i, Ready rank (rules i)) (valid : ∀ i, Builds R (rules i))
    (fuel : Nat) (i : I) (enough : rank i < fuel) :
    ∃ out, run rules fuel i = some out ∧ R i out := by
  induction fuel generalizing i with
  | zero => omega
  | succ n ih =>
    rw [run]
    exact perform_ok (safe i) (valid i) (fun j lt => ih j (by omega))

end No.Totality

namespace No.Stlc.Schedule
open No.Core No.Totality

structure Input where
  ctx : Context
  m : Term
  v : Term
  a : Tp
  dest : Nat → Nat
  eval : EvalAt dest m v
  typing : Of ctx m a
  safe : TypedRoute ctx dest

def goalAt {Γ dest m v a} (e : EvalAt dest m v) (d : Of Γ m a) (safe : TypedRoute Γ dest) :
    Input := ⟨Γ,m,v,a,dest,e,d,safe⟩

def goal {Γ m v a} (e : Eval m v) (d : Of Γ m a) : Input := goalAt e d (TypedRoute.id Γ)
abbrev Output (i : Input) := Of i.ctx i.v i.a
def post (i : Input) (out : Output i) := Pres i.eval i.typing out
def rank (i : Input) := Descent.size (Descent.shape i.eval)

def clause {Γ dest m v a} (e : EvalAt dest m v) (d : Of Γ m a) (safe : TypedRoute Γ dest) :
    Body Output (goalAt e d safe) :=
  match e,d with
  | .hyp,.hyp hit => .done (.hyp ((safe _).symm.trans hit))
  | .lit,.lit => .done .lit
  | .lam,.lam h => .done (.lam h)
  | .app first second third,.app d1 d2 =>
    .call (goalAt first d1 safe) fun df =>
      match df with
      | .lam db => .call (goalAt second d2 safe) fun dv =>
          .call (goalAt third (db.apply dv) safe) fun dw => .done dw

def rules (i : Input) : Body Output i := clause i.eval i.typing i.safe

theorem ready (i : Input) : Ready rank (rules i) := by
  obtain ⟨Γ,m,v,a,dest,e,d,safe⟩ := i
  cases e with
  | hyp | lit | lam => cases d; exact .done
  | app first second third =>
    cases d with
    | app d1 d2 =>
      obtain ⟨x,y,z⟩ := Descent.application first second third
      refine .call x ?_
      intro df
      cases df with
      | lam db =>
        refine .call y ?_
        intro dv
        exact .call z (fun _ => .done)

theorem builds (i : Input) : Builds post (rules i) := by
  obtain ⟨Γ,m,v,a,dest,e,d,safe⟩ := i
  cases e with
  | hyp => cases d; exact .done .hyp
  | lit => cases d; exact .done .lit
  | lam => cases d; exact .done .lam
  | app first second third =>
    cases d with
    | app d1 d2 =>
      apply Builds.call
      intro df h
      cases df with
      | lam db =>
        apply Builds.call
        intro dv v
        exact .call (fun _ w => .done (.app h v w))

theorem complete (i : Input) :
    ∃ out, run rules (rank i + 1) i = some out ∧ Pres i.eval i.typing out :=
  Totality.total ready builds _ i (Nat.lt_succ_self _)

theorem agreesAt {Γ dest m v a} (e : EvalAt dest m v) (d : Of Γ m a) (safe : TypedRoute Γ dest)
    {fuel} (large : rank (goalAt e d safe) < fuel) :
    run rules fuel (goalAt e d safe) = some (preserveAt e d safe).val := by
  obtain ⟨out,h,valid⟩ := Totality.total ready builds fuel (goalAt e d safe) large
  exact h.trans (congrArg some (Pres.functional valid (preserveAt e d safe).property))

theorem agrees {Γ m v a} (e : Eval m v) (d : Of Γ m a)
    {fuel} (large : rank (goal e d) < fuel) :
    run rules fuel (goal e d) = some (preserve e d).val :=
  agreesAt e d (TypedRoute.id Γ) large

theorem complete_linear {Γ m v a s r} (e : Eval m v) (d : Of Γ m a)
    (ok : Quantitative.verify (Γ.map (translate .one)) (List.replicate Γ.length .one)
      (translate .one a) (d.cert .one) s = some r) :
    ∃ out : Of Γ v a, run rules (rank (goal e d) + 1) (goal e d) = some out ∧
      Pres e d out ∧ Quantitative.verify (Γ.map (translate .one)) (List.replicate Γ.length .one)
        (translate .one a) (out.cert .one) s = some r := by
  obtain ⟨out,exec,h⟩ := complete (goal e d)
  exact ⟨out,exec,h,output_checked e d out ok⟩

#print axioms agreesAt
#print axioms agrees
#print axioms complete_linear
#print axioms No.Totality.total
#print axioms ready
#print axioms builds
#print axioms complete
end No.Stlc.Schedule
