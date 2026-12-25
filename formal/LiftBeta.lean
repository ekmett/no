import MethodSubstitution
import EliminatorGraph

/- A representative step retains the map product, including at a bare
   lambda head. Open that application inside its actual caller. -/
namespace No.EventText.Subject.Replay
open Eliminators Usage
open Explicit (Raw)

private def contractMap (globals : Nat → Option Raw) : Raw → Option Raw
  | .app (.lam body) x => do
    guard (applicable globals body && CoreReduct.fitsFields body [x])
    return instantiate [x] 0 body
  | _ => none

def inlineStep (σ : Eliminators.Signature) := underLams (contractMap σ.globals)

private theorem at_product {σ : Eliminators.Signature} {goal product t x u r o}
    (closed : ∀ i body, σ.env.body i = some body → Scoped 0 body)
    (ready : applicable σ.globals t)
    (typed : σ.checkAt goal product (.app (.lam t) x) = some u)
    (paid : run u r = some o) :
    ∃ v, Has σ (instantiate [x] 0 t) goal v ∧ run v = run u := by
  cases product <;> simp [Signature.checkAt,Signature.applyAt,Signature.push,
    Signature.fit,Spine.ty,←serial_parallel [],serial,Option.bind_eq_some_iff] at typed
  rename_i q a b
  obtain ⟨_,⟨_,fn,_,input,rfl⟩,same,rfl⟩ := typed
  obtain ⟨v,term,eq⟩ := open_beta closed ready fn input paid
  exact ⟨_,.convert term (Signature.common same),eq⟩

theorem under_beta {σ : Eliminators.Signature} {goal product lhs rhs u r o}
    (closed : ∀ i body, σ.env.body i = some body → Scoped 0 body)
    (typed : Signature.under (Signature.ascribed product) σ goal lhs = some (lhs,u))
    (paid : run u r = some o)
    (step : inlineStep σ lhs = some rhs) :
    Forward σ.env lhs rhs ∧ ∃ v, Has σ rhs goal v ∧ run v = run u := by
  induction σ, goal, lhs using Signature.under.induct generalizing rhs u r o with
  | case1 σ body q a b ih =>
    simp [Signature.under,Option.bind_eq_some_iff] at typed
    obtain ⟨_,f,hit,rfl,rfl⟩ := typed
    simp [inlineStep,underLams,Option.bind_eq_some_iff] at step
    obtain ⟨t,step,rfl⟩ := step
    have inner : ∃ i j, run f i = some j := by
      cases q with
      | zero | many => exact ⟨_,_,paid⟩
      | one => exact ⟨_,_,Usage.open_binder paid⟩
    obtain ⟨_,_,used⟩ := inner
    obtain ⟨forward,v,term,eq⟩ := ih closed hit used step
    refine ⟨.lam forward,_,.lam term,?_⟩
    cases q <;> funext r <;> simp [Quantitative.scope,run,eq]
  | case2 goal σ body h =>
    rw [Signature.under.eq_2 _ _ _ _ h] at typed
    contradiction
  | case3 goal σ t h =>
    rw [Signature.under.eq_3 _ _ _ t h] at typed
    simp [Signature.ascribed,Option.bind_eq_some_iff] at typed
    rw [inlineStep,underLams.eq_2 _ _ h] at step
    cases t <;> try contradiction
    rename_i f x
    cases f <;> try contradiction
    simp [contractMap,guard,Option.bind_eq_some_iff] at step
    obtain ⟨⟨ready,_⟩,rfl⟩ := step
    exact ⟨.beta,at_product closed ready typed paid⟩

#print axioms under_beta
end No.EventText.Subject.Replay

namespace No.Quotient
open Eliminators Usage EventText.Subject.Replay

-- Only the original declaration is checked. The signature at that
-- declaration supplies the closure invariant for transparent aliases.
theorem beta_sound {g i d mid rhs} (ok : liftAt g i = some (d,mid))
    (step : inlineStep (g.signature i) mid = some rhs) :
    let σ := g.signature i
    ∃ decl lhs u v, g.atSlot i = some decl ∧ decl.body = some lhs ∧
      Signature.under (certify d (expected d)) σ (target σ decl.ty) lhs = some (mid,u) ∧
      Forward σ.env lhs mid ∧ Forward σ.env mid rhs ∧
      Has σ rhs (target σ decl.ty) v ∧ run v = run u ∧ run v [] = some [] := by
  obtain ⟨_,order,decl,lhs,u,_,w,_,_,slot,body,_,incoming,forward,typed,eq,paid⟩ :=
    liftAt_sound ok
  have closed := fun i b h => (order.definition (i:=i) (t:=b) h).2.2
  obtain ⟨after,v,result,same⟩ := under_beta closed typed (by rw [eq]; exact paid) step
  exact ⟨decl,lhs,u,v,slot,body,incoming,forward,after,result,same.trans eq,
    by rw [same,eq]; exact paid⟩

#print axioms beta_sound
end No.Quotient
