import OpenLawObservation

/- First declare the service, so all of its uses have the checked source
   type. Installing a definition later preserves these derivations. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Prefix Forward aliases)
open EventText.Subject.Replay (Has)

-- Strict lookup never unfolds the installed body at zero alias fuel.
-- Applications may still contract syntactic lambdas in either signature.
private theorem same_aliases (p q : Prefix) (t : Raw) : aliases p 0 t = aliases q 0 t := by
  induction t <;> simp [aliases,Eliminators.expose, *]

private theorem strict (σ : Signature) (p : Prefix) (t : Raw) (zero : σ.fuel = 0) :
    Signature.infer {σ with env := p} t = σ.infer t ∧
    ∀ a, Signature.check {σ with env := p} a t = σ.check a t := by
  have fit (s : Signature) (z : s.fuel = 0) (a : Raw) :
      Signature.fit {s with env := p} a = s.fit a := by
    funext out
    simp [Signature.fit,Signature.agrees,z,same_aliases p s.env]
  induction t generalizing σ with
  | lam t ih =>
    constructor
    · simp [Signature.infer]
    intro a
    rw [Signature.check,Signature.check]
    simp only [zero,same_aliases p σ.env]
    split
    · rename_i q d c e
      exact congrArg (fun x : Option Usage.Flow => x.bind fun v => some (Quantitative.scope q v))
        ((ih {σ with locals := (q,d)::σ.locals, fuel := 0} rfl).2 c)
    rfl
  | app f x hf hx =>
    have same : Signature.infer {σ with env := p} (.app f x) = σ.infer (.app f x) := by
      simp [Signature.infer,(hf σ zero).1,(hx σ zero).2]
    exact ⟨same,fun _ => by simp [Signature.check,same,fit σ zero]⟩
  | _ => simp [Signature.check,Signature.infer,fit σ zero]

private theorem formed {σ : Signature} {a c} (ok : σ.formed a = some c)
    (p : Prefix) (zero : σ.fuel = 0) : Signature.formed {σ with env := p} a = some c := by
  refine Signature.formed_induction
    (P:=fun s t k => s.fuel = 0 → Signature.formed {s with env := p} t = some k)
    (fun _ _ => Signature.formed_universe _) ?_ ?_ ok zero
  · intro s t v checked z
    exact Signature.formed_of_check ((strict s p t z).2 _ |>.trans checked)
  · intro _ _ _ _ _ _ grade left right z
    exact Signature.formed_pi.mpr ⟨⟨_,left z,grade⟩,right z⟩

private theorem small {σ : Signature} {a} (ok : σ.Small a)
    (p : Prefix) (zero : σ.fuel = 0) : Signature.Small {σ with env := p} a := by
  induction ok with
  | formed h => exact .formed (formed h p zero)
  | both _ _ l r => exact .both l r

-- Only declared bodies can justify delta steps, so existing bodies
-- must be preserved even though the strict lookup above ignores them.
private theorem carry {σ : Signature} {t a u} (ok : Has σ t a u)
    (p : Prefix) (zero : σ.fuel = 0)
    (steps : ∀ {x y}, Forward σ.env x y → Forward p x y) :
    Has {σ with env := p} t a u := by
  induction ok with
  | decision d => exact .decision d
  | @spine u s t a checked =>
    exact .spine (by rw [(strict s p t zero).2]; exact checked)
  | productArg _ ty ih => exact .productArg (ih zero steps) (formed ty p zero)
  | familyArg _ dom body ih =>
    exact .familyArg (ih zero steps) (small dom p zero) (small body p zero)
  | pair _ _ left right => exact .pair (left zero steps) (right zero steps)
  | project _ ih => exact .project (ih zero steps)
  | app _ _ f x => exact .app (f zero steps) (x zero steps)
  | lam _ ih => exact .lam (ih zero steps)
  | convert _ same ih =>
    obtain ⟨_,l,r⟩ := same
    exact .convert (ih zero steps) ⟨_,steps l,steps r⟩

variable {σ : Signature} {target body : Raw} {a : Claim}

theorem extend (fresh : σ.env.body callerKey = none) {x y : Raw} (h : Forward σ.env x y) :
    Forward (install σ target body).env x y := by
  apply ClassEvaluation.forward_extend (base:=σ.env) (ext:=(install σ target body).env) _ (by intro _ _ _ ok; exact ok) rfl h
  intro j b declared
  have miss : j ≠ callerKey := by rintro rfl; rw [fresh] at declared; contradiction
  simp [install,miss,declared]

theorem Prepared.installed_common (h : Prepared (declare σ target) a)
    (zero : σ.fuel = 0) (fresh : σ.env.body callerKey = none)
    (library : σ.globals keys.refl = some (Foundation.reflTy keys))
    (erased : ∀ b ∈ h.domains, b.1 = .zero)
    (common : Common (install σ target body).env a.lhs a.rhs a.witness) :
    Proven (install σ target body) keys (a.equation h.domains) := by
  have steps := fun {x y : Raw} (step : Forward σ.env x y) =>
    extend (target:=target) (body:=body) fresh step
  obtain ⟨u,carrier⟩ := h.carrier
  let p := (install σ target body).env
  have checked := (strict ((a.equation h.domains).locals (declare σ target)) p a.carrier zero).2
  refine ⟨library,erased,fun goal => steps (h.expanded goal),h.length,⟨u,(checked _).trans carrier⟩,
    ?_,?_,?_,common⟩
  · obtain ⟨_,typed⟩ := h.lhs
    exact ⟨_,carry typed p zero steps⟩
  · obtain ⟨_,typed⟩ := h.rhs
    exact ⟨_,carry typed p zero steps⟩
  · obtain ⟨_,typed⟩ := h.proof
    exact ⟨_,carry typed p zero steps⟩

theorem Prepared.installed (h : Prepared (declare σ target) a)
    (zero : σ.fuel = 0) (fresh : σ.env.body callerKey = none)
    (library : σ.globals keys.refl = some (Foundation.reflTy keys))
    (erased : ∀ b ∈ h.domains, b.1 = .zero)
    (left : Forward (install σ target body).env a.lhs a.witness)
    (right : Forward (install σ target body).env a.rhs a.witness) :
    Proven (install σ target body) keys (a.equation h.domains) := by
  exact h.installed_common zero fresh library erased (.direct left right)

#print axioms Prepared.installed_common
#print axioms extend
#print axioms Prepared.installed
end No.OpenLaw
