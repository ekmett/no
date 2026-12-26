import LFRelativeModelSubst

/- Some dependent uses need the token returned by a particular global
   call. A chosen user slot supplies this stronger property at every
   argument, including each partial application. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature lift instantiate Scoped)
open Kernel (Grade)

abbrev Track := Nat → Bool

def tracked (m : Track) : Nat → Bool
  | i+3 => m i
  | _ => false

def Implements (M : Model) (ρ : Env M) : Raw → Value M → Prop
  | .pi _ a b, v => ∀ x, Member M ρ a x →
      Implements M (x::ρ) b (fun args => v ((x []).1 :: args))
  | a,v => Member M ρ a v

def Actions (m : Track) (M : Model) (decls : List Entry) :=
  ∀ (i : Nat) (d : Entry), decls[i]? = some d → m i = true →
    Implements M [] d.ty (global M (i+3))

def Tracks (m : Track) (M : Model) (σ : Signature) :=
  ∀ (ρ : Env M) (i : Nat) (a : Raw), σ.globals i = some a → tracked m i →
    Implements M ρ a (eval M ρ (.atom i))

variable {m : Track} {M : Model} {ρ : Env M} {σ : Signature} {s : Source}
  {q : Grade} {f a b x : Raw} {v : Value M}

theorem Implements.member (h : Implements M ρ a v) : Member M ρ a v := by
  induction a generalizing ρ v with
  | pi _ a b _ ih =>
    rw [Implements] at h
    rw [Member]
    exact fun y hit => ⟨_,ih (h y hit)⟩
  | _ => exact h

theorem Tracks.extend (h : Tracks m M σ) (q : Grade) (a : Raw) :
    Tracks m M {σ with locals := (q,a)::σ.locals} := h

theorem Tracks.none (M : Model) (σ : Signature) : Tracks (fun _ => false) M σ := by
  rintro _ (_|(_|(_|i))) _ _ bad <;> contradiction

theorem Actions.none (M : Model) (ds : List Entry) : Actions (fun _ => false) M ds := by
  intro _ _ _ bad
  contradiction

private theorem implements_plain (plain : Plain a) :
    Implements M ρ a v ↔ Member M ρ a v := by
  cases a <;> first | rfl | contradiction

-- Under a product keep the bound inputs in place. The returned value
-- already carries all earlier argument tokens in application order.
private theorem implements_remove (x b : Raw) (ok : Plain x) (bound : Env M) :
    Implements M (bound ++ ρ) (instantiate [x] bound.length b) v ↔
      Implements M (bound ++ eval M ρ x :: ρ) b v := by
  induction b generalizing bound v with
  | «universe» => rfl
  | pi _ dom cod _ ih =>
    rw [instantiate,Implements,Implements]
    apply forall_congr'
    intro y
    rw [member_remove M ρ x dom y ok bound]
    apply imp_congr_right
    intro _
    exact ih (v:=fun args => v ((y []).1 :: args)) (y::bound)
  | _ =>
    rw [implements_plain (by rw [plain_remove ok]; rfl),member_remove M ρ x _ v ok bound]
    rfl

theorem Implements.apply (h : Implements M ρ (.pi q a b) (eval M ρ f))
    (plain : Plain x) (ok : Member M ρ a (eval M ρ x)) :
    Implements M ρ (instantiate [x] 0 b) (eval M ρ (.app f x)) := by
  rw [Implements] at h
  exact (implements_remove (ρ:=ρ) (v:=eval M ρ (.app f x)) x b plain []).mpr (h _ ok)

private theorem implements_insert (more : Env M) (a : Raw) (bound : Env M) :
    Implements M (bound ++ (more ++ ρ)) (lift more.length bound.length a) v ↔
      Implements M (bound ++ ρ) a v := by
  induction a generalizing bound v with
  | pi _ dom cod _ ih =>
    rw [lift,Implements,Implements]
    apply forall_congr'
    intro y
    rw [member_insert M ρ more dom y bound]
    apply imp_congr_right
    intro _
    exact ih (v:=fun args => v ((y []).1 :: args)) (y::bound)
  | var i =>
    have eq := member_insert M ρ more (.var i) v bound
    rw [lift] at eq ⊢
    by_cases h : i < bound.length
    · rw [if_pos h] at eq ⊢; exact eq
    · rw [if_neg h] at eq ⊢; exact eq
  | «universe» => rfl
  | _ =>
    rw [implements_plain (by rfl),member_insert M ρ more _ v bound]
    rfl

theorem Implements.closed (h : Implements M [] a v) (ok : Scoped 0 a) :
    Implements M ρ a v := by
  have eq := implements_insert (ρ:=[]) (v:=v) ρ a []
  rw [List.length_nil,Eliminators.lift_fixed ok.no_bound,List.append_nil] at eq
  exact eq.mpr h

theorem Actions.initial (h : Actions m M s.decls)
    (closed : ∀ (i : Nat) (d : Entry), s.decls[i]? = some d → Scoped 0 d.ty) :
    Tracks m M s.signature := by
  rintro η (_|(_|(_|i))) a hit act <;> try contradiction
  rw [Source.signature,Source.prior] at hit
  split at hit
  · obtain ⟨d,decl,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (h i d decl act).closed (closed i d decl)
  · contradiction

#print axioms Implements.member
#print axioms Implements.apply
#print axioms Implements.closed
#print axioms Tracks.extend
#print axioms Tracks.none
#print axioms Actions.none
#print axioms Actions.initial
end No.LFRelative
