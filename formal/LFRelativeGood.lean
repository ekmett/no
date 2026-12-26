import LFRelativeModelSubst

namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature lift Scoped)
variable {M : Model} {ρ : Env M} {σ : Signature}

theorem Good.global (valid : Good M ρ σ) (i : Nat) (a : Raw)
    (hit : σ.globals i = some a) : Member M ρ a (eval M ρ (.atom i)) :=
  valid.globals ρ i a hit

theorem Good.localVar (valid : Good M ρ σ) (i : Nat) (q : Kernel.Grade) (a : Raw)
    (hit : σ.locals[i]? = some (q,a)) :
    Member M ρ (lift (i+1) 0 a) (eval M ρ (.var i)) := by
  have bound : i+1 ≤ ρ.length := by
    rw [valid.length]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  have ok := (member_lift M (ρ.drop (i+1)) (ρ.take (i+1)) a _).mpr (valid.locals i q a hit)
  rwa [List.take_append_drop,List.length_take,Nat.min_eq_left bound] at ok

theorem Good.extend (valid : Good M ρ σ) {a : Raw} {x : Value M} (q : Kernel.Grade)
    (hit : Member M ρ a x) : Good M (x::ρ) {σ with locals := (q,a)::σ.locals} := by
  refine ⟨valid.globals,valid.widen,by simp [valid.length],?_⟩
  rintro (_|i) g b atIndex
  · change some (q,a) = some (g,b) at atIndex
    cases atIndex
    exact hit
  · exact valid.locals i g b atIndex

#print axioms Good.global
#print axioms Good.localVar
#print axioms Good.extend

theorem initial (s : Source) (M : Model) (valid : Valid M s.decls)
    (closed : ∀ (i : Nat) (d : Entry), s.decls[i]? = some d → Scoped 0 d.ty) :
    Good M [] s.signature := by
  refine ⟨?_,rfl,rfl,by simp [Source.signature,Source.prefixAt]⟩
  rintro η (_|(_|(_|i))) a hit
  · cases hit; exact trivial
  · cases hit; exact trivial
  · cases hit; exact member_widen _ _ _
  · rw [Source.signature,Source.prior] at hit
    split at hit
    · obtain ⟨d,decl,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact (member_closed _ _ _ _ (closed i d decl)).mpr (valid i d decl)
    · contradiction

#print axioms initial
end No.LFRelative
