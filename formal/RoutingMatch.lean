import RoutingMember
import RoutingCoverage

/- A choice may match a supplied caller in more than one arm. Any
   successful active inverse must recognize all of its annotations. -/
namespace No.Routing
set_option autoImplicit false
open Core
open Proposal (Fragment)
variable {Γ : Scope} {a : Ty} {r : Rule Γ a} {e : Evidence} {d on i : Nat} {o : Output}

theorem Member.fragment (h : Member r e) : Fragment e := by
  induction h with
  | read => trivial
  | app _ _ l r | pair _ _ l r => exact ⟨l,r⟩
  | lam _ h | fst _ h | snd _ h | left _ h | right _ h => exact h

theorem Member.of_inverse (shape : Fragment e)
    (ok : (build d r on i).inputs (some e) = some o) : Member r e := by
  induction r generalizing e on i o with
  | read lin =>
    cases lin <;> cases e <;>
      simp [build,Routing.read,access,guard,Option.mapM,Option.bind_eq_some_iff] at ok
    all_goals exact .read ok.choose_spec.1.1
  | lam q body ih =>
    cases q <;> cases e <;>
      simp [build,wrap,unlam,Option.mapM,Option.bind_eq_some_iff] at ok
    · exact .lam (ih shape ok)
    exact .lam (ih shape ok.choose_spec.1)
  | app q f x l h =>
    cases e <;> cases q <;>
      simp [build,two,sequence,Option.mapM,Option.bind_eq_some_iff] at ok
    all_goals
      rename_i g t y z
      cases g <;> simp at ok
      obtain ⟨_,⟨_,_,⟨rfl,rfl,rfl⟩,rfl⟩,_,first,_,last,_⟩ := ok
      exact .app (l shape.1 first) (h shape.2 last)
  | pair x y l h =>
    cases e <;> simp [build,two,paired,Option.mapM,Option.bind_eq_some_iff] at ok
    obtain ⟨_,first,_,last,_⟩ := ok
    exact .pair (l shape.1 first) (h shape.2 last)
  | fst p ih | snd p ih =>
    cases e <;> simp [build,wrap,Option.mapM,Option.bind_eq_some_iff] at ok
    obtain ⟨_,⟨rfl,rfl⟩,next⟩ := ok
    first | exact .fst (ih shape next) | exact .snd (ih shape next)
  | inl p ih | inr p ih | cases _ _ _ _ _ _ =>
    cases e <;> simp [build,wrap,two,sequence,Option.mapM,Option.bind_eq_some_iff] at ok
    all_goals contradiction
  | choice l r ihl ihr =>
    simp only [build,select] at ok
    cases first : (build d l i (i+4)).inputs (some e) with
    | some out => exact .left (ihl shape first)
    | none =>
      simp [first,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,right,_⟩ := ok
      exact .right (ihr shape right)

#print axioms Member.of_inverse
end No.Routing
