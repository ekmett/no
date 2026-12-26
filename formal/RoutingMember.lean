import Routing

/- The same annotated term must be available at every active node.
   A choice records one reachable arm and does not commit an assignment. -/
namespace No.Routing
set_option autoImplicit false
open Core

inductive Member : {Γ : Scope} → {a : Ty} → Rule Γ a → Evidence → Prop where
  | read {Γ : Scope} {a : Ty} {q : Bool} {i : Nat} (atI : Γ[i]? = some (a,q)) :
      Member (Γ:=Γ) (a:=a) (.read q) (.var i)
  | lam {Γ : Scope} {a b q} {r : Rule ((a,q)::Γ) b} {e} :
      Member r e → Member (.lam q r) (.lam e)
  | app {Γ a b q} {f : Rule Γ (.arr a b (grade q))} {r : Rule Γ a} {l x} :
      Member f l → Member r x → Member (.app q f r) (.app (grade q) a l x)
  | pair {Γ a b} {l : Rule Γ a} {r : Rule Γ b} {x y} :
      Member l x → Member r y → Member (.pair l r) (.pair x y)
  | fst {Γ a b} {p : Rule Γ (.both a b)} {x} :
      Member p x → Member (.fst p) (.fst b x)
  | snd {Γ a b} {p : Rule Γ (.both a b)} {x} :
      Member p x → Member (.snd p) (.snd a x)
  | left {Γ a} {l r : Rule Γ a} {x} : Member l x → Member (.choice l r) x
  | right {Γ a} {l r : Rule Γ a} {x} : Member r x → Member (.choice l r) x

theorem Member.check {Γ a} {r : Rule Γ a} {e : Evidence} (h : Member r e) :
    Core.check (types Γ) a e = true := by
  induction h with
  | read hit => simp [Core.check,types,hit]
  | app _ _ l r | pair _ _ l r => exact Bool.and_eq_true_iff.mpr ⟨l,r⟩
  | lam _ h | fst _ h | snd _ h | left _ h | right _ h => exact h

#print axioms Member.check
end No.Routing
