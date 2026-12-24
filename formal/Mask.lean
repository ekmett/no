import Std

/-!
A sufficient algebraic condition for masking a fixed set of observations.
The premise that the observation map is onto is a separate protocol
obligation. No probability measure or adversary is modeled here.
-/
namespace No

variable {F I J : Type} [Lean.Grind.Field F]

def masked (observe : (J → F) → I → F) (data vanish : I → F)
    (coins : J → F) (i : I) : F :=
  data i + vanish i * observe coins i

theorem agrees_on_trace (observe : (J → F) → I → F) (data vanish : I → F)
    (coins : J → F) (i : I) (inside : vanish i = 0) :
    masked observe data vanish coins i = data i := by
  unfold masked
  grind

-- For example, observe can evaluate the masking polynomial at the
-- requested points. Coupling consists of translating its coefficients.
theorem mask_translation
    (observe : (J → F) → I → F)
    (additive : ∀ u v i, observe (fun j => u j + v j) i = observe u i + observe v i)
    (onto : ∀ y : I → F, ∃ u, observe u = y)
    (a b vanish : I → F) (outside : ∀ i, vanish i ≠ 0) :
    ∃ forward backward : (J → F) → J → F,
      (∀ r, backward (forward r) = r) ∧
      (∀ r, forward (backward r) = r) ∧
      (∀ r, masked observe a vanish r = masked observe b vanish (forward r)) := by
  obtain ⟨delta, h⟩ := onto (fun i => (a i - b i) / vanish i)
  refine ⟨fun r j => r j + delta j, fun r j => r j - delta j, ?_, ?_, ?_⟩
  · intro r; funext j; grind
  · intro r; funext j; grind
  · intro r
    funext i
    unfold masked
    rw [additive, h]
    have nz := outside i
    grind

-- One radix-two FRI fold evaluated at x and -x.
theorem fold_pair (e o x beta : F) (nx : x ≠ 0) (odd : (2 : F) ≠ 0) :
    let a := e + x * o
    let b := e - x * o
    (a + b) / 2 + beta * ((a - b) / (2*x)) = e + beta * o := by
  dsimp
  grind

#print axioms agrees_on_trace
#print axioms mask_translation
#print axioms fold_pair
end No
