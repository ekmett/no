import Core
import SampledTrace

/- The closed object judgment after reducing the ground applications
   of add and mul in the transparent family in examples/pythagoras.no.
   Keep the source order and left association of all six obligations. -/
namespace No.Judgment
open No.Core No.Core.Ty No.Triangle No.Record No.Lowering

def triple (a b c : Nat) : Ty :=
  both (both (both (both (both
    (neg (lt a 1)) (neg (lt 24 a))) (neg (lt b 1))) (neg (lt 24 b))) (lt a b))
    (neg (ne (a*a+b*b) (c*c)))

theorem meaning (a b : Nat) (v : Nat → Prop) :
    holds v (triple a b 25) ↔ statement a b := by
  simp only [triple,holds,statement,Nat.pow_two]
  grind

theorem inhabitant {a b : Nat} (h : statement a b) : Has [] .decide (triple a b 25) := by
  obtain ⟨loA,hiA,loB,hiB,order,eq⟩ := h
  simp only [Nat.pow_two] at eq
  exact .decide (.pair (.pair (.pair (.pair (.pair
    (.ltNo loA) (.ltNo hiA)) (.ltNo loB)) (.ltNo hiB)) (.ltYes order)) (.neNo eq))

theorem iff_statement (a b : Nat) :
    (∃ t, Has [] t (triple a b 25)) ↔ statement a b := by
  constructor
  · rintro ⟨t,h⟩
    exact (meaning a b (fun _ => False)).mp (h.sound _ (by simp [Valid]))
  · exact fun ok => ⟨_,inhabitant ok⟩

/-- The ground LF judgment has an inhabitant iff the resolved bounded
    plan has an accepting completion for the same ordered pair. -/
theorem iff_record {w : Nat} (wide : 16 ≤ w) (a b : Nat) :
    (∃ t, Has [] t (triple a b 25)) ↔
    ∃ h x y s, check (compile (program w)) [a,b,h,x,y,s] = true :=
  (iff_statement a b).trans (checked_iff wide a b).symm

/-- Three frequent characteristics suffice for this example under the
    precise nested counting assumptions of No.SampledTrace. -/
theorem frequent_to_decide {a b h x y s : Nat} {xs qs}
    (prepared : prepare (compile (program 256)) [a,b,h,x,y,s] = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (compile (program 256)).gates (values xs) q)
    (many : 2 < qs.length) : Has [] .decide (triple a b 25) := by
  apply inhabitant
  apply Classical.byContradiction
  intro bad
  have falseModel : ¬ Satisfies (program 256) [a,b,h,x,y,s] :=
    fun sat => bad ((witness_iff (by decide : 16 ≤ 256) _ _ _ _ _ _).mp sat).1
  have upper : qs.length ≤ 2 :=
    SampledTrace.invalid (resolved 256) falseModel prepared sep large passes
  omega

#print axioms iff_statement
#print axioms iff_record
#print axioms frequent_to_decide
end No.Judgment
