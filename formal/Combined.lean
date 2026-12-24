import Batch
import Proximity

/- Tie the sampled fold paths to the mixed evaluation oracle. The verifier
   checks both members of each first-layer pair against the composition. -/
namespace No.Combined
open No.Distance No.Proximity No.Sampling
open Classical
variable {F : Type} [Lean.Grind.Field F]

def domain (xs : List F) := xs ++ xs.map (fun x => -x)

def Checked (t : Transcript F) (f : F → F) (x : F) :=
  accepts t x ∧ values t x = f x ∧ values t (-x) = f (-x)

theorem paired_count (xs : List F) (p : F → Prop) :
    count (domain xs) p ≤ 2 * count xs (fun x => p x ∨ p (-x)) := by
  rw [domain, count_append, count_map, Nat.two_mul]
  exact Nat.add_le_add (mono fun _ _ h => .inl h) (mono fun _ _ h => .inr h)

theorem agreement {xs : List F} {r : Nat} {t : Transcript F}
    {q : Batch.Col F} {ws : List (Batch.Col F × F)}
    (odd : (2:F) ≠ 0) (clean : Clean xs t r)
    (reg : Batch.regular (domain xs) (bound t) (2*r) q ws)
    (few : count xs (fun x => ¬ Checked t (Batch.sum q ws) x) ≤ r) :
    Batch.Joint (domain xs) (bound t) (2*r) q (ws.map Prod.fst) := by
  have sub : count xs (fun x => ¬accepts t x) ≤ r :=
    Nat.le_trans (mono (Q:=fun x => ¬ Checked t (Batch.sum q ws) x) fun _ _ fail ok => fail ok.1) few
  obtain ⟨p, hp, honest⟩ := path_agreement odd clean sub
  let f := Batch.sum q ws
  let bad := fun x => p x ≠ f x
  have pairs : count xs (fun x => bad x ∨ bad (-x)) ≤ r := by
    refine Nat.le_trans (mono ?_) few
    intro x hx diff ok
    have same := honest x hx ok.1
    rcases diff with pos | neg
    · exact same (.inl (by rw [ok.2.1]; exact pos))
    · exact same (.inr (by rw [ok.2.2]; exact neg))
  apply Batch.recover reg
  exact ⟨bad, Nat.le_trans (paired_count xs bad) (Nat.mul_le_mul_left 2 pairs),
    ⟨p, hp, fun _ _ h => not_not.mp h⟩, by simp⟩

-- This lemma keeps the verifier free to perform additional checks.
theorem lower_failure {xs : List F} {r : Nat} {t : Transcript F}
    {q : Batch.Col F} {ws : List (Batch.Col F × F)}
    (odd : (2:F) ≠ 0) (clean : Clean xs t r)
    (reg : Batch.regular (domain xs) (bound t) (2*r) q ws)
    (wrong : ¬ Batch.Joint (domain xs) (bound t) (2*r) q (ws.map Prod.fst))
    (ok : F → Bool) (decision : ∀ x ∈ xs, ok x = true → Checked t (Batch.sum q ws) x) :
    r+1 ≤ (xs.filter (fun x => !(ok x))).length := by
  have failed : count xs (fun x => ¬ Checked t (Batch.sum q ws) x) ≤
      count xs (fun x => (!ok x) = true) :=
    mono (fun x hx no => by
      cases eq : ok x with
      | false => simp
      | true => exact False.elim (no (decision x hx eq)))
  rw [← filter_count xs (fun x => (!ok x) = true)] at failed
  have eq : (fun x => @decide ((!ok x) = true) (Classical.propDecidable _)) = fun x => !ok x := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [eq] at failed
  apply Nat.le_of_not_gt
  intro tooFew
  exact wrong (agreement odd clean reg (by omega))

set_option exponentiation.threshold 520 in
theorem query_bound {xs : List F} {t : Transcript F}
    {q : Batch.Col F} {ws : List (Batch.Col F × F)}
    (odd : (2:F) ≠ 0) (clean : Clean xs t (xs.length/6))
    (reg : Batch.regular (domain xs) (bound t) (2*(xs.length/6)) q ws)
    (wrong : ¬ Batch.Joint (domain xs) (bound t) (2*(xs.length/6)) q (ws.map Prod.fst))
    (ok : F → Bool) (decision : ∀ x ∈ xs, ok x = true → Checked t (Batch.sum q ws) x) :
    2^134 * ((draws xs 512).filter (fun v => v.all ok)).length ≤ xs.length^512 :=
  numeric512 ok (misses_at_least ok 512 _ (lower_failure odd clean reg wrong ok decision))

#print axioms agreement
#print axioms query_bound
end No.Combined
