import BatchAdaptive

/- In a dependent mixture the number of leaf coordinates can vary
   with the nonce. Repeat each nonce's entire population according
   to its public padding factor, preserving the common suite law. -/
namespace No.BatchSuite
open SingleRelease (Space Source Allocated nonces)
open ProverBytes.Draw (copiesOf)
open DependentMixture (mix pad)
open BatchHybrid (product)

variable {P : Record.Plan} {s : Space P} {xs ys : List Overlay}

theorem Uniform.append (left : Uniform s xs) (right : Uniform s ys) :
    Uniform s (xs ++ ys) := by
  unfold Uniform at *
  rw [List.flatMap_append,List.length_append,copiesOf,← List.replicate_append_replicate,List.flatten_append]
  exact left.append right

theorem Uniform.pad (law : Uniform s xs) (n : Nat) : Uniform s (pad n xs) := by
  unfold DependentMixture.pad
  generalize n / xs.length = k
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons]
    exact law.append ih

theorem Uniform.mix {I : Type} (is : List I) (f : I → List Overlay)
    (law : ∀ i ∈ is, Uniform s (f i)) : Uniform s (mix is f) := by
  unfold DependentMixture.mix
  generalize DependentMixture.width is f = n
  induction is with
  | nil => exact .refl _
  | cons i is ih =>
    rw [List.flatMap_cons]
    exact ((law i List.mem_cons_self).pad n).append (ih fun j mem => law j (.tail _ mem))

-- Each coordinate draws its own nonce and prover tape. Repeated
-- nonce choices remain in the product with their full multiplicity.
theorem random {c : Source P} {support blocks} (ok : Allocated c s support blocks) (r : Nat) :
    let ys := product ((List.range r).map fun _ => mix nonces (draws s))
    (ys.flatMap fun os => s.suites.map fun x => install P (NativeWorld.hashes x) os).Perm
      (copiesOf ys.length (s.suites.map NativeWorld.hashes)) := by
  apply combine
  intro _ _
  exact Uniform.mix nonces (draws s) (fun _ mem => uniform_draws ok mem)

#print axioms Uniform.mix
#print axioms random
end No.BatchSuite
