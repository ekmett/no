import ChoiceTape

/- Frame a complete ordinal block with arbitrary public literals.
   No active row or nonempty payload is required. -/
namespace No.ChoiceTape
set_option autoImplicit false
open Record (Plan values)

variable {ns post words cells js : List Nat} {b : Block} {p : Plan}

theorem readback (built : build ns 0 = some b)
    (layout : p = ⟨256,b.slots ++ post.map some,b.gates⟩)
    (ready : Record.prepare p words = some cells) (ok : Record.check p words = true) :
    Within ns (b.choices (values cells)) ∧ b.inputs (b.choices (values cells)) = some words := by
  have bind := (Record.prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := Record.check_iff.mp ok
  cases also.unique bind
  rw [layout] at bind pass
  have pinned : ∀ j k, b.slots[j]? = some (some k) → values cells (0+j) = k := by
    intro j k hit
    rw [Nat.zero_add]
    apply bind.literal
    change (b.slots ++ post.map some)[j]? = some (some k)
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]
  have exactWords := PermutationTape.bound_words (v:=values cells) (start:=0) bind
    (fun j x hit => by simp [values,hit])
  simp only [PermutationTape.payload_append,PermutationTape.public_payload,
    List.append_nil] at exactWords
  exact ⟨ChoiceTape.sound built pinned pass,
    (ChoiceTape.canonical built pinned pass).trans (congrArg some exactWords)⟩

theorem framed_complete (built : build ns 0 = some b)
    (layout : p = ⟨256,b.slots ++ post.map some,b.gates⟩)
    (small : ∀ k ∈ post, k < 2^256) (picked : Within ns js) :
    ∃ ws xs, b.inputs js = some ws ∧ Record.prepare p ws = some xs ∧
      Record.check p ws = true ∧ b.choices (values xs) = js := by
  obtain ⟨ws,xs,enc,binding,limits,accept⟩ := ChoiceTape.complete built picked
  have bound : Record.Binds p.slots ws (xs ++ post) := by
    rw [layout]
    simpa only [List.append_nil] using
      PermutationTape.bind_append binding (PermutationTape.public_bind post)
  have range : Record.InRange p (xs ++ post) := by
    rw [layout]
    refine ⟨List.forall_mem_append.mpr ⟨limits,small⟩,?_⟩
    intro g mem j read
    have := (ChoiceTape.local_addresses built g mem j read).2
    rw [List.length_append,binding.width]
    omega
  obtain ⟨ok,same⟩ := accept _ (PermutationTape.stored [] xs post)
  refine ⟨ws,_,enc,Record.prepare_iff.mpr ⟨bound,range⟩,
    Record.check_iff.mpr ⟨_,bound,range,?_⟩,same⟩
  rw [layout]
  exact ok

#print axioms readback
#print axioms framed_complete
end No.ChoiceTape
