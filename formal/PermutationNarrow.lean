import PermutationAdmission
import IndexedWidths

/- Admission at up to 120 positions per source row is independent
   of whether the comparisons can be satisfied. Public frame words
   remain outside the range of every arithmetic operand. -/
namespace No.PermutationRelation
set_option autoImplicit false
open IndexedAdmission (Covers)

variable {α : Type} [DecidableEq α] {rs : List (Row α)} {ts : List Observation}
  {i : Nat} {q : Tape} {p : Layout} {post : List Nat}

private theorem covered {plan : Record.Plan} (hit : place i rs = some p)
    (small : ∀ r ∈ rs, r.supply.length ≤ 120)
    (frame : IndexedAdmission.Slice plan i p.slots p.gates) :
    Covers plan i p.slots p.gates := by
  induction rs generalizing i p with
  | nil =>
    simp [place] at hit
    subst p
    exact Covers.literals (ks:=[]) frame (by simp)
  | cons r rs ih =>
    simp [place,Option.bind_eq_some_iff] at hit
    obtain ⟨b,built,tail,more,rfl⟩ := hit
    obtain ⟨narrow,rest⟩ := List.forall_mem_cons.mp small
    obtain ⟨first,later⟩ := frame.split
    refine Covers.append ?_ (ih more rest later)
    rcases slice_shape built with ⟨_,block,ss,gs⟩ | ⟨ks,ss,gs,lit⟩
    · rw [ss,gs] at first ⊢
      exact IndexedAdmission.permutation block first (.inl narrow)
    · rw [ss,gs] at first ⊢
      exact Covers.literals first (fun x hx =>
        Nat.lt_of_lt_of_le (lit x hx) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem zero (hit : build rs ts = some q) (small : ∀ r ∈ rs, r.supply.length ≤ 120)
    (post : List Nat) : GoldTrial.cap (framed q post) = 0 := by
  obtain ⟨fit,p,h,_,rfl⟩ := built hit
  have frame : IndexedAdmission.Slice
      (framed (tape rs ts p (p.gates ++ joins p.wires ts)) post) 0 p.slots p.gates := by
    constructor
    · intro j k slot
      rw [framed,tape]
      simp only [Nat.zero_add]
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose]
    · exact fun _ mem => List.mem_append_left _ mem
  exact (covered h small frame).ends rfl (joins_inside fit (place_limits h (by decide)).2.2.2)
    (fun _ mem => joins_shape mem)

theorem Shared.zero (hit : Shared.build rs ts = some q)
    (small : ∀ r ∈ rs, r.supply.length ≤ 120) (literals : ∀ k ∈ post, k < 2^256) :
    GoldTrial.cap (framed q post) = 0 := by
  cases h : Shared.compact rs ts with
  | none => exact PermutationRelation.zero (by simpa [Shared.build,h] using hit) small _
  | some p =>
    have eq : p = q := by simpa [Shared.build,h] using hit
    subst p
    exact Shared.compact_zero h literals

#print axioms zero
#print axioms Shared.zero
end No.PermutationRelation
