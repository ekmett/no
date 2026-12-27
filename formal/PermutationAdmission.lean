import PermutationSharedSound
import IndexedAdmission
import ChoiceAdmission

/- The accepted text determines writer availability in either mode.
   A compressed digit plan always uses the native padded route. The
   unshared plan uses the ordinary admission and lowering policy. -/
namespace No.PermutationRelation
set_option autoImplicit false
open IndexedAdmission (Ring)
open Record (Plan)

variable {α : Type} [DecidableEq α] {rs : List (Row α)} {ts : List Observation}
  {i : Nat} {q : Tape} {p : Layout} {post : List Nat} {text : String}

theorem slice_shape {r : Row α} {b : Slice} (hit : slice i r = some b) :
    (∃ block, PermutationTape.build r.demand r.supply i = some block ∧
      b.slots = block.slots ∧ b.gates = block.gates) ∨
    (∃ ks : List Nat, b.slots = ks.map some ∧ b.gates = [] ∧
      ∀ k ∈ ks, k < 2^r.supply.length) := by
  cases pin : r.pin with
  | none =>
    simp [slice,pin,Option.bind_eq_some_iff] at hit
    obtain ⟨block,found,rfl⟩ := hit
    exact .inl ⟨block,found,rfl,rfl⟩
  | some xs =>
    simp [slice,pin,guard,Option.bind_eq_some_iff,Row.allows_iff] at hit
    obtain ⟨_,a,rfl⟩ := hit
    refine .inr ⟨(Permutation.inverse xs).map (fun j => 2^j),rfl,rfl,?_⟩
    intro k mem
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
    exact Nat.pow_lt_pow_right (by decide)
      (List.mem_range.mp ((Permutation.inverse_perm a.1.2).subset h))

private theorem row_ring (hit : place i rs = some p) : Ring p.gates := by
  induction rs generalizing i p with
  | nil => simp [place] at hit; subst p; simp [Ring,empty]
  | cons r rs ih =>
    simp [place,Option.bind_eq_some_iff] at hit
    obtain ⟨b,built,tail,more,rfl⟩ := hit
    refine Ring.append ?_ (ih more)
    rcases slice_shape built with ⟨_,block,_,eq⟩|⟨_,_,eq,_⟩
    · rw [eq]; exact IndexedAdmission.perm_ring block
    simp [eq,Ring]

omit [DecidableEq α] in
theorem joins_shape {ws : Ports} {g : Gate} (h : g ∈ joins ws ts) :
    (∃ x y, g = .eq x y) ∨ (∃ k, g = .add k k k) := by
  obtain ⟨t,_,here⟩ := List.mem_flatMap.mp h
  unfold links at here
  split at here
  · obtain ⟨_,_,m⟩ := List.mem_flatMap.mp here
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact .inl ⟨_,_,rfl⟩
  exact .inr ⟨_,List.mem_singleton.mp here⟩

namespace Shared

theorem ring (hit : build rs ts = some q) : Ring q.plan.gates := by
  rcases selected hit with old | ⟨_,p,_,h,rfl⟩
  · obtain ⟨_,_,placed,_,rfl⟩ := PermutationRelation.built old
    refine (row_ring placed).append ?_
    intro g hg
    rcases joins_shape hg with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> trivial
  obtain ⟨_,_,placed,rfl⟩ := Ordinal.built h
  exact IndexedAdmission.choice_ring placed

theorem available (hit : build rs ts = some q)
    (parsed : TextRecord.decodePlan text = some (framed q post))
    (rendered : text = Compare.render (framed q post)) (mode : GoldProtocol.Mode) :
    GoldLFSearch.Available mode text ↔
      mode = .plain ∨ GoldTrial.cap (framed q post) = 0 ∨
        let t := LimbCompiler.layout text (framed q post)
        TextRecord.decodePlan (Compare.render t) = some t := by
  have same := Compare.compile_ring (p:=framed q post) (ring hit)
  obtain ⟨_,_,_,_,slots,gates⟩ := TextRecord.decoded_layout parsed
  have ok : Compare.supported (framed q post) := by
    simp [Compare.supported,same,slots,gates,← rendered,parsed]
  exact IndexedAdmission.available_tape parsed ok (FlowBound.limits ok (limits hit).1) same mode

theorem compact_zero (hit : compact rs ts = some q)
    (small : ∀ k ∈ post, k < 2^256) : GoldTrial.cap (framed q post) = 0 := by
  obtain ⟨parts,p,_,built,rfl⟩ := compacted hit
  obtain ⟨fit,b,placed,rfl⟩ := Ordinal.built built
  have layout : framed (Ordinal.tape (parts.map columns) b) post =
      ⟨256,b.slots ++ post.map some,b.gates⟩ := rfl
  obtain ⟨picked,enc⟩ := ChoiceTape.first_ok placed
  obtain ⟨_,_,actual,ready,checked,_⟩ := ChoiceTape.framed_complete placed layout small picked
  cases Option.some.inj (enc.symm.trans actual)
  exact (ChoiceTape.admission placed rfl rfl rfl ready checked).2.2.mpr
    (fun n mem => Nat.le_trans (fit.small n mem) (by decide))

#print axioms ring
#print axioms available
#print axioms compact_zero
end Shared
end No.PermutationRelation
