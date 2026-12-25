import PlanText

/- A successful decode supplies the dimensions, wire scope and literal
   range required by field and exact tape allocation. -/
open No No.Record
namespace No.TextRecord

-- The invariant grows with both arrays. A later slot declaration
-- preserves the scope of every earlier gate.
private theorem loop_bound {xs : List α} {init out : β} {step : α → β → Option (ForInStep β)}
    {P : β → Prop} (ok : forIn xs init step = some out)
    (start : P init) (next : ∀ x b s, P b → step x b = some s → P s.value) : P out := by
  induction xs generalizing init with
  | nil => simp at ok; exact ok ▸ start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨s,read,more⟩ := Option.bind_eq_some_iff.mp ok
    have bound := next _ _ _ start read
    cases s with
    | done b => cases more; exact bound
    | yield b => exact ih more bound

private theorem decoded {source p} (parsed : decodePlan source = some p) :
    (∃ n : Nat, p.width = 16*n ∧ 1 ≤ n ∧ n ≤ 32) ∧ p.slots.length ≤ 4096 ∧
    p.gates.length ≤ 16384 ∧ (∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) ∧
    ∀ v, some v ∈ p.slots → v < 2^p.width := by
  unfold decodePlan at parsed
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp parsed
  split at body <;> try contradiction
  split at body <;> try contradiction
  obtain ⟨w,_,steps⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_,fits,steps⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨r,read,steps⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp steps
  cases eq
  simp [guard] at fits
  refine ⟨⟨w/16,by dsimp; omega,by omega,by omega⟩,?_⟩
  simp only [Array.length_toList,Array.mem_toList_iff]
  refine loop_bound (P:=fun t => t.2.size ≤ 4096 ∧ t.1.size ≤ 16384 ∧
    (∀ g ∈ t.1, ∀ i ∈ g.reads, i < t.2.size) ∧
    ∀ v, some v ∈ t.2 → v < 2^w) read (by simp) ?_
  intro line b s prior ok
  dsimp at ok
  split at ok <;> simp [Option.bind_eq_some_iff,guard,List.all_eq_true] at ok
  · obtain ⟨good,rfl⟩ := ok
    refine ⟨by simpa [ForInStep.value] using good.1,good.2,fun g mem i hit => ?_,?_⟩
    · simpa [ForInStep.value] using Nat.lt_succ_of_lt (prior.2.2.1 g mem i hit)
    · exact fun v mem => prior.2.2.2 v ((Array.mem_push.mp mem).resolve_right (by simp))
  · obtain ⟨k,_,bound,good,rfl⟩ := ok
    refine ⟨by simpa [ForInStep.value] using good.1,good.2,fun g mem i hit => ?_,?_⟩
    · simpa [ForInStep.value] using Nat.lt_succ_of_lt (prior.2.2.1 g mem i hit)
    · intro value mem
      rcases Array.mem_push.mp mem with old | eq
      · exact prior.2.2.2 _ old
      · cases eq; exact bound
  · obtain ⟨gate,_,valid,good,rfl⟩ := ok
    refine ⟨good.1,by simpa [ForInStep.value] using good.2,?_,prior.2.2.2⟩
    intro g mem
    rcases Array.mem_push.mp mem with earlier | rfl
    · exact prior.2.2.1 g earlier
    · exact valid

theorem decoded_layout {source p} (parsed : decodePlan source = some p) :
    ∃ n : Nat, p.width = 16*n ∧ 1 ≤ n ∧ n ≤ 32 ∧ p.slots.length ≤ 4096 ∧ p.gates.length ≤ 16384 := by
  obtain ⟨⟨n,width,lo,hi⟩,slots,gates,_⟩ := decoded parsed
  exact ⟨n,width,lo,hi,slots,gates⟩

theorem decoded_scope {source p} (parsed : decodePlan source = some p) :
    ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length :=
  (decoded parsed).2.2.2.1

theorem decoded_literal {source p} (parsed : decodePlan source = some p) :
    ∀ v, some v ∈ p.slots → v < 2^p.width :=
  (decoded parsed).2.2.2.2

#print axioms decoded_literal
#print axioms decoded_scope
#print axioms decoded_layout

end No.TextRecord
