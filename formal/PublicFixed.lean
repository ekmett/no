import PublicSaturation
import PublicStatement

/- Connect the worklist invariant to the actual source-specialized
   statement. Every retained gate has an unknown operand and none
   can determine another value by the public propagation rules. -/
namespace No.PublicFixed
open PublicPropagate (Cells candidate)
open Record (Plan)
open PublicValues (Pins)

private theorem determined {a : Cells} {g : Gate} {i n : Nat}
    (step : candidate a g = some (i,n)) (fixed : ∃ v, a[i]? = some (some v)) :
    ∀ j ∈ g.reads, a[j]? ≠ some none := by
  obtain ⟨v,known⟩ := fixed
  cases g with
  | add x y z | mul x y z =>
    simp [candidate,Option.bind_eq_some_iff,Option.join_eq_some_iff] at step
    simp [Gate.reads]
    grind
  | eq x y =>
    simp only [candidate] at step
    simp [Gate.reads]
    split at step
    · rename_i got
      rw [Option.join_eq_some_iff] at got
      grind
    · obtain ⟨_,got,h⟩ := Option.map_eq_some_iff.mp step
      rw [Option.join_eq_some_iff] at got
      grind
  | _ => contradiction

def Fixed (p : Plan) :=
  ∀ g ∈ p.gates, candidate p.slots.toArray g = none

theorem reduced {P : Plan} {pins : Pins}
    (scope : ∀ g ∈ P.gates, ∀ i ∈ g.reads, i < P.slots.length)
    (hit : PublicReduce.reduce P = some pins) : Fixed (PublicReduce.plan P pins) := by
  have ran := PublicPropagate.exported (PublicReduce.inferred hit)
  intro g mem
  obtain ⟨original,i,used,blank⟩ := (PublicReduce.retained hit).mp mem
  cases step : candidate (PublicReduce.plan P pins).slots.toArray g with
  | none => rfl
  | some pair =>
    obtain ⟨j,n⟩ := pair
    have known := PublicPropagate.saturated scope ran original step
    exact (determined step known i used (by simpa using blank)).elim

-- Test the extended plan, including publication gates, before comparison
-- scratch is added. The remaining gate list has exactly the mixed tests.
theorem statement {plan claims : ByteArray} {relation : GoldVerifierInput.Relation ByteArray}
    {s : PublicStatement.Statement}
    (hit : PublicStatement.read plan relation claims = some s) :
    (∀ g, g ∈ s.plan.gates ↔ g ∈ s.expanded.gates ∧
      ∃ i ∈ g.reads, s.plan.slots[i]? = some none) ∧
    Fixed s.plan ∧ PublicPropagate.infer s.plan = some [] := by
  have done := PublicStatement.reduced hit
  have scope : ∀ g ∈ s.literal.gates, ∀ i ∈ g.reads, i < s.literal.slots.length := by
    intro g mem i used
    rw [PublicStatement.Statement.literal,PublicValues.specialize,List.length_mapIdx]
    exact PublicStatement.extension_scope hit g mem i used
  have fixed := reduced scope done
  exact ⟨fun _ => PublicReduce.retained done,fixed,PublicPropagate.idle fixed⟩

-- In particular, adding new result slots cannot hide a mixed gate
-- from the original plan.
theorem source_gate {plan claims : ByteArray} {relation : GoldVerifierInput.Relation ByteArray}
    {s : PublicStatement.Statement} (hit : PublicStatement.read plan relation claims = some s)
    {g : Gate} (used : g ∈ s.base.gates) :
    g ∈ s.plan.gates ↔ ∃ i ∈ g.reads, s.plan.slots[i]? = some none := by
  rw [(statement hit).1]
  exact and_iff_right (List.mem_append_left _ used)

#print axioms source_gate
#print axioms PublicPropagate.exported
#print axioms PublicPropagate.idle
#print axioms reduced
#print axioms statement
end No.PublicFixed
