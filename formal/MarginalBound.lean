import Marginal
import UnitFlowBound

/- All lanes use the same selector prefix. The number of lanes changes
   the number of equations, but adds nothing to any row's depth. -/
namespace No.Marginal
set_option autoImplicit false
open FlowBound (Closed Driven Origin Span Simple)

variable {banks : Banks} {i B R d : Nat} {b : Block}
  {h r : Nat → Nat} {free : Nat → Prop}

private theorem column : ∀ row ∈ rows banks, row.1 < banks.length := by
  rintro ⟨k,a⟩ hit
  obtain ⟨bs,hb,_⟩ := row_iff.mp hit
  exact (List.getElem?_eq_some_iff.mp hb).choose

private theorem leaf {row : UnitFlow.Row} {x : Nat} (hit : row ∈ rows banks)
    (use : x ∈ row.2.map (0+·)) : Reads banks x := by
  obtain ⟨k,a⟩ := row
  obtain ⟨bs,hb,ha⟩ := row_iff.mp hit
  exact ⟨bs,List.mem_of_getElem? hb,a,ha,by simpa using use⟩

private theorem depth_le (depth : ∀ bs ∈ banks, ∀ a ∈ bs, a.length ≤ 2^d) :
    ∀ row ∈ rows banks, row.2.length ≤ 2^d := by
  rintro ⟨k,a⟩ hit
  obtain ⟨bs,hb,ha⟩ := row_iff.mp hit
  exact depth bs (List.mem_of_getElem? hb) a ha

theorem shape (pass : build banks i = some b) : Simple b.gates := by
  rw [(emitted pass).1]
  exact UnitFlow.emit_shape _ _ _ _

theorem regions (pass : build banks i = some b) :
    ∀ g ∈ b.gates, ∀ x ∈ g.reads, Reads banks x ∨ i ≤ x ∧ x < i+b.slots.length := by
  intro g hit x use
  have cap := (limits pass).2.2 g hit x use
  rw [(emitted pass).1] at hit
  obtain ⟨row,mem,here | arg | later⟩ := UnitFlow.emit_reads hit use
  · exact .inr ⟨by omega,cap⟩
  · exact .inl (leaf mem arg)
  · exact .inr ⟨by omega,cap⟩

theorem destination (pass : build banks i = some b) :
    ∀ x y z, Gate.add x y z ∈ b.gates → i ≤ z ∧ z < i+b.slots.length := by
  obtain ⟨gates,len,_⟩ := emitted pass
  rw [gates]
  intro x y z hit
  have site := UnitFlow.target (limit:=i+banks.length)
    (fun row mem => Nat.add_lt_add_left (column row mem) i) hit
  omega

theorem honest (pass : build banks i = some b) (prior : Span h 0 i B)
    (closed : Closed b.gates h free)
    (room : ∀ j, i ≤ j → j < i+b.slots.length → free j)
    (depth : ∀ bs ∈ banks, ∀ a ∈ bs, a.length ≤ 2^d) :
    Span h i (i+b.slots.length) (B+d) := by
  obtain ⟨gates,len,valid⟩ := emitted pass
  rw [gates] at closed
  obtain ⟨targets,sums⟩ := UnitFlow.emit_honest closed
    (fun row mem x hx => prior x (Nat.zero_le _) (before pass x (leaf mem hx)))
    (depth_le depth) (fun row mem => room _ (by omega) (by have := column row mem; omega))
    (fun j lo hi => room j (by omega) (by omega))
  intro j lo hi
  by_cases earlier : j < i+banks.length
  · obtain ⟨k,rfl⟩ : ∃ k, j = i+k := ⟨j-i,by omega⟩
    have lt : k < banks.length := by omega
    have mem := List.getElem_mem lt
    have hit := List.head_mem (valid _ mem)
    exact targets _ (row_iff.mpr ⟨_,List.getElem?_eq_getElem lt,hit⟩)
  exact sums j (by omega) (by omega)

theorem driven (pass : build banks i = some b) (prior : Span r 0 i R)
    (small : ∀ j, i ≤ j → j < i+b.slots.length → h j+7 ≤ R)
    (origin : Origin b.gates h r i (i+b.slots.length))
    (depth : ∀ bs ∈ banks, ∀ a ∈ bs, a.length ≤ 2^d) :
    Driven b.gates r (R+d) := by
  obtain ⟨gates,len,_⟩ := emitted pass
  rw [gates] at origin ⊢
  exact UnitFlow.emit_driven (h:=h) (depth_le depth)
    (fun row mem => Nat.add_lt_add_left (column row mem) i)
    (fun j lo hi => small j (by omega) (by omega))
    (fun row mem x hx => prior x (Nat.zero_le _) (before pass x (leaf mem hx)))
    (fun j lo hi => origin j (by omega) (by omega))

#print axioms shape
#print axioms regions
#print axioms destination
#print axioms honest
#print axioms driven
end No.Marginal
