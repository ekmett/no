import ChoiceExact

/- Injective endpoints need only direct equality or zero checks,
   including when their label sets differ. -/
namespace No.ChoiceRelation
set_option autoImplicit false

private theorem once {xs : List Nat} (distinct : xs.Nodup) (k : Nat) : xs.count k ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp distinct
    by_cases eq : x = k
    · subst x; simp [List.count_eq_zero_of_not_mem miss]
    simpa [List.count_cons,eq,Ne.symm eq] using ih rest

private theorem card (e : Endpoint) (a : Array Nat) (k : Nat) :
    (e.buckets a k).length = e.labels.count k := by
  rw [← UnitFlow.indices_length]
  simp [Endpoint.buckets,Grouped.lookup,UnitFlow.indices]

private theorem singles {l r : List Nat} (sl : l.length ≤ 1) (sr : r.length ≤ 1)
    (used : 0 < l.length ∨ 0 < r.length) : (direct (l,r)).isSome := by
  rcases l with _|⟨x,_|l⟩ <;> rcases r with _|⟨y,_|r⟩ <;>
    simp [direct] at * <;> omega

theorem direct_price {ts : List Observation} (ns : List Nat)
    (unique : ∀ t ∈ ts, t.left.labels.Nodup ∧ t.right.labels.Nodup) :
    price ns (clauses ns ts) =
      (offset ns,ns.length + UnitFlow.cost (rows 1 ns) + (ts.map fun t => t.keys.length).sum) := by
  have simple : ∀ c ∈ clauses ns ts, (direct c).isSome := by
    intro c mem
    obtain ⟨t,hit,there⟩ := List.mem_flatMap.mp mem
    obtain ⟨k,seen,rfl⟩ := List.mem_map.mp there
    obtain ⟨l,r⟩ := unique t hit
    apply singles
    · rw [card]; exact once l k
    · rw [card]; exact once r k
    · rwa [card,card,List.count_pos_iff,List.count_pos_iff,← t.keys_iff]
  have empty : banks (clauses ns ts) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b member
    obtain ⟨c,mem,none,_⟩ := bank_iff.mp member
    have := simple c mem
    rw [none] at this; contradiction
  rw [price,empty,List.filterMap_length_eq_length.mpr simple]
  simp [UnitFlow.cost,Marginal.rows,clauses,List.length_flatMap,Observation.clauses]

#print axioms direct_price
end No.ChoiceRelation
