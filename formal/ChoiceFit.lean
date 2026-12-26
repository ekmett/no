import ChoiceBanks

/- Before grouping labels, bound the total width of every referenced
   row, including repetitions. These guards follow from the final slot
   and gate limits on any well-formed input. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open UnitFlow (cost)

private def occurrences (cs : List Clause) :=
  (cs.map fun c => c.1.length + c.2.length).sum

private theorem occurrence_add (as bs : List Clause) :
    occurrences (as ++ bs) = occurrences as + occurrences bs := by
  simp [occurrences,List.sum_append_nat]

variable {ns : List Nat} {ts : List Observation}

private theorem countSide (ks : List Nat) (nd : ks.Nodup) (e : Endpoint)
    (covers : e.labels ⊆ ks) (offsets : Array Nat) :
    (ks.map fun k => (e.buckets offsets k).length).sum = e.labels.length := by
  have h := Grouped.gather Prod.fst ks nd e.labels.zipIdx (by
    rintro ⟨x,i⟩ hit
    exact covers (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit)))
  simpa [List.length_flatMap,Endpoint.buckets,Grouped.lookup,Function.comp_def] using h.length_eq

private theorem labels (t : Observation) (offsets : Array Nat) :
    occurrences (t.clauses offsets) = t.left.labels.length + t.right.labels.length := by
  have dist : t.keys.Nodup :=
    (List.mergeSort_perm ..).symm.nodup Std.HashMap.nodup_keys
  have left := countSide t.keys dist t.left (fun k h => (t.keys_iff _).mpr (.inl h)) offsets
  have right := countSide t.keys dist t.right (fun k h => (t.keys_iff _).mpr (.inr h)) offsets
  rw [← left,← right,Observation.clauses,occurrences,List.map_map]
  generalize t.keys = ks
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih,Function.comp_apply]; omega

private theorem reference_count (ok : WellFormed ns ts) :
    budget ns ts = occurrences (clauses ns ts) ∧ ts.length ≤ (clauses ns ts).length := by
  have sum (k : Nat) (tests : List Observation) (h : WellFormed ns tests) :
      tests.foldl (fun n t => n + t.width ns.toArray) k = k + occurrences (clauses ns tests) ∧
        tests.length ≤ (clauses ns tests).length := by
    induction tests generalizing k with
    | nil => simp [clauses,occurrences]
    | cons t tests ih =>
      obtain ⟨⟨l,r⟩,more⟩ := List.forall_mem_cons.mp h.2
      obtain ⟨same,len⟩ := ih (k+t.width ns.toArray) ⟨h.1,more⟩
      change ns[t.left.row]? = some _ at l
      change ns[t.right.row]? = some _ at r
      have pos := h.1 _ (List.mem_of_getElem? l)
      have contains := (t.keys_iff _).mpr (.inl (List.getElem_mem pos))
      have key := List.length_pos_of_mem contains
      have eq : clauses ns (t::tests) =
          t.clauses (starts 1 ns).toArray ++ clauses ns tests := List.flatMap_cons
      rw [eq,List.foldl_cons,occurrence_add,labels,same,List.length_cons,
        List.length_append,Observation.clauses,List.length_map]
      simp only [Observation.width,List.getElem?_toArray,l,r,Option.getD_some]
      omega
  simpa [budget] using sum 0 ts ok

private theorem marginal_cost (bs : Marginal.Banks) :
    cost (Marginal.rows bs) = (bs.flatMap fun b => b.map fun xs => xs.length - 2).sum := by
  rw [cost,Marginal.rows,List.map_flatMap]
  conv => rhs; rw [← List.zipIdx_map_fst 0 bs,List.flatMap_map]
  simp only [List.map_map,Function.comp_def]

private def checks (cs : List Clause) :=
  (cs.filterMap direct).length + 2 * (banks cs).length + cost (Marginal.rows (banks cs))

private theorem accounting (cs : List Clause) :
    occurrences cs ≤ 3 * checks cs ∧ cs.length ≤ checks cs := by
  induction cs with
  | nil => simp [occurrences,checks,banks,marginal_cost]
  | cons c cs ih =>
    have eq : occurrences (c::cs) = c.1.length+c.2.length + occurrences cs := rfl
    rw [eq,List.length_cons]
    cases h : direct c with
    | none =>
      have extra : checks (c::cs) = checks cs + 2 + (c.1.length-2) + (c.2.length-2) := by
        simp only [checks,marginal_cost,banks,List.filterMap_cons,h,Option.isSome_none,
          Bool.false_eq_true,if_false,List.length_cons,List.flatMap_cons,List.map_cons,List.map_nil,
          List.sum_append_nat,List.sum_cons,List.sum_nil]
        omega
      omega
    | some g =>
      have extra : checks (c::cs) = checks cs + 1 := by
        simp [checks,banks,h]; omega
      have bound : c.1.length + c.2.length ≤ 2 := by
        unfold direct at h
        split at h <;> cases h <;> simp
      omega

theorem room_preflight (ok : WellFormed ns ts) (room : Room ns ts) : preflight ns ts := by
  obtain ⟨count,size⟩ := reference_count ok
  obtain ⟨bound,num⟩ := accounting (clauses ns ts)
  have short : ns.length ≤ ns.sum := by
    have all := ok.1
    clear ok room count size bound num
    induction ns with
    | nil => exact Nat.le_refl _
    | cons n ns ih =>
      obtain ⟨pos,rest⟩ := List.forall_mem_cons.mp all
      have := ih rest
      rw [List.length_cons,List.sum_cons]; omega
  apply preflight_iff.mpr
  unfold Room price offset at room
  dsimp only at room
  unfold checks at *
  exact ⟨ok,by omega,by omega,by omega,by omega⟩

#print axioms room_preflight

private theorem marginal_ready (ok : WellFormed ns ts) (room : Room ns ts) :
    (Marginal.build (banks (clauses ns ts)) (offset ns)).isSome := by
  let cs := clauses ns ts
  let bs := banks cs
  let i := offset ns
  have limits : i+bs.length+cost (Marginal.rows bs) ≤ 4096 ∧
      ns.length + cost (rows 1 ns) + (cs.filterMap direct).length +
        2*bs.length + cost (Marginal.rows bs) ≤ 16384 := room
  have seen : ∀ b ∈ bs, b ≠ [] ∧ ∀ a ∈ b, ∀ x ∈ a, x < i := by
    intro b h
    constructor
    · obtain ⟨_,_,_,rfl⟩ := bank_iff.mp h; simp
    · intro a ha x hx
      have prev := inputs_before (prior ok) x ⟨b,h,a,ha,hx⟩
      exact Nat.lt_of_lt_of_le prev (Nat.le_add_right ..)
  have total : (bs.map List.length).sum = 2*bs.length := length_two cs
  have pair : (Marginal.rows bs).length = 2*bs.length := by
    rw [← total,Marginal.rows,List.length_flatMap]
    conv => rhs; rw [← List.zipIdx_map_fst 0 bs]
    simp only [List.map_map,List.length_map,Function.comp_def]
  change (Marginal.build bs i).isSome
  have initial : i + bs.length ≤ 4096 := by omega
  have separate : (bs.map List.length).sum ≤ 16384 := by omega
  have all : (Marginal.rows bs).length + cost (Marginal.rows bs) ≤ 16384 := by omega
  simp [Marginal.build,guard,initial,separate,limits.1,all,List.all_eq_true,if_pos seen]

variable {p : Tape}

theorem built (ok : build ns ts = some p) :
    WellFormed ns ts ∧ Room ns ts ∧
    ∃ b, Marginal.build (banks (clauses ns ts)) (offset ns) = some b ∧
      p = tape ns ts (clauses ns ts) b := by
  simp [build,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨pre,room,b,pass,rfl⟩ := ok
  exact ⟨(preflight_iff.mp pre).1,room,_,pass,rfl⟩

theorem build_iff :
    (build ns ts).isSome ↔ WellFormed ns ts ∧ Room ns ts := by
  constructor
  · intro h
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(built ok).1,(built ok).2.1⟩
  rintro ⟨valid,room⟩
  obtain ⟨_,ready⟩ := Option.isSome_iff_exists.mp (marginal_ready valid room)
  have check := room_preflight valid room
  simp only [Room] at room
  simp [build,guard,check,room,ready]

theorem front_length (ns : List Nat) : (front ns).length = offset ns := by
  simp [front,offset,Nat.add_comm 1]; omega

private theorem row_count (ns : List Nat) (i aux : Nat) :
    (UnitFlow.emit 0 0 aux (rows i ns)).length = ns.length + cost (rows i ns) := by
  induction ns generalizing i aux with
  | nil => rfl
  | cons n ns ih =>
    rw [rows,UnitFlow.emit,List.length_append,BalancedSum.equation_length,ih]
    simp [cost]; omega

theorem size (hit : build ns ts = some p) :
    (p.plan.slots.length,p.plan.gates.length) = price ns (clauses ns ts) := by
  obtain ⟨_,_,b,out,rfl⟩ := built hit
  obtain ⟨len,count⟩ := Marginal.size out
  simp only [tape,List.length_append,row_count,front_length,len,count,length_two,price]
  simp only [Nat.add_assoc]

theorem limits (hit : build ns ts = some p) :
    p.plan.slots.length ≤ 4096 ∧ p.plan.gates.length ≤ 16384 ∧
    ∀ g ∈ p.plan.gates, ∀ k ∈ g.reads, k < p.plan.slots.length := by
  have room := (built hit).2.1
  rw [Room,← size hit] at room
  refine ⟨room.1,room.2,?_⟩
  obtain ⟨valid,_,b,out,rfl⟩ := built hit
  simp only [tape,List.length_append,front_length,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,(Marginal.limits out).2.2⟩
  · have safe : PermutationTape.Inside 0 (offset ns)
        (UnitFlow.emit 0 0 (1+ns.sum) (rows 1 ns)) := by
      apply UnitFlow.emit_inside (Nat.zero_le _) (Nat.le_refl _)
      · intro row mem
        obtain ⟨atZero,_⟩ := row_range _ _ row mem
        rw [atZero]
        omega
      intro row mem x hx
      have := (row_range _ _ row mem).2 _ hx
      omega
    exact fun g hg k hk => Nat.lt_of_lt_of_le (safe g hg k hk).2 (Nat.le_add_right ..)
  · intro g h k hk
    obtain ⟨c,mem,got⟩ := List.mem_filterMap.mp h
    have := direct_before (prior valid c mem) got k hk
    unfold offset; omega

#print axioms build_iff
#print axioms size
#print axioms limits
end No.ChoiceRelation
