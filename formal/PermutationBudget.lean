import PermutationProposal
import PermutationExact

/- The public limits already pay for the source-side tuple matcher.
   Charge each observation at both endpoints, including repeated uses. -/
namespace No.PermutationRelation
set_option autoImplicit false
variable {α : Type} {rs : List (Row α)} {ts : List Observation}

private def square (n : Nat) := (n+1)*(n+1)

private theorem square_le {n : Nat} (small : n ≤ 256) : square n ≤ 258*n+1 := by
  have h := Nat.mul_le_mul_right n small
  rw [square,Nat.succ_mul,Nat.mul_succ]
  omega

-- Expose the two loop states of proposalCost by definitional equality.
private def rowStep (r : Row α) (work : Nat) : Option (ForInStep Nat) := do
  let n := r.supply.length
  guard (n ≤ 256 ∧ r.demand.length = n)
  if let some p := r.pin then guard (p.length = n)
  return .yield (work + 8*square n + 12*(n+1))

private abbrev State := MProd Nat Nat

private def endpointStep (ns : Array Nat) (e : Endpoint) (s : State) :
    Option (ForInStep State) := do
  let n ← ns[e.row]?
  guard (e.labels.length = n)
  guard (s.fst + n ≤ 32768)
  return .yield ⟨s.fst+n,s.snd+4*square n⟩

private def testStep (ns : Array Nat) (t : Observation) (s : State) :
    Option (ForInStep State) := do
  let ⟨refs,work⟩ ← forIn [t.left,t.right] s (endpointStep ns)
  return .yield ⟨refs,work⟩

private theorem loops :
    proposalCost rs ts = (do
      guard (rs.length ≤ 4096 ∧ ts.length ≤ 16384)
      guard ((widths rs).sum ≤ 4096)
      let work ← forIn rs 0 rowStep
      let ⟨_,total⟩ ← forIn ts (⟨0,work⟩ : State) (testStep (widths rs).toArray)
      return total) := rfl

private theorem rows_bound (work : Nat) (small : ∀ r ∈ rs, r.supply.length ≤ 256)
    (sizes : ∀ r ∈ rs, r.demand.length = r.supply.length ∧
      ∀ p, r.pin = some p → p.length = r.supply.length) :
    ∃ total, forIn rs work rowStep = some total ∧
      total ≤ work + 2076*(widths rs).sum + 20*rs.length := by
  induction rs generalizing work with
  | nil => exact ⟨_,rfl,by simp [widths]⟩
  | cons r rs ih =>
    obtain ⟨narrow,more⟩ := List.forall_mem_cons.mp small
    obtain ⟨⟨len,pins⟩,rest⟩ := List.forall_mem_cons.mp sizes
    let next := work + 8*square r.supply.length + 12*(r.supply.length+1)
    have step : rowStep r work = some (.yield next) := by
      cases h : r.pin with
      | none => simp [rowStep,h,narrow,len,guard,next]
      | some p => simp [rowStep,h,narrow,len,pins p h,guard,next]
    obtain ⟨total,hit,bound⟩ := ih next more rest
    refine ⟨total,by rw [List.forIn_cons,step]; exact hit,?_⟩
    have := square_le narrow
    simp only [next,widths,List.map_cons,List.sum_cons,List.length_cons] at bound ⊢
    omega

private def amount (ns : Array Nat) (t : Observation) :=
  ns[t.left.row]?.getD 0 + ns[t.right.row]?.getD 0

private theorem budget_eq :
    budget rs ts = (ts.map (amount (widths rs).toArray)).sum := by
  let ns := (widths rs).toArray
  suffices ∀ n : Nat, ts.foldl (fun z t => z + ns[t.left.row]?.getD 0 +
      ns[t.right.row]?.getD 0) n = n + (ts.map (amount ns)).sum by
    simpa only [Nat.zero_add] using this 0
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro n
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,amount]
    omega

private theorem endpoint_ok {e : Endpoint} (fit : e.Fits rs)
    (small : ∀ r ∈ rs, r.supply.length ≤ 256) :
    (widths rs).toArray[e.row]? = some e.labels.length ∧ e.labels.length ≤ 256 := by
  obtain ⟨r,here,len,_⟩ := fit
  exact ⟨by simp [widths,here,len],len.symm ▸ small _ (List.mem_of_getElem? here)⟩

private theorem tests_bound (refs work : Nat) (small : ∀ r ∈ rs, r.supply.length ≤ 256)
    (fit : Fits rs ts) (limit : refs + budget rs ts ≤ 32768) :
    ∃ total, forIn ts (⟨refs,work⟩ : State) (testStep (widths rs).toArray) =
        some ⟨refs + budget rs ts,total⟩ ∧
      total ≤ work + 1032*budget rs ts + 8*ts.length := by
  induction ts generalizing refs work with
  | nil => exact ⟨work,by simp [budget],by simp [budget]⟩
  | cons t ts ih =>
    obtain ⟨l,r⟩ := fit _ List.mem_cons_self
    obtain ⟨left,lh⟩ := endpoint_ok l small
    obtain ⟨right,rh⟩ := endpoint_ok r small
    have split : budget rs (t::ts) =
        t.left.labels.length + t.right.labels.length + budget rs ts := by
      simp only [budget_eq,List.map_cons,List.sum_cons,amount,left,right,Option.getD_some]
    rw [split] at limit ⊢
    have first : refs + t.left.labels.length ≤ 32768 := by omega
    have both : refs + t.left.labels.length + t.right.labels.length ≤ 32768 := by omega
    let next := work + 4*square t.left.labels.length + 4*square t.right.labels.length
    have step : testStep (widths rs).toArray t ⟨refs,work⟩ =
        some (.yield ⟨refs+t.left.labels.length+t.right.labels.length,next⟩) := by
      simp only [testStep,List.forIn_cons,endpointStep,left,right,first,both,guard,next,
        ↓reduceIte,Option.bind_eq_bind,Option.bind_some,List.forIn_nil,pure]
    obtain ⟨total,hit,bound⟩ := ih (refs+t.left.labels.length+t.right.labels.length) next
      (fun x mem => fit x (List.mem_cons_of_mem _ mem)) (by omega)
    refine ⟨total,?_,?_⟩
    · rw [List.forIn_cons,step]
      simpa only [Nat.add_assoc] using hit
    have a := square_le lh
    have b := square_le rh
    unfold next at bound
    rw [List.length_cons]
    omega

theorem admissible_of_preflight (pre : preflight rs ts)
    (sizes : ∀ r ∈ rs, r.demand.length = r.supply.length ∧
      ∀ p, r.pin = some p → p.length = r.supply.length) :
    Admissible rs ts 50000000 := by
  obtain ⟨rows,tests,total,small,limit,fit⟩ := preflight_iff.mp pre
  obtain ⟨work,scanned,subtotal⟩ := rows_bound 0 small sizes
  obtain ⟨cost,charged,bound⟩ := tests_bound 0 work small fit (by omega)
  refine ⟨sizes,fit,cost,?_,by omega⟩
  rw [loops]
  simp [guard,rows,tests,total,scanned,charged]

theorem admissible_of_valid {js : List (List Nat)} (pre : preflight rs ts)
    (valid : Valid rs ts js) : Admissible rs ts 50000000 := by
  apply admissible_of_preflight pre
  have ok := valid.1
  clear pre valid
  induction ok with
  | nil => simp
  | @cons r j _ _ h _ rest =>
    have len : j.length = r.supply.length := by simpa using h.1.2.length_eq
    refine List.forall_mem_cons.mpr ⟨⟨h.1.1.length_eq.symm.trans len,?_⟩,rest⟩
    intro p eq
    rwa [← h.2 p eq]

#print axioms admissible_of_preflight
#print axioms admissible_of_valid
end No.PermutationRelation
