import ProducerQueue

/- An original equation can supply whichever port becomes determined
   last. A complete assignment with one such write per live equation
   forces that orientation in every other legal prefix. -/
namespace No.DirectedBounds
open Separator (Producer)

def ports (e : Producer) := [e.x,e.y,e.z]

def live (eqs : Array Producer) (knownB : Nat → Bool) : List Nat :=
  (List.range eqs.size).filter fun i =>
    eqs[i]?.any fun e => (ports e).any fun j => !(knownB j)

inductive Writes (eqs : Array Producer) : (Nat → Prop) → List (Nat × Nat) → Prop where
  | nil : Writes eqs known []
  | cons {known i e k tail} : eqs[i]? = some e → k ∈ ports e → ¬known k →
      (∀ j ∈ ports e, j = k ∨ known j) →
      Writes eqs (fun j => j = k ∨ known j) tail → Writes eqs known ((i,k)::tail)

variable {eqs : Array Producer} {known : Nat → Prop} {trace : List (Nat × Nat)}
  {i k : Nat} {knownB : Nat → Bool}

theorem Writes.fresh (steps : Writes eqs known trace) :
    ∀ k ∈ trace.map Prod.snd, ¬ known k := by
  induction steps with
  | nil => simp
  | cons _ _ fresh _ _ ih =>
    intro j mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact fresh
    · exact fun seen => ih j later (.inr seen)

theorem Writes.targets (steps : Writes eqs known trace) : (trace.map Prod.snd).Nodup := by
  induction steps with
  | nil => exact .nil
  | cons _ _ _ _ tail ih =>
    exact List.nodup_cons.mpr ⟨fun h => tail.fresh _ h (.inl rfl),ih⟩

theorem Writes.edge (steps : Writes eqs known trace) (hit : (i,k) ∈ trace) :
    ∃ e, eqs[i]? = some e ∧ k ∈ ports e := by
  induction steps with
  | nil => contradiction
  | cons lookup port _ _ _ ih =>
    rcases List.mem_cons.mp hit with eq|later
    · cases eq; exact ⟨_,lookup,port⟩
    · exact ih later

-- After the write all ports of this equation are known.
private theorem retired {e : Producer} (read : eqs[i]? = some e)
    (ready : ∀ j ∈ ports e, j = k ∨ known j)
    (rest : Writes eqs (fun j => j = k ∨ known j) trace) :
    i ∉ trace.map Prod.fst := by
  intro mem
  obtain ⟨⟨j,b⟩,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨f,other,p⟩ := rest.edge hit
  have same := Option.some.inj (other.symm.trans read)
  subst f
  exact rest.fresh b (List.mem_map_of_mem hit) (ready b p)

theorem Writes.sources (steps : Writes eqs known trace) : (trace.map Prod.fst).Nodup := by
  induction steps with
  | nil => exact .nil
  | cons read _ _ ready rest ih =>
    exact List.nodup_cons.mpr ⟨retired read ready rest,ih⟩

-- A target has only one owner, independently of how many times
-- that port occurs in its own equation.
theorem Writes.owner (steps : Writes eqs known trace) {j}
    (a : (i,k) ∈ trace) (b : (j,k) ∈ trace) : i = j := by
  induction steps with
  | nil => contradiction
  | cons _ _ _ _ tail ih =>
    rcases List.mem_cons.mp a with ha|ha <;> rcases List.mem_cons.mp b with hb|hb
    · cases ha; cases hb; rfl
    · cases ha; exact (tail.fresh k (List.mem_map_of_mem hb) (.inl rfl)).elim
    · cases hb; exact (tail.fresh k (List.mem_map_of_mem ha) (.inl rfl)).elim
    · exact ih ha hb

theorem Writes.active (steps : Writes eqs (fun i => knownB i = true) trace) :
    trace.map Prod.fst ⊆ live eqs knownB := by
  intro j hit
  obtain ⟨⟨i,k⟩,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨e,read,port⟩ := steps.edge mem
  have free : ¬ knownB k = true := steps.fresh k (List.mem_map_of_mem mem)
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Array.getElem?_eq_some_iff.mp read).choose,?_⟩
  simp only [read,Option.any_some,List.any_eq_true]
  exact ⟨k,port,by simpa using free⟩

-- In a competing prefix each remaining equation's original target is
-- still unknown. Its next eligible port must therefore be that target.
private theorem Writes.follows (steps : Writes eqs known trace)
    {now alt} (other : Writes eqs now alt)
    (pending : ∀ i ∈ alt.map Prod.fst, ∃ k, (i,k) ∈ trace ∧ ¬ now k) :
    alt ⊆ trace := by
  induction other with
  | nil => exact List.nil_subset _
  | @cons now i e k tail read port free ready rest ih =>
    obtain ⟨d,mem,missing⟩ := pending i List.mem_cons_self
    obtain ⟨f,edge,input⟩ := steps.edge mem
    have eq := Option.some.inj (edge.symm.trans read)
    subst f
    have bound := (ready d input).resolve_right missing
    subst d
    have fresh := retired read ready rest
    refine List.cons_subset.mpr ⟨mem,ih ?_⟩
    intro j hit
    obtain ⟨w,owner,openAt⟩ := pending j (List.mem_cons_of_mem _ hit)
    refine ⟨w,owner,fun seen => ?_⟩
    have same := seen.resolve_right openAt
    subst w
    exact fresh (steps.owner owner mem ▸ hit)

-- A distinct partial assignment fits into a covering list with a
-- residual suffix. Equality of the counts removes that suffix.
private theorem covered {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    ∃ rest, (xs ++ rest).Perm ys := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _⟩
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have take := List.perm_cons_erase (sub List.mem_cons_self)
    have next : xs ⊆ ys.erase i := by
      intro j hit
      have ne : j ≠ i := by rintro rfl;contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hit))
    obtain ⟨rest,perm⟩ := ih tail next
    exact ⟨rest,(perm.cons i).trans take.symm⟩

-- The positions may be a selected part of the original graph.
theorem Writes.covers (steps : Writes eqs known trace) {jobs : List Nat}
    (included : trace.map Prod.fst ⊆ jobs) (size : jobs.length = trace.length) :
    (trace.map Prod.fst).Perm jobs := by
  obtain ⟨rest,perm⟩ := covered steps.sources included
  have len := perm.length_eq
  simp only [List.length_append,List.length_map,size] at len
  have empty : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [empty] using perm

theorem Writes.exact (steps : Writes eqs (fun i => knownB i = true) trace)
    (size : (live eqs knownB).length = trace.length) :
    (trace.map Prod.fst).Perm (live eqs knownB) ∧
      ∀ alt, Writes eqs (fun i => knownB i = true) alt → alt ⊆ trace := by
  have perm := steps.covers steps.active size
  refine ⟨perm,fun alt other => steps.follows other ?_⟩
  intro i hit
  obtain ⟨⟨j,k⟩,mem,rfl⟩ := List.mem_map.mp (perm.symm.subset (other.active hit))
  exact ⟨k,mem,steps.fresh k (List.mem_map_of_mem mem)⟩

-- It also suffices to count the original unseeded slots. A cover
-- forces equality on both sides, so no extra destination can hide in
-- the trace and no active equality can remain unused.
theorem Writes.complete (steps : Writes eqs (fun i => knownB i = true) trace)
    {xs : List Nat} (distinct : xs.Nodup) (cover : xs ⊆ trace.map Prod.snd)
    (count : (live eqs knownB).length = xs.length) :
    (trace.map Prod.fst).Perm (live eqs knownB) ∧
    (trace.map Prod.snd).Perm xs ∧
    ∀ alt, Writes eqs (fun i => knownB i = true) alt → alt ⊆ trace := by
  obtain ⟨extra,mapped⟩ := covered distinct cover
  obtain ⟨_,used⟩ := covered steps.sources steps.active
  have supplied := mapped.length_eq
  have charged := used.length_eq
  simp only [List.length_append,List.length_map] at supplied charged
  have empty : extra = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [empty,List.append_nil] at mapped
  obtain ⟨perm,forced⟩ := steps.exact (by omega)
  exact ⟨perm,mapped.symm,forced⟩

#print axioms Writes.sources
#print axioms Writes.targets
#print axioms Writes.exact
#print axioms Writes.complete
end No.DirectedBounds
