import ForestSlots

/- Choosing a representative does not choose a new answer coordinate.
   Compress the scan by root ID only until the first original wire that
   owns the requested domain, then read that wire's signed view. -/
namespace No.WordPool.Links.Slots

private def follow (t : Table) (fuel k : Nat) (flip : Bool) : Option (Nat × Bool) := do
  let cell ← t.cells[k]?
  if cell.node.parent = k then return (k,flip)
  let n+1 := fuel | none
  follow t n cell.node.parent (flip != cell.node.reflected)

def polarity (t : Table) (fuel i : Nat) : Option (Nat × Bool) := do
  let some k := t.index i | return (i,false)
  let (j,sign) ← follow t fuel k false
  return ((← t.cells[j]?).id,sign)

variable {t : Table} {fuel i j k : Nat} {h : Hash} {s u : Store} {flip sign : Bool} {a v : Word}

private theorem follow_ok (step : walk h t fuel k s flip a = some (j,sign,v,u)) :
    follow t fuel k flip = some (j,sign) := by
  induction fuel generalizing k s flip a with
  | zero =>
    rw [walk.eq_def] at step
    obtain ⟨cell,hit,step⟩ := Option.bind_eq_some_iff.mp step
    rw [follow.eq_def]
    by_cases stop : cell.node.parent = k
    · simp [stop] at step
      simp [hit,stop,← step.1,← step.2.1]
    · simp [stop] at step
  | succ n ih =>
    rw [walk.eq_def] at step
    obtain ⟨cell,hit,step⟩ := Option.bind_eq_some_iff.mp step
    rw [follow.eq_def]
    by_cases stop : cell.node.parent = k
    · simp [stop] at step
      simp [hit,stop,← step.1,← step.2.1]
    · simp [stop] at step
      obtain ⟨⟨next,w,r⟩,made,more⟩ := Option.bind_eq_some_iff.mp step
      rw [Views.compose] at made
      obtain ⟨⟨_,_⟩,_,endStep⟩ := Option.bind_eq_some_iff.mp made
      cases endStep
      simpa [hit,stop] using ih more

theorem polarity_ok (read : find h s t fuel i = some (j,sign,v,u)) :
    polarity t fuel i = some (j,sign) := by
  rw [find] at read
  cases start : t.index i with
  | none =>
    simp [start] at read
    simp [polarity,start,← read.1,← read.2.1]
  | some k =>
    simp only [start] at read
    obtain ⟨⟨root,bit,w,r⟩,step,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨cell,hit,done⟩ := Option.bind_eq_some_iff.mp read
    cases done
    simp [polarity,start,follow_ok step,hit]

-- The concrete sign and root agree with the logical affine view.
-- The skipped full computation would have produced its offset.
theorem at_path {m : Nodes} {d : Nat} {f : AffineView.View} (same : Mirrors t m)
    (path : Path s m i j f d) (live : History h s) (room : s.values.size+d ≤ radix)
    (enough : d ≤ fuel) :
    polarity t fuel i = some (j,f.reflected) ∧
      ∃ w u, find h s t fuel i = some (j,f.reflected,w,u) ∧
        Centered.Live u w f.offset ∧ SharedCalc.Pooled.Growth h s u d := by
  obtain ⟨w,u,called,held,growth⟩ := path.find_ok live room enough
  have actual := find_ok same called
  exact ⟨polarity_ok actual,w,u,actual,held,growth⟩

private theorem just_one {ids : List Nat} (once : ids.Nodup) (i : Nat) :
    ids.filter (· == i) = if i ∈ ids then [i] else [] := by
  induction ids with
  | nil => simp
  | cons j ids ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp once
    by_cases same : j = i
    · subst j;simp [ih rest,absent]
    · simp [same,Ne.symm same,ih rest]

-- A selected ID can use its map slot directly. An unattached
-- selection is left alone even if another unlinked root has bounds.
theorem selected {ids : List Nat} (once : ids.Nodup)
    (indexed : ∀ j, j ∈ ids ↔ (t.index j).isSome) (i : Nat) :
    (ids.filter (· == i)).filterMap t.index = (t.index i).toList := by
  rw [just_one once]
  cases key : t.index i <;> simp [key,indexed i]

#print axioms polarity_ok
#print axioms at_path
#print axioms selected
end No.WordPool.Links.Slots

namespace No.AffineView.Projection

-- After any prefix, the seen IDs are the requested roots already
-- represented by an original coordinate. Some requested roots may
-- have no stored node, especially after pair projection.
def Seen (f : Forest) (keys prior : List Nat) (seen : Std.TreeSet Nat) :=
  ∀ k, k ∈ seen ↔ k ∈ keys ∧ ∃ i ∈ prior, f.root i = k

variable {f : Forest} {keys prior : List Nat} {seen : Std.TreeSet Nat} {k i : Nat}

theorem seen_empty (f : Forest) (keys : List Nat) : Seen f keys [] ∅ := by simp [Seen]

theorem Seen.step (ok : Seen f keys prior seen) (i : Nat) :
    Seen f keys (prior ++ [i]) (if f.root i ∈ keys then seen.insert (f.root i) else seen) := by
  intro k
  split <;> simp [ok k] <;> grind

private theorem Seen.room (ok : Seen f keys prior seen) (relevant : k ∈ keys)
    (new : k ∉ seen) : seen.size < keys.length := by
  have full : ((seen.insert k).insertMany keys).Equiv (Std.TreeSet.ofList keys) := by
    apply Std.TreeSet.Equiv.of_forall_mem_iff
    intro j
    simp [ok j]
    grind
  have strict : (seen.insert k).size = seen.size+1 := by
    simp [Std.TreeSet.size_insert,new]
  rw [Nat.lt_iff_add_one_le,← strict]
  have bound : (Std.TreeSet.ofList keys).size ≤ keys.length := Std.TreeSet.size_ofList_le
  rw [← full.size_eq] at bound
  exact Nat.le_trans Std.TreeSet.size_le_size_insertMany_list bound

theorem Seen.complete (ok : Seen f keys prior seen) (all : seen.size = keys.length)
    (later : List Nat) : Seen f keys (prior ++ later) seen := by
  intro k
  constructor
  · intro active
    obtain ⟨needed,i,before,root⟩ := (ok _).mp active
    exact ⟨needed,i,List.mem_append_left _ before,root⟩
  · rintro ⟨needed,_⟩
    exact Classical.byContradiction (fun missing => Nat.ne_of_lt (ok.room needed missing) all)

theorem Seen.first (ok : Seen f keys prior seen) {later : List Nat}
    (order : (prior ++ i::later).Pairwise (· < ·)) :
    (seen.size ≠ keys.length ∧ f.root i ∈ keys ∧ f.root i ∉ seen) ↔
    (f.root i ∈ keys ∧ ∀ j ∈ prior ++ i::later, f.root j = f.root i → i ≤ j) := by
  obtain ⟨_,tail,before⟩ := List.pairwise_append.mp order
  constructor
  · rintro ⟨_,needed,new⟩
    refine ⟨needed,?_⟩
    intro j hit same
    rcases List.mem_append.mp hit with first|after
    · exact (new ((ok _).mpr ⟨needed,j,first,same⟩)).elim
    rcases List.mem_cons.mp after with rfl|later
    · exact Nat.le_refl _
    exact Nat.le_of_lt ((List.pairwise_cons.mp tail).1 _ later)
  · rintro ⟨needed,least⟩
    have new : f.root i ∉ seen := by
      intro duplicate
      obtain ⟨_,j,early,same⟩ := (ok _).mp duplicate
      exact Nat.not_le_of_gt (before j early i List.mem_cons_self)
        (least _ (List.mem_append_left _ early) same)
    exact ⟨Nat.ne_of_lt (ok.room needed new),needed,new⟩

theorem Seen.remaining (ok : Seen f keys prior seen) (relevant : k ∈ keys) :
    (seen.size ≠ keys.length ∧ k ∉ seen) ↔ ¬∃ j ∈ prior, f.root j = k := by
  refine ⟨fun missing owner => missing.2 ((ok _).mpr ⟨relevant,owner⟩),fun absent => ?_⟩
  have missing := fun hit => absent ((ok _).mp hit).2
  exact ⟨Nat.ne_of_lt (ok.room relevant missing),missing⟩

-- Ordinary projection creates no orphan keys. A separate comparison
-- pass can supply extra domains, for which the previous test is needed.
theorem Seen.projected {state : State} {table : Table} {d : Nat → Domain}
    (ok : Seen state.forest keys prior seen) (ready : Ready state prior)
    (built : project false state prior d = some table)
    (registered : ∀ k, k ∈ keys ↔ (table k).isSome) :
    ∀ k ∈ keys, k ∈ seen := by
  intro k hit
  obtain ⟨listed,fixed⟩ := ready.key built ((registered k).mp hit)
  exact (ok k).mpr ⟨hit,k,listed,fixed⟩

#print axioms Seen.projected
#print axioms Seen.step
#print axioms Seen.complete
#print axioms Seen.first
#print axioms Seen.remaining
end No.AffineView.Projection
