import ResourceCover

/- A negative exact-cover trace. Derive every sibling from the original
   incidence relation, regardless of the order chosen for traversal. -/
namespace No.DynamicReplay.Cover.Search

variable {s : Incidence} {solution path : List Row} {c : Nat}

-- Secondary columns are conflict checks only. In particular, an
-- unused optional column with no remaining rows cannot refute a branch.
def clear (s : Incidence) (path : List Row) (c : Nat) : Bool :=
  path.all fun r => !(s.columns r).contains c

def Active (s : Incidence) (path : List Row) (c : Nat) : Bool :=
  0 < c && c ≤ s.primary && clear s path c

def alternatives (s : Incidence) (path : List Row) (c : Nat) :=
  s.rows.filter fun r => (s.columns r).contains c && (s.columns r).all (clear s path)

-- Every completion must use one of the remaining rows of an active
-- primary. That row cannot touch any previously used column.
theorem branch (exact : Covers s solution)
    (soFar : path ⊆ solution) (openCol : Active s path c) :
    ∃ r ∈ alternatives s path c, r ∈ solution := by
  simp [Active,clear,List.all_eq_true,-Prod.forall] at openCol
  obtain ⟨⟨lo,hi⟩,unused⟩ := openCol
  have one := exact.required (c-1) (by omega)
  rw [show 1 + (c-1) = c by omega] at one
  obtain ⟨r,mem,h⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_eq (by decide : 0 < 1) one.symm)
  have touch := List.contains_iff_mem.mp h
  refine ⟨r,?_,mem⟩
  simp only [alternatives,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem,
    List.all_eq_true]
  refine ⟨exact.selected mem,touch,?_⟩
  intro j hit
  simp [clear,List.all_eq_true,-Prod.forall]
  intro q prior overlap
  have eq := exact.exclusive r mem q (soFar prior) j hit overlap
  exact unused q prior (eq ▸ touch)

inductive Event
  | column (c : Nat)
  | pick (r : Row)
  | close (c : Nat)
  | restored (r : Row)

inductive Task
  | descend (path : List Row)
  | siblings (path : List Row) (column : Nat) (todo : List Row)
  | restore (r : Row)

-- The column remains hidden between siblings. Return to the saved
-- path only after restoring the picked row's other columns.
def step (s : Incidence) : List Task → Event → Option (List Task)
  | .descend p :: ts, .column j =>
    if Active s p j then some (.siblings p j (alternatives s p j) :: ts) else none
  | .siblings p j rs :: ts, .pick r =>
    if r ∈ rs then
      some (.descend (r::p) :: .restore r :: .siblings p j (rs.erase r) :: ts)
    else none
  | .siblings _ j rs :: ts, .close k => if j = k ∧ rs = [] then some ts else none
  | .restore r :: ts, .restored q => if r = q then some ts else none
  | _,_ => none

private def Extends (solution : List Row) : Task → Prop
  | .descend p => p ⊆ solution
  | .siblings p _ rs => p ⊆ solution ∧ ∃ r ∈ rs, r ∈ solution
  | .restore _ => False

private def Live (solution : List Row) : List Task → Prop
  | [] => False
  | t::ts => Extends solution t ∨ Live solution ts

-- At a pick the solution goes down that child, or it stays among
-- the unvisited alternatives. Restoring a link cannot erase it.
private theorem live_step (exact : Covers s solution)
    {before after : List Task} {e : Event}
    (live : Live solution before) (hit : step s before e = some after) :
    Live solution after := by
  cases before with
  | nil => contradiction
  | cons task ts =>
    cases task <;> cases e <;> try contradiction
    all_goals
      rw [step] at hit
      split at hit <;> try contradiction
      cases hit
      simp only [Live,Extends] at live ⊢
    · rename_i active
      exact live.imp_left fun sub => ⟨sub,branch exact sub active⟩
    · rename_i p j rs r member
      rcases live with ⟨sub,q,hq,used⟩|tail
      · by_cases same : q = r
        · subst q; exact .inl (List.cons_subset.mpr ⟨used,sub⟩)
        · exact .inr (.inr (.inl ⟨sub,q,(List.mem_erase_of_ne same).mpr hq,used⟩))
      · exact .inr (.inr (.inr tail))
    · rename_i done
      simpa [done.2] using live
    · exact live.resolve_left id

def run (s : Incidence) (events : List Event) :=
  events.foldlM (step s) [.descend []]

theorem pending (exact : Covers s solution)
    {events after} (accepted : run s events = some after) : after ≠ [] := by
  have many (tasks : List Task) (live : Live solution tasks)
      (done : events.foldlM (step s) tasks = some after) : Live solution after := by
    clear accepted
    induction events generalizing tasks with
    | nil => cases done; exact live
    | cons e es ih =>
      rw [List.foldlM_cons] at done
      obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp done
      exact ih _ (live_step exact live first) rest
  have remains := many [.descend []] (.inl (List.nil_subset _)) accepted
  rintro rfl
  simp [Live] at remains

-- An interrupted prefix can retain work even for an impossible
-- matrix. It cannot certify exhaustion before the final close.
theorem unfinished {earlier suffix : List Event} {e last}
    (continued : run s (earlier ++ e :: suffix) = some last) :
    ∃ tasks, run s earlier = some tasks ∧ tasks ≠ [] := by
  rw [run,List.foldlM_append] at continued
  obtain ⟨tasks,first,rest⟩ := Option.bind_eq_some_iff.mp continued
  refine ⟨tasks,first,?_⟩
  rintro rfl
  rw [List.foldlM_cons] at rest
  contradiction

theorem refuted {events} (done : run s events = some []) :
    ¬∃ rs, Covers s rs := by
  rintro ⟨_,hit⟩
  exact pending hit done rfl

theorem rejected {store : Store} (ok : Ready store) {events}
    (done : run store.incidence events = some []) (rest : Values → Prop) :
    ¬∃ v, Solves store.groups v ∧ rest v := by
  apply reject ok _ rest
  rintro ⟨rs,hit⟩
  exact refuted done ⟨rs,(pure_iff ok).mpr hit⟩

#print axioms branch
#print axioms pending
#print axioms unfinished
#print axioms refuted
#print axioms rejected
end No.DynamicReplay.Cover.Search
