import PermutationCover

/- A negative exact-cover trace. Derive every sibling from the original
   incidence relation, regardless of the order chosen for traversal. -/
namespace No.DynamicReplay.Cover.Search

variable {s : Store} {solution path : List Row} {c : Nat}

def Active (s : Store) (path : List Row) (c : Nat) : Bool :=
  0 < c && c ≤ s.width && path.all fun r => !(s.columns r).contains c

def alternatives (s : Store) (path : List Row) (c : Nat) :=
  s.rows.filter fun r => (s.columns r).contains c && (s.columns r).all (Active s path)

private theorem owner (exact : Exact s solution) (lo : 0 < c) (hi : c ≤ s.width) :
    ∃ r ∈ solution, c ∈ s.columns r ∧ ∀ q ∈ solution, c ∈ s.columns q → q = r := by
  have one := exact.2 (c-1) (by omega)
  rw [List.countP_eq_length_filter,show 1 + (c-1) = c by omega] at one
  obtain ⟨r,eq⟩ := List.length_eq_one_iff.mp one
  have same (q : Row) : q ∈ solution ∧ c ∈ s.columns q ↔ q = r := by
    simpa using (show q ∈ solution.filter (fun a => (s.columns a).contains c) ↔ q = r by
      rw [eq]; simp)
  obtain ⟨mem,touch⟩ := (same r).mpr rfl
  exact ⟨r,mem,touch,fun q h hit => (same q).mp ⟨h,hit⟩⟩

-- The row using an uncovered column in a completion cannot touch
-- any column already covered by the selected path.
theorem branch (ok : Ready s) (exact : Exact s solution)
    (soFar : path ⊆ solution) (openCol : Active s path c) :
    ∃ r ∈ alternatives s path c, r ∈ solution := by
  simp [Active,List.all_eq_true,-Prod.forall] at openCol
  obtain ⟨⟨lo,hi⟩,clear⟩ := openCol
  obtain ⟨r,mem,touch,_⟩ := owner exact lo hi
  refine ⟨r,?_,mem⟩
  simp only [alternatives,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem,
    List.all_eq_true]
  refine ⟨exact.1 mem,touch,?_⟩
  intro j hit
  obtain ⟨low,high⟩ := (layout ok (exact.1 mem)).2 j hit
  obtain ⟨_,_,_,only⟩ := owner exact low high
  simp [Active,show 0 < j by omega,high,List.all_eq_true,-Prod.forall]
  intro q prior overlap
  have eq := (only q (soFar prior) overlap).trans (only r mem hit).symm
  exact clear q prior (eq.symm ▸ touch)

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
def step (s : Store) : List Task → Event → Option (List Task)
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
private theorem live_step (ok : Ready s) (exact : Exact s solution)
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
      exact live.imp_left fun sub => ⟨sub,branch ok exact sub active⟩
    · rename_i p j rs r member
      rcases live with ⟨sub,q,hq,used⟩|tail
      · by_cases same : q = r
        · subst q; exact .inl (List.cons_subset.mpr ⟨used,sub⟩)
        · exact .inr (.inr (.inl ⟨sub,q,(List.mem_erase_of_ne same).mpr hq,used⟩))
      · exact .inr (.inr (.inr tail))
    · rename_i done
      simpa [done.2] using live
    · exact live.resolve_left id

def run (s : Store) (events : List Event) :=
  events.foldlM (step s) [.descend []]

theorem pending (ok : Ready s) (exact : Exact s solution)
    {events after} (accepted : run s events = some after) : after ≠ [] := by
  have many (tasks : List Task) (live : Live solution tasks)
      (done : events.foldlM (step s) tasks = some after) : Live solution after := by
    clear accepted
    induction events generalizing tasks with
    | nil => cases done; exact live
    | cons e es ih =>
      rw [List.foldlM_cons] at done
      obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp done
      exact ih _ (live_step ok exact live first) rest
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

theorem rejected (ok : Ready s) {events} (done : run s events = some [])
    (rest : Values → Prop) : ¬∃ v, Solves s.groups v ∧ rest v := by
  apply reject ok _ rest
  rintro ⟨_,exact⟩
  exact pending ok exact done rfl

#print axioms branch
#print axioms pending
#print axioms unfinished
#print axioms rejected
end No.DynamicReplay.Cover.Search
