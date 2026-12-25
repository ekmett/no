import IndexBounds
import PlanAbstract

/- Each ordinary domain contributes a table of alternative readbacks.
   A row records observations that must hold together at one candidate
   type. Different rows need not agree. -/
namespace No.Pattern.Joint
open Index

structure Sample where
  slot : Nat
  indices : List Nat
  target : Ty
  deriving DecidableEq

abbrev Matrix := List (List (List Sample))

abbrev Sample.reads (s : Sample) (p : Ty) :=
  instMany p (s.indices.map Ix.var) = s.target

def Satisfied (ρ : Nat → Ty) (m : Matrix) :=
  ∀ table ∈ m, ∃ row ∈ table, ∀ s ∈ row, s.reads (ρ s.slot)

-- One mandatory table suffices to supply candidates at these exact
-- arguments when every alternative reads the same family there.
def covers (s : Sample) (table : List (List Sample)) : Bool :=
  table.all fun row => row.any fun x => x.slot == s.slot && x.indices == s.indices

theorem sameObservation {ρ m table s} (ok : Satisfied ρ m) (mem : table ∈ m)
    (required : covers s table) (chosen : ρ s.slot = abstractMotive s.indices s.target) :
    ∃ row ∈ table, s ∈ row := by
  obtain ⟨row,hit,valid⟩ := ok table mem
  obtain ⟨x,present,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp required row hit)
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  have read := valid x present
  rw [Sample.reads,eq.1,eq.2,chosen,inst_abstractMotive] at read
  have same : x = s := by
    cases x; cases s
    exact Sample.mk.injEq .. |>.mpr ⟨eq.1,eq.2,read.symm⟩
  exact ⟨row,hit,same ▸ present⟩

-- Test every occurrence of the selected family within a row. Leave
-- observations of other families at their original lexical slots.
private def review (slot : Nat) (p : Ty) : List Sample → Option (List Sample)
  | [] => some []
  | s::row =>
    if s.slot = slot then
      if s.reads p then review slot p row else none
    else (review slot p row).map (s :: ·)

def restrict (slot : Nat) (p : Ty) : Matrix → Option Matrix
  | [] => some []
  | table::rest => do
    let rows := table.filterMap (review slot p)
    guard (!rows.isEmpty)
    let tail ← restrict slot p rest
    return if rows.any List.isEmpty then tail else rows::tail

-- The formal operands are variables. Instantiation therefore replaces
-- leaves with leaves. Charge once for each scanned table, row and
-- observation, plus the body, actual indices and target at each read.
def work (slot : Nat) (p : Ty) (m : Matrix) : Nat :=
  if m.isEmpty then 0 else
  let size := (dimensions p).1
  m.foldl (fun n table => table.foldl (fun k row => row.foldl (fun cost s =>
    if s.slot = slot then cost + 1 + size + s.indices.length + (dimensions s.target).1
    else cost + 1) (k + 1)) (n + 1)) 0

-- Successful restriction is exact, including the relative order and
-- multiplicity of all observations at other slots.
private theorem review_iff {slot p row out} :
    review slot p row = some out ↔
      (∀ s ∈ row, s.slot = slot → s.reads p) ∧ row.filter (·.slot != slot) = out := by
  induction row generalizing out with
  | nil => simp [review]
  | cons s row ih =>
    by_cases same : s.slot = slot
    · simp [review,same,ih,and_assoc]
    · simp [review,same,Option.map_eq_some_iff,ih,and_assoc]

private def Holds (ρ : Nat → Ty) (table : List (List Sample)) :=
  ∃ row ∈ table, ∀ s ∈ row, s.reads (ρ s.slot)

private theorem readback (ρ : Nat → Ty) (slot p table) :
    Holds (fun i => if i = slot then p else ρ i) table ↔
      Holds ρ (table.filterMap (review slot p)) := by
  constructor
  · rintro ⟨row,mem,agree⟩
    have same : ∀ s ∈ row, s.slot = slot → s.reads p :=
      fun s inside eq => by simpa only [if_pos eq] using agree s inside
    refine ⟨_,List.mem_filterMap.mpr ⟨row,mem,review_iff.mpr ⟨same,rfl⟩⟩,?_⟩
    intro s hit
    obtain ⟨inside,other⟩ := List.mem_filter.mp hit
    have ne : s.slot ≠ slot := by simpa using other
    simpa only [if_neg ne] using agree s inside
  · rintro ⟨out,hit,agree⟩
    obtain ⟨row,mem,test⟩ := List.mem_filterMap.mp hit
    obtain ⟨same,rfl⟩ := review_iff.mp test
    refine ⟨row,mem,?_⟩
    intro s inside
    dsimp only
    split
    · exact same s inside (by assumption)
    next ne => exact agree s (List.mem_filter.mpr ⟨inside,by simpa using ne⟩)

private def keep (rows : List (List Sample)) (tail : Matrix) :=
  if rows.any List.isEmpty then tail else rows::tail

private theorem keep_iff (ρ rows tail) :
    Satisfied ρ (keep rows tail) ↔ Holds ρ rows ∧ Satisfied ρ tail := by
  unfold keep
  split
  next hit =>
    obtain ⟨row,mem,empty⟩ := List.any_eq_true.mp hit
    have yes : Holds ρ rows := ⟨row,mem,by simp [List.isEmpty_iff.mp empty]⟩
    exact (and_iff_right yes).symm
  · exact List.forall_mem_cons

private theorem restrict_cons {slot p table m out} :
    restrict slot p (table::m) = some out ↔
      let rows := table.filterMap (review slot p)
      rows ≠ [] ∧ ∃ tail, restrict slot p m = some tail ∧ keep rows tail = out := by
  simp [restrict,guard,Option.bind_eq_some_iff,keep]

-- Read this in either direction. A satisfying total assignment descends
-- to the remainder. Any solution there extends by installing the selected
-- family, with no obligation on the previous contents of its slot.
theorem restrict_iff (ρ : Nat → Ty) (slot p m) :
    Satisfied (fun i => if i = slot then p else ρ i) m ↔
      ∃ out, restrict slot p m = some out ∧ Satisfied ρ out := by
  induction m with
  | nil => simp [restrict,Satisfied]
  | cons table m ih =>
    have cons (σ) : Satisfied σ (table::m) ↔ Holds σ table ∧ Satisfied σ m :=
      List.forall_mem_cons
    rw [cons,readback,ih]
    constructor
    · rintro ⟨holds,tail,ok,sat⟩
      have alive : table.filterMap (review slot p) ≠ [] := by
        obtain ⟨_,hit,_⟩ := holds
        exact List.ne_nil_of_mem hit
      exact ⟨_,restrict_cons.mpr ⟨alive,tail,ok,rfl⟩,(keep_iff ..).mpr ⟨holds,sat⟩⟩
    · rintro ⟨out,hit,sat⟩
      obtain ⟨_,tail,ok,rfl⟩ := restrict_cons.mp hit
      obtain ⟨holds,rest⟩ := (keep_iff ..).mp sat
      exact ⟨holds,tail,ok,rest⟩

theorem restrict_keeps {ρ : Nat → Ty} {slot p} (fixed : ρ slot = p) (m) :
    Satisfied ρ m ↔ ∃ out, restrict slot p m = some out ∧ Satisfied ρ out := by
  have same : (fun i => if i = slot then p else ρ i) = ρ := by
    funext i
    split
    · subst i; exact fixed.symm
    · rfl
  simpa only [same] using restrict_iff ρ slot p m

theorem cleared {slot p m out} (hit : restrict slot p m = some out) :
    ∀ table ∈ out, ∀ row ∈ table, ∀ s ∈ row, s.slot ≠ slot := by
  induction m generalizing out with
  | nil => cases hit; simp
  | cons table m ih =>
    obtain ⟨_,tail,ok,rfl⟩ := restrict_cons.mp hit
    unfold keep
    split
    · exact ih ok
    rw [List.forall_mem_cons]
    refine ⟨?_,ih ok⟩
    intro row mem s inside
    obtain ⟨_,_,test⟩ := List.mem_filterMap.mp mem
    obtain ⟨_,rfl⟩ := review_iff.mp test
    simpa using (List.mem_filter.mp inside).2

theorem restrict_empty (slot p) : restrict slot p [] = some [] := rfl

theorem work_empty (slot p) : work slot p [] = 0 := rfl

theorem restrict_success {ρ m} (ok : Satisfied ρ m) (slot) :
    ∃ out, restrict slot (ρ slot) m = some out ∧ Satisfied ρ out :=
  (restrict_keeps (ρ:=ρ) (slot:=slot) rfl m).mp ok

private theorem independent {i j : Nat} (ne : i ≠ j) (p q : Ty) (row) :
    (review i p row).bind (review j q) = (review j q row).bind (review i p) := by
  induction row with
  | nil => rfl
  | cons s row ih =>
    by_cases left : s.slot = i
    · simp [review,left,ne,Option.bind_map,Function.comp_def]
      by_cases h : s.reads p
      · simpa only [if_pos h] using ih
      · simp [h]
    by_cases right : s.slot = j
    · simp [review,right,Ne.symm ne,Option.bind_map,Function.comp_def]
      by_cases h : s.reads q
      · simpa only [if_pos h] using ih
      · simp [h]
    simp [review,left,right,Option.bind_map,Function.comp_def]
    simpa only [Option.map_bind,Function.comp_def] using congrArg (Option.map (s :: ·)) ih

private def attach (rows : List (List Sample)) (tail : Option Matrix) :=
  if rows.isEmpty then none else tail.map (keep rows)

private theorem joined (i p table m) :
    restrict i p (table::m) = attach (table.filterMap (review i p)) (restrict i p m) := by
  rw [restrict]
  cases table.filterMap (review i p) <;> cases restrict i p m <;> rfl

private theorem paid {rows : List (List Sample)} (ok : rows.any List.isEmpty) (tail) :
    attach rows tail = tail := by
  have ne : rows ≠ [] := by rintro rfl; contradiction
  cases tail <;> simp [attach,keep,ok,ne]

-- An already discharged row stays empty. A failed table stays failed.
private theorem later (i p rows tail) :
    (attach rows tail).bind (restrict i p) =
      attach (rows.filterMap (review i p)) (tail.bind (restrict i p)) := by
  by_cases ok : rows.any List.isEmpty
  · have remains : (rows.filterMap (review i p)).any List.isEmpty := by
      obtain ⟨r,inRows,empty⟩ := List.any_eq_true.mp ok
      obtain rfl := List.isEmpty_iff.mp empty
      exact List.any_eq_true.mpr ⟨[],List.mem_filterMap.mpr ⟨[],inRows,rfl⟩,rfl⟩
    rw [paid ok,paid remains]
  cases tail with
  | none => simp [attach]
  | some m =>
    by_cases dead : rows = []
    · subst rows; rfl
    · simp [attach,dead,keep,ok,joined]

-- Scheduling may choose either slot first. Even before solving the
-- remaining constraints, the ordered residual rows agree exactly.
theorem commute {i j : Nat} (ne : i ≠ j) (p q : Ty) (m) :
    (restrict i p m).bind (restrict j q) = (restrict j q m).bind (restrict i p) := by
  induction m with
  | nil => rfl
  | cons table m ih =>
    rw [joined,joined,later,later,ih,List.filterMap_filterMap,List.filterMap_filterMap]
    rw [funext (independent ne p q)]

#print axioms sameObservation
#print axioms restrict_empty
#print axioms work_empty
#print axioms restrict_success
#print axioms commute
#print axioms restrict_iff
#print axioms restrict_keeps
#print axioms cleared

end No.Pattern.Joint
