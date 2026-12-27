import Std

/- The chronological query trail in solver/trail.rs. A saved position
   is an absolute heap slot. Only the newest boundary determines
   whether replace records its overwritten value. -/
namespace No.QueryFork
set_option autoImplicit false

abbrev Edits (α : Type) := List (Nat × α)

variable {α : Type} {heap : List α} {log : Edits α} {i n : Nat}

private def put (h : List α) (e : Nat × α) := h.set e.1 e.2

def undo (heap : List α) (changes : Edits α) :=
  changes.reverse.foldl put heap

def visible (n : Nat) (heap : List α) (changes : Edits α) :=
  changes.reverse.foldl (fun h e => if e.1 < n then put h e else h) (heap.take n)

private theorem commute (n : Nat) (xs : Edits α) (heap : List α) :
    (xs.foldl put heap).take n = xs.foldl put (heap.take n) := by
  induction xs generalizing heap with
  | nil => rfl
  | cons e xs ih => simp only [List.foldl_cons,ih,put,List.take_set]

-- Commuting take with each consecutive write preserves the order of
-- all writes to an address. No distinctness assumption on the IDs.
theorem visible_eq (n : Nat) (heap : List α) (changes : Edits α) :
    visible n heap changes = (undo heap changes).take n := by
  unfold visible undo
  generalize changes.reverse = xs
  induction xs generalizing heap with
  | nil => rfl
  | cons e xs ih =>
    rw [List.foldl_cons,List.foldl_cons,← ih]
    simp only [put,List.take_set]
    split
    · rfl
    next outside =>
      rw [List.set_eq_of_length_le (show (heap.take n).length ≤ e.1 by simp; omega)]

private theorem length_undo (heap : List α) (changes : Edits α) :
    (undo heap changes).length = heap.length := by
  unfold undo
  generalize changes.reverse = xs
  induction xs generalizing heap <;> simp_all [put]

-- Replacing an existing slot cannot change any visible older mark.
-- New local slots can be omitted only above its retained prefix.
theorem replace {boundary start : Nat} (older : n ≤ boundary) (offset : start ≤ log.length)
    (index : i < heap.length) (new : α) :
    let edits := if i < boundary then log ++ [(i,heap[i])] else log
    visible n (heap.set i new) (edits.drop start) = visible n heap (log.drop start) := by
  intro edits
  unfold edits
  split
  · simp only [visible_eq,List.drop_append_of_le_length offset,undo,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.foldl_cons,put,List.set_set,
      List.set_getElem_self]
  next outside =>
    simp only [visible,List.take_set]
    rw [List.set_eq_of_length_le (show (heap.take n).length ≤ i by simp; omega)]

theorem append (size : n ≤ heap.length) (extra : List α) :
    visible n (heap ++ extra) log = visible n heap log := by
  simp only [visible,List.take_append_of_le_length size]


-- Four independent append-only vectors. Saved roots (pending proofs,
-- goals, delayed goals and changed) travel with the choice itself.
inductive Lane where
  | indices | returned | calls | proofs

structure View (α : Type) (A : Lane → Type) where
  heap : List α
  aux : (l : Lane) → List (A l)

structure Mark where
  heap : Nat
  edits : Nat
  aux : Lane → Nat

variable {A : Lane → Type} {v : View α A}

def Mark.save (v : View α A) (log : Edits α) : Mark :=
  ⟨v.heap.length,log.length,fun l => (v.aux l).length⟩

def Mark.Fits (m : Mark) (v : View α A) (log : Edits α) :=
  m.heap ≤ v.heap.length ∧ m.edits ≤ log.length ∧
    (∀ l, m.aux l ≤ (v.aux l).length) ∧
    ∀ e ∈ log.drop m.edits, e.1 < v.heap.length

def Mark.Before (m k : Mark) :=
  m.heap ≤ k.heap ∧ m.edits ≤ k.edits ∧ ∀ l, m.aux l ≤ k.aux l

def Mark.restore (m : Mark) (v : View α A) (log : Edits α) : View α A :=
  ⟨(undo v.heap (log.drop m.edits)).take m.heap,fun l => (v.aux l).take (m.aux l)⟩

def Mark.fork (m : Mark) (v : View α A) (log : Edits α) : View α A :=
  ⟨visible m.heap v.heap (log.drop m.edits),fun l => (v.aux l).take (m.aux l)⟩

theorem Mark.fork_eq (m : Mark) (v : View α A) (log : Edits α) :
    m.fork v log = m.restore v log := by
  simp only [fork,restore,visible_eq]

theorem Mark.saved (v : View α A) (log : Edits α) :
    (save v log).fork v log = v := by
  simp [save,fork,visible]

theorem Mark.lengths {m : Mark} (ok : m.Fits v log) :
    save (m.restore v log) (log.take m.edits) = m := by
  obtain ⟨heap,edits,aux,_⟩ := ok
  simp [save,restore,length_undo,heap,edits,aux]

-- Draining a suffix newest-first and then draining the older edits
-- has the same effect on the outer snapshot as a single direct fork.
theorem Mark.nested {m k : Mark} (le : m.Before k) (v : View α A) (log : Edits α) :
    m.fork (k.restore v log) (log.take k.edits) = m.fork v log := by
  have parts : log.drop m.edits = (log.take k.edits).drop m.edits ++ log.drop k.edits := by
    rw [List.drop_take]
    conv => rhs; rhs; rw [← show m.edits + (k.edits-m.edits) = k.edits by have := le.2.1; omega,
      ← List.drop_drop]
    rw [List.take_append_drop]
  have aux (l : Lane) : ((v.aux l).take (k.aux l)).take (m.aux l) =
      (v.aux l).take (m.aux l) := by rw [List.take_take,Nat.min_eq_left (le.2.2 l)]
  simp only [fork,restore,aux,visible_eq,parts,undo,List.reverse_append,List.foldl_append,
    commute m.heap,List.take_take,Nat.min_eq_left le.1]


-- Alignment retains the entire old view, including the original
-- shape. A live mark cannot be carried across a root replacement.
inductive Branch (α : Type) (A : Lane → Type) where
  | mark (m : Mark)
  | alignment (original : View α A)

namespace Branch

def restore : Branch α A → View α A → Edits α → View α A
  | .mark m,v,log => m.restore v log
  | .alignment original,_,_ => original

def fork : Branch α A → View α A → Edits α → View α A
  | .mark m,v,log => m.fork v log
  | .alignment original,_,_ => original

def drain : Branch α A → Edits α → Edits α
  | .mark m,log => log.take m.edits
  | .alignment _,_ => []

def Fits : Branch α A → View α A → Edits α → Prop
  | .mark m,v,log => m.Fits v log
  | .alignment _,_,_ => True

def Before : Branch α A → Branch α A → Prop
  | .mark m,.mark k => m.Before k
  | .alignment _,_ => True
  | .mark _,.alignment _ => False

theorem fork_eq (b : Branch α A) (v : View α A) (log : Edits α) :
    b.fork v log = b.restore v log := by
  cases b with
  | mark m => exact m.fork_eq v log
  | alignment => rfl

theorem nested {outer inner : Branch α A} (ok : outer.Before inner) :
    outer.fork (inner.restore v log) (inner.drain log) = outer.fork v log := by
  cases outer <;> cases inner <;> first | rfl | contradiction | exact Mark.nested ok v log

end Branch

-- The payload contains the saved agenda, flags and choice descriptor.
-- Both restore and fork pass this very payload to the continuation.
-- next is the first untried original ordinal. A grouped frame is a
-- constructor or scalar domain; clauses and evidence count separately.
structure Frame (α : Type) (A : Lane → Type) (γ : Type) where
  branch : Branch α A
  payload : γ
  next : Nat
  arity : Nat
  grouped : Bool

variable {γ β : Type} {outer : Frame α A γ} {deeper : List (Frame α A γ)}

def Frame.Open (f : Frame α A γ) := 0 < f.next ∧ f.next < f.arity

def Frame.charge (f : Frame α A γ) :=
  if f.grouped then 1 else f.arity - f.next

def Frame.pending (resume : View α A → γ → Nat → List β) (v : View α A) (f : Frame α A γ) :=
  (List.range' f.next (f.arity-f.next)).flatMap (resume v f.payload)

-- A detached cursor contains every pending ordinal once and does
-- not include the current path's earlier child.
theorem untried (f : Frame α A γ) :
    let js := List.range' f.next (f.arity-f.next)
    js.Nodup ∧ ∀ j, j ∈ js ↔ f.next ≤ j ∧ j < f.arity := by
  refine ⟨List.nodup_range',fun j => ?_⟩
  rw [List.mem_range']
  simp only [Nat.one_mul]
  exact ⟨fun ⟨_,_,_⟩ => by omega,fun _ => ⟨j-f.next,by omega,by omega⟩⟩

-- Selecting the next ordinal spends one unit. Only the grouped case
-- adds a unit back for the next saved suffix.
theorem resume_charge (valid : outer.Open) :
    let later := {outer with next := outer.next+1}
    let more := outer.next+1 < outer.arity
    outer.charge - 1 + (if outer.grouped ∧ more then 1 else 0) =
      if more then later.charge else 0 := by
  unfold Frame.Open at valid
  simp only [Frame.charge]
  cases outer.grouped <;> simp <;> split <;> omega

theorem resume_order (resume : View α A → γ → Nat → List β) (valid : outer.Open) :
    outer.pending resume v = resume v outer.payload outer.next ++
      Frame.pending resume v {outer with next := outer.next+1} := by
  have len : outer.arity-outer.next = outer.arity-(outer.next+1)+1 := by
    unfold Frame.Open at valid
    omega
  simp only [Frame.pending,len,List.range'_succ,List.flatMap_cons]

-- List head is the most recent saved frame, the first popped by DFS.
def serial (resume : View α A → γ → Nat → List β) :
    View α A → Edits α → List (Frame α A γ) → List β
  | _,_,[] => []
  | v,log,f::fs =>
    let prior := f.branch.restore v log
    f.pending resume prior ++ serial resume prior (f.branch.drain log) fs

-- Check the storage preconditions at each actual restore point. The
-- oldest mark must also be readable directly at the yield.
def StackFits : View α A → Edits α → List (Frame α A γ) → Prop
  | _,_,[] => True
  | v,log,f::fs => f.Open ∧ f.branch.Fits v log ∧
      StackFits (f.branch.restore v log) (f.branch.drain log) fs

structure Detachable (v : View α A) (log : Edits α) (outer : Frame α A γ)
    (deeper : List (Frame α A γ)) : Prop where
  directly : outer.branch.Fits v log
  stacked : StackFits v log (deeper ++ [outer])
  nested : ∀ f ∈ deeper, outer.branch.Before f.branch


private theorem pop_order (resume : View α A → γ → Nat → List β)
    (stacked : StackFits v log (deeper ++ [outer]))
    (nested : ∀ f ∈ deeper, outer.branch.Before f.branch) :
    StackFits v log deeper ∧ outer.Open ∧
      serial resume v log (deeper ++ [outer]) =
        serial resume v log deeper ++ outer.pending resume (outer.branch.fork v log) := by
  induction deeper generalizing v log with
  | nil =>
    exact ⟨trivial,stacked.1,by simp [serial,Branch.fork_eq]⟩
  | cons f fs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp nested
    obtain ⟨inner,old,eq⟩ := ih stacked.2.2 rest
    exact ⟨⟨stacked.1,stacked.2.1,inner⟩,old,by
      simp only [List.cons_append,serial,eq,Branch.nested first,List.append_assoc]⟩

-- Queue::park appends the detached suffix, then the intact current
-- job. Leave previously waiting jobs in front. The result compares
-- occurrences, so equal answers from different children still count.
theorem park (ok : Detachable v log outer deeper)
    (resume : View α A → γ → Nat → List β) (current : List β) (waiting : List (List β)) :
    let detached := outer.pending resume (outer.branch.fork v log)
    let active := current ++ serial resume v log deeper
    outer.Open ∧ StackFits v log deeper ∧
      (current ++ serial resume v log (deeper ++ [outer]) ++ waiting.flatten).Perm
        (waiting ++ [detached,active]).flatten := by
  obtain ⟨safe,valid,eq⟩ := pop_order resume ok.stacked ok.nested
  refine ⟨valid,safe,?_⟩
  simp only [eq,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [← List.append_assoc current]
  exact List.perm_append_comm.trans (List.Perm.append_left _ List.perm_append_comm)

theorem checked {ρ : Type} (ok : Detachable v log outer deeper)
    (resume : View α A → γ → Nat → List β) (current : List β) (waiting : List (List β))
    (verify : β → Option ρ) :
    let detached := outer.pending resume (outer.branch.fork v log)
    let active := current ++ serial resume v log deeper
    ((current ++ serial resume v log (deeper ++ [outer]) ++ waiting.flatten).filterMap verify).Perm
      ((waiting ++ [detached,active]).flatten.filterMap verify) :=
  (park ok resume current waiting).2.2.filterMap verify

-- Heap and pending counters record just the FIFO jobs, so include
-- the popped job separately when checking the next live limits.
structure Load where
  heap : Nat
  suspended : Nat

def cells (waiting : List Load) := (waiting.map Load.heap).sum
def pending (waiting : List Load) := (waiting.map fun w => w.suspended + 1).sum
def suspended (frames : List (Frame α A γ)) := (frames.map Frame.charge).sum

def Branch.copied : Branch α A → Nat
  | .mark m => m.heap
  | .alignment original => original.heap.length

theorem fork_size {b : Branch α A} (ok : b.Fits v log) :
    (b.fork v log).heap.length = b.copied := by
  cases b with
  | alignment => rfl
  | mark m =>
    change m.Fits v log at ok
    simp [Branch.fork,Mark.fork_eq,Mark.restore,length_undo,ok.1,Branch.copied]

theorem accounting (ok : Detachable v log outer deeper) {waiting tail : List Load} {job : Load}
    (pop : waiting ++ [⟨(outer.branch.fork v log).heap.length,outer.charge⟩,
      ⟨v.heap.length,suspended (deeper ++ [outer]) - outer.charge⟩] = job::tail) :
    suspended (deeper ++ [outer]) - outer.charge = suspended deeper ∧
      cells tail + job.heap = cells waiting + v.heap.length + outer.branch.copied ∧
      pending tail + job.suspended = pending waiting + suspended (deeper ++ [outer]) + 1 := by
  have heap := congrArg cells pop
  have count := congrArg pending pop
  simp [cells,fork_size ok.directly] at heap
  simp [pending] at count
  have split : suspended (deeper ++ [outer]) = suspended deeper + outer.charge := by
    simp [suspended]
  unfold cells pending
  omega


-- At each point in a reversed drain the heap still has its original
-- length. In the copied prefix exactly the retained writes are safe.
theorem Mark.checked {m : Mark} (ok : m.Fits v log)
    {done todo : Edits α} {e : Nat × α}
    (next : (log.drop m.edits).reverse = done ++ e::todo) :
    e.1 < (undo v.heap done.reverse).length ∧
      (e.1 < m.heap ↔ e.1 < (visible m.heap v.heap done.reverse).length) := by
  have here : e ∈ (log.drop m.edits).reverse := by rw [next]; simp
  simp only [length_undo,visible_eq,List.length_take,Nat.min_eq_left ok.1]
  exact ⟨ok.2.2.2 _ (List.mem_reverse.mp here),trivial⟩

namespace Example
private abbrev Aux := fun _ : Lane => Nat
private def live : View Nat Aux := ⟨[4,5,6],fun _ => [11,12,13]⟩
private def edits : Edits Nat := [(0,1),(0,2),(1,7),(0,3)]
private def older : Mark := ⟨1,0,fun _ => 1⟩
private def newer : Mark := ⟨2,1,fun _ => 2⟩

-- Slot zero was overwritten three times across the two marks.
-- The inner restore still sees slot one under its original index.
#guard (older.fork live edits).heap == [1]
#guard (newer.restore live edits).heap == [2,7]
#guard (older.fork (newer.restore live edits) (edits.take newer.edits)).heap == [1]
#guard (older.fork live edits).aux .indices == [11]

-- A scalar domain counts as one suspension, even when separate
-- addresses yield the very same answer.
private def frame : Frame Nat Aux Unit := ⟨.mark older,(),1,4,true⟩
#guard frame.charge == 1 && {frame with grouped := false}.charge == 3
#guard frame.pending (fun v _ _ => v.heap) (older.fork live edits) == [1,1,1]
end Example

#print axioms visible_eq
#print axioms replace
#print axioms append
#print axioms Mark.fork_eq
#print axioms Mark.saved
#print axioms Mark.lengths
#print axioms Mark.checked
#print axioms Mark.nested
#print axioms Branch.nested
#print axioms untried
#print axioms resume_charge
#print axioms resume_order
#print axioms park
#print axioms checked
#print axioms accounting
end No.QueryFork
