import LiveSecants

/- Numerical notifications share one balance per projected root across
   the ordinary queue and the resumed queue. A dispatch can submit
   several writes in order, including repeated writes to one root. -/
namespace No.AnswerSupport.Live
open AffineView

structure Write where
  root : Nat
  old : Domain
  fresh : Domain

abbrev Credits := Nat → Nat

-- At zero credit only a structural change can notify. Offering one
-- credit identifies exactly those writes that would spend it.
def Write.free (w : Write) := (notify w.root w.old w.fresh 0).2
def Write.requests (w : Write) :=
  if (notify w.root w.old w.fresh 1).1 = 0 then [w.root] else []

def Write.send (w : Write) (base : Credits) : Credits × List Nat :=
  let outcome := notify w.root w.old w.fresh (base w.root)
  (fun i => if i = w.root then outcome.1 else base i, outcome.2)

def submit (base : Credits) : List Write → Credits × List Nat
  | [] => (base,[])
  | w::ws =>
    let sent := w.send base
    let rest := submit sent.1 ws
    (rest.1,sent.2 ++ rest.2)

-- Each position of the returned list is the wake batch for one pop.
def ledger (base : Credits) : List (List Write) → Credits × List (List Nat)
  | [] => (base,[])
  | batch::tail =>
    let sent := submit base batch
    let rest := ledger sent.1 tail
    (rest.1,sent.2 :: rest.2)

private theorem one (w : Write) (base : Credits) (i : Nat) :
    (w.send base).1 i = base i - w.requests.count i ∧
    (w.send base).2.count i = w.free.count i + min (base i) (w.requests.count i) := by
  by_cases eq : i = w.root
  · subst i
    simp [Write.send,Write.free,Write.requests,notify]
    split <;> simp_all
    split <;> simp_all
    · omega
    · split <;> simp_all <;> omega
  · simp [Write.send,Write.free,Write.requests,notify,eq]
    split <;> simp_all <;> split <;> simp_all <;> grind

private theorem submitted (base : Credits) (ws : List Write) (i : Nat) :
    (submit base ws).1 i = base i - (ws.flatMap Write.requests).count i ∧
    (submit base ws).2.count i = (ws.flatMap Write.free).count i +
      min (base i) ((ws.flatMap Write.requests).count i) := by
  induction ws generalizing base with
  | nil => simp [submit]
  | cons w ws ih =>
    obtain ⟨a,b⟩ := one w base i
    obtain ⟨c,d⟩ := ih (w.send base).1
    simp only [submit,List.flatMap_cons,List.count_append]
    omega

theorem accounted (base : Credits) (batches : List (List Write)) (i : Nat) :
    (ledger base batches).1 i = base i - (batches.flatten.flatMap Write.requests).count i ∧
    (ledger base batches).2.flatten.count i = (batches.flatten.flatMap Write.free).count i +
      min (base i) ((batches.flatten.flatMap Write.requests).count i) := by
  induction batches generalizing base with
  | nil => simp [ledger]
  | cons ws tail ih =>
    obtain ⟨a,b⟩ := submitted base ws i
    obtain ⟨c,d⟩ := ih (submit base ws).1
    simp only [ledger,List.flatten_cons,List.flatMap_append,List.count_append]
    omega

theorem ledger_append (base : Credits) (first next : List (List Write)) :
    ledger base (first ++ next) =
      let sent := ledger base first
      let later := ledger sent.1 next
      (later.1, sent.2 ++ later.2) := by
  induction first generalizing base with
  | nil => simp [ledger]
  | cons ws tail ih => simp [ledger,ih]

-- Pending bits coalesce deliveries. A rule is reached by ordinary
-- notification exactly when a root it reads has a free signal or a
-- numerical request backed by credit.
theorem charged_dispatch {base : Credits} {readers todo batches seen}
    (nd : todo.Nodup) (done : drain readers todo (ledger base batches).2 = some seen)
    (k : Nat) :
    k ∈ seen ↔ k ∈ todo ∨ ∃ i, k ∈ readers i ∧
      (i ∈ batches.flatten.flatMap Write.free ∨
       0 < base i ∧ i ∈ batches.flatten.flatMap Write.requests) := by
  have posted (i : Nat) : i ∈ (ledger base batches).2.flatten ↔
      (i ∈ batches.flatten.flatMap Write.free ∨
       0 < base i ∧ i ∈ batches.flatten.flatMap Write.requests) := by
    rw [← List.count_pos_iff,← List.count_pos_iff,← List.count_pos_iff,
      (accounted base batches i).2]
    omega
  rw [dispatched nd done]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨roots,inBatch,i,hit,read⟩
    exact ⟨i,read,(posted i).mp (List.mem_flatten.mpr ⟨roots,inBatch,hit⟩)⟩
  · rintro ⟨i,read,hit⟩
    obtain ⟨roots,inBatch,mem⟩ := List.mem_flatten.mp ((posted i).mpr hit)
    exact ⟨roots,inBatch,i,mem,read⟩

-- Read the original occurrence, then project just its address. A
-- shared balance never identifies the factors or their witness slots.
theorem original_dispatch {ports : α → List Nat} {fs : List α} {root : Nat → Nat}
    {base : Credits} {todo batches seen} (nd : todo.Nodup)
    (done : drain (Separator.Incidence.subscribers (fun t => (ports t).map root) fs)
      todo (ledger base batches).2 = some seen) (k : Nat) :
    k ∈ seen ↔ k ∈ todo ∨ ∃ t, fs[k]? = some t ∧ ∃ j ∈ ports t,
      (root j ∈ batches.flatten.flatMap Write.free ∨
       0 < base (root j) ∧ root j ∈ batches.flatten.flatMap Write.requests) := by
  rw [charged_dispatch nd done]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨i,read,hit⟩
    obtain ⟨t,found,occ⟩ := Separator.Incidence.mem_subscribers.mp read
    obtain ⟨j,port,rfl⟩ := List.mem_map.mp occ
    exact ⟨t,found,j,port,hit⟩
  · rintro ⟨t,found,j,port,hit⟩
    exact ⟨root j,Separator.Incidence.mem_subscribers.mpr
      ⟨t,found,List.mem_map_of_mem port⟩,hit⟩

private theorem published (s ps keep i) : (changed s ps keep).count i =
    if limits (ScalarBounds.atSlot s i) ≠ limits (tighten s ps keep i) then 1 else 0 := by
  have nd : (changed s ps keep).Nodup := by
    unfold changed
    apply List.Pairwise.filter
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (Separator.Incidence.distinct_nodup _)
  split
  · next h =>
    have present := List.count_pos_iff.mpr (changed_iff.mpr h)
    have := List.nodup_iff_count.mp nd i
    omega
  · next h => exact List.count_eq_zero_of_not_mem (mt changed_iff.mp h)

-- A published endpoint may wake a root whose ordinary credit ran out.
-- Resume with the exact balance, counting that extra post once per
-- changed root. A repeated or clipped-away proposal adds no extra post.
theorem resumed (base : Credits) (first next : List (List Write)) (s ps keep i) :
    let a := ledger base first
    let b := ledger a.1 next
    let ws := (first ++ next).flatten
    b.1 i = base i - (ws.flatMap Write.requests).count i ∧
    (a.2.flatten ++ changed s ps keep ++ b.2.flatten).count i =
      (ws.flatMap Write.free).count i + min (base i) ((ws.flatMap Write.requests).count i)
      + if limits (ScalarBounds.atSlot s i) ≠ limits (tighten s ps keep i) then 1 else 0 := by
  have h := accounted base (first ++ next) i
  simp only [ledger_append,List.flatten_append,List.count_append] at h
  simp only [List.flatten_append,List.count_append,published]
  omega

-- Publication can change the visible supplier table, never the address
-- of a suspended source occurrence. Post the final endpoints once and
-- resume that same stack on its remaining numerical balance.
def restart (s : ScalarBounds.Table) (js : ProductBounds.Ordered.Jobs)
    (keep : Int → Bool) : List Nat :=
  let out := ProductBounds.Ordered.selective (ScalarBounds.atSlot s) js js.keys.mergeSort
  changed s out.toList keep

theorem resumed_dispatch {ports : α → List Nat} {fs : List α} {root : Nat → Nat}
    {base : Credits} {first next seen s js keep}
    (done : drain (Separator.Incidence.subscribers (fun t => (ports t).map root) fs)
      (wake (Separator.Incidence.subscribers (fun t => (ports t).map root) fs) []
        (restart s js keep)) (ledger (ledger base first).1 next).2 = some seen)
    (k : Nat) :
    let out := ProductBounds.Ordered.run (ScalarBounds.atSlot s) js (ProductBounds.Ordered.plan js)
    k ∈ seen ↔ ∃ t, fs[k]? = some t ∧ ∃ j ∈ ports t,
      (limits (ScalarBounds.atSlot s (root j)) ≠ limits (tighten s out.toList keep (root j)) ∨
       root j ∈ next.flatten.flatMap Write.free ∨
       (first.flatten.flatMap Write.requests).count (root j) < base (root j) ∧
         root j ∈ next.flatten.flatMap Write.requests) := by
  let readers := Separator.Incidence.subscribers (fun t => (ports t).map root) fs
  obtain ⟨nd,posted⟩ := scheduled (todo:=[]) .nil readers (restart s js keep)
  have roots : js.keys.mergeSort.Nodup :=
    (List.mergeSort_perm ..).symm.nodup Std.HashMap.nodup_keys
  have same : restart s js keep = changed s
      (ProductBounds.Ordered.run (ScalarBounds.atSlot s) js (ProductBounds.Ordered.plan js)).toList
      keep := by
    rw [restart,ProductBounds.Ordered.selective_eq _ _ roots]
    rfl
  rw [original_dispatch nd done,posted,same]
  simp only [readers,List.not_mem_nil,false_or,changed_iff,
    Separator.Incidence.mem_subscribers,List.mem_map,(accounted base first _).1]
  grind

#print axioms resumed_dispatch

-- Two numerical posts spend two units even if one pending rule
-- observes both. A third tightening is silent. The first finite
-- upper endpoint still wakes the rule, without restoring any credit.
#guard
  let d := fun x : Int => Domain.mk (some x) none []
  let endPoint := Domain.mk (some 4) (some 8) []
  let a := ledger (fun _ => 2)
    [[⟨1,d 1,d 2⟩,⟨1,d 2,d 3⟩,⟨1,d 3,d 4⟩],[⟨1,d 4,endPoint⟩],[]]
  let b := ledger a.1 [[⟨1,endPoint,⟨some 4,some 6,[]⟩⟩,⟨2,d 1,d 2⟩]]
  a.2 == [[1,1],[1],[]] && b.2 == [[2]] && b.1 1 == 0 && b.1 2 == 1 &&
    drain (Separator.Incidence.subscribers id [[1,1]]) [0] a.2 == some [0,0,0]

#print axioms accounted
#print axioms charged_dispatch
#print axioms original_dispatch
#print axioms resumed
end No.AnswerSupport.Live
