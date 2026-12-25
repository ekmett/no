import FreeList
import PlanText

/- The field allocator in Tape::compile. Its clock is the original
   gate index. Comparisons that have no arithmetic row start and end
   no lifetimes. The first arithmetic row can start several wires. -/
namespace No.FieldAllocation
open SlotPeak Wiring
open SlotSweep (Colors)

structure Row where
  births : List Nat
  operands : List Nat
  contact : ∀ i ∈ births, i ∈ operands

private def row (seen : Std.HashSet Nat) (g : Gate) : Row :=
  let fresh := fun i => !seen.contains i
  ⟨SlotSweep.starts fresh [] (reads g),reads g,fun _ h => (SlotSweep.first_read.mp h).1⟩

private def scan : List Gate → Std.HashSet Nat → List Row
  | [],_ => []
  | g::gs,seen => row seen g :: scan gs (seen.insertMany (reads g))

-- Keep the recurrence for reasoning and evaluate it with a bounded
-- call stack over all 16,384 legal gate positions.
private def scanTR (gs : List Gate) (seen : Std.HashSet Nat) := go gs seen #[] where
  go : List Gate → Std.HashSet Nat → Array Row → List Row
    | [],_,out => out.toList
    | g::gs,used,out =>
      go gs (used.insertMany (reads g)) (out.push (row used g))

@[csimp] private theorem scan_eq : scan = scanTR := by
  funext gs seen
  have go (xs used out) : scanTR.go xs used out = out.toList ++ scan xs used := by
    induction xs generalizing used out with
    | nil => simp [scan,scanTR.go]
    | cons g gs ih => rw [scanTR.go,scan,ih]; simp
  exact (go gs seen #[]).symm

def rows (p : Record.Plan) := scan p.gates ∅

def allocate (p : Record.Plan) :=
  FreeList.allocate Row.births Row.operands p.slots.length (rows p)

private theorem here {seen g i} :
    i ∈ (row seen g).births ↔ i ∈ reads g ∧ i ∉ seen := by
  simp [row,SlotSweep.first_read,← Bool.not_eq_true,Std.HashSet.contains_iff_mem]

private theorem placed (gs : List Gate) (seen) (i) :
    i ∈ (scan gs seen).flatMap Row.births ↔ i ∈ gs.flatMap reads ∧ i ∉ seen := by
  induction gs generalizing seen with
  | nil => simp [scan]
  | cons g gs ih =>
    simp only [scan,List.flatMap_cons,List.mem_append,here,ih,
      Std.HashSet.mem_insertMany_list,List.contains_iff]
    grind

private theorem onceOnly (gs : List Gate) (seen) : ((scan gs seen).flatMap Row.births).Nodup := by
  induction gs generalizing seen with
  | nil => exact .nil
  | cons g gs ih =>
    rw [scan,List.flatMap_cons,List.nodup_append]
    refine ⟨SlotSweep.distinct_starts ..,ih _,?_⟩
    intro i hi j hj same
    subst j
    exact (placed _ _ _).mp hj |>.2 (by simp [(here.mp hi).1])

-- Each wire starts on its earliest arithmetic read, counting only the
-- first occurrence in a row. Unused wires have no such gate.
def first (gs : List Gate) (i : Nat) := gs.findIdx fun g => (reads g).contains i

private theorem first_seen (gs seen i k) :
    (scan gs seen)[k]?.any (fun r => r.births.contains i) = true ↔
      i ∉ seen ∧ first gs i = k ∧ k < gs.length := by
  induction gs generalizing seen k with
  | nil => simp [scan]
  | cons g gs ih =>
    cases k with
    | zero =>
      by_cases hit : i ∈ reads g <;>
        simp [scan,here,first,List.findIdx_cons,hit]
    | succ k =>
      rw [scan,List.getElem?_cons_succ,ih,Std.HashSet.mem_insertMany_list,List.contains_iff]
      by_cases hit : i ∈ reads g <;> simp [first,List.findIdx_cons,hit]

theorem starts_at (p : Record.Plan) (i k) :
    (rows p)[k]?.any (fun r => r.births.contains i) = true ↔
      first p.gates i = k ∧ k < p.gates.length := by
  simpa [rows] using first_seen p.gates ∅ i k

private theorem taken (gs seen k) :
    (scan gs seen).take k = scan (gs.take k) seen := by
  induction gs generalizing seen k with
  | nil => simp [scan]
  | cons g gs ih => cases k <;> simp [scan,ih]

private theorem suffix (gs seen k) :
    ((scan gs seen).drop k).flatMap Row.operands = (gs.drop k).flatMap reads := by
  induction gs generalizing seen k with
  | nil => simp [scan]
  | cons g gs ih =>
    cases k with
    | zero => simpa [scan,row] using congrArg (reads g ++ ·) (ih (seen.insertMany (reads g)) 0)
    | succ k => simpa [scan] using ih (seen.insertMany (reads g)) k

private theorem starts_eq {fresh one : Nat → Bool} {ids prior : List Nat}
    (eq : ∀ i ∈ ids, fresh i = one i) :
    SlotSweep.starts fresh prior ids = SlotSweep.starts one prior ids := by
  induction ids generalizing prior with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨same,tail⟩ := List.forall_mem_cons.mp eq
    rw [SlotSweep.starts,SlotSweep.starts,same,ih tail]

private theorem starts_seen {gs seen k r} (ok : (scan gs seen)[k]? = some r) :
    r.births = SlotSweep.starts (fun i => !seen.contains i && first gs i == k) [] r.operands := by
  induction gs generalizing seen k with
  | nil => simp [scan] at ok
  | cons g gs ih =>
    cases k with
    | zero =>
      simp [scan] at ok
      subst r
      apply starts_eq
      intro i hi
      change i ∈ reads g at hi
      simp [first,List.findIdx_cons,hi]
    | succ k =>
      rw [scan,List.getElem?_cons_succ] at ok
      rw [ih ok]
      apply starts_eq
      intro i _
      apply Bool.eq_iff_iff.mpr
      by_cases here : i ∈ reads g <;>
        simp [← Bool.not_eq_true,Std.HashSet.contains_iff_mem,first,List.findIdx_cons,here]

-- All simultaneous arrivals are in first-operand order, exactly once.
theorem arrivals {p k r} (atRow : (rows p)[k]? = some r) :
    r.births = SlotSweep.starts (fun i => first p.gates i == k) [] r.operands := by
  simpa using starts_seen (gs:=p.gates) (seen:=∅) atRow

private theorem projected (gs seen) (k : Nat) :
    (scan gs seen)[k]?.map Row.operands = gs[k]?.map reads := by
  induction gs generalizing seen k with
  | nil => simp [scan]
  | cons g gs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih _ _

-- Final uses come from the original gate clock. Skipped comparison
-- rows advance that clock but their operand lists are empty.
theorem departures {p k r} (atRow : (rows p)[k]? = some r) :
    FreeList.closing Row.operands r ((rows p).drop (k+1)) =
      r.operands.eraseDups.filter (fun i => FreeList.lastRead reads p.gates i == some k) := by
  have link := projected p.gates ∅ k
  rw [← rows,atRow] at link
  obtain ⟨g,hit,eq⟩ := Option.map_eq_some_iff.mp link.symm
  obtain ⟨inside,gate⟩ := List.getElem?_eq_some_iff.mp hit
  have split := List.take_append_drop k p.gates
  rw [List.drop_eq_getElem_cons inside,gate] at split
  rw [FreeList.closing,rows,suffix]
  apply List.filter_congr
  intro i hi
  have used := (FreeList.once _).2 i |>.mp hi
  rw [← eq] at used
  have last := FreeList.last_here reads used (p.gates.take k) (p.gates.drop (k+1))
  rw [split,List.length_take_of_le (Nat.le_of_lt inside)] at last
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff,beq_iff_eq,last]

-- Starting on the first read and extending through the last yields
-- exactly the checked closed intervals in SlotPeak.
theorem overlap_eq (p : Record.Plan) (k) :
    liveAt Row.births Row.operands (rows p) k [] = overlap p.gates k [] := by
  funext i
  simp only [rows,overlap,liveAt,List.append_nil,taken,suffix,placed]
  simp

private theorem room {p : Record.Plan}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    ∀ i ∈ (rows p).flatMap Row.births, i < p.slots.length := by
  intro i hi
  obtain ⟨g,hg,read⟩ := List.mem_flatMap.mp ((placed ..).mp hi).1
  apply scope _ hg
  unfold reads at read
  split at read <;> first | assumption | contradiction

private theorem intervals {p : Record.Plan}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    let c := allocate p
    c.slots.size = p.slots.length ∧ c.peak ≤ p.slots.length ∧
    (∀ k, Fits c.slot c.peak (overlap p.gates k [])) ∧
    c.peak = FreeList.demand Row.births Row.operands [] (rows p) := by
  obtain ⟨size,bound,_,fit,peak⟩ := FreeList.allocated Row.births Row.operands _ (rows p)
      (onceOnly ..) (room scope) (fun _ _ => Row.contact _)
  exact ⟨size,bound,fun k => by rw [← overlap_eq]; exact fit k,peak⟩

theorem peak {source p} (parsed : TextRecord.decodePlan source = some p) :
    (allocate p).peak = FreeList.demand Row.births Row.operands [] (rows p) :=
  (intervals (TextRecord.decoded_scope parsed)).2.2.2

-- A wire used only by comparisons retains the unused sentinel.
theorem unused {source p} (parsed : TextRecord.decodePlan source = some p) (i) :
    (allocate p).slot i = (allocate p).peak ↔ first p.gates i = p.gates.length := by
  have marks := (FreeList.allocated Row.births Row.operands _ (rows p) (onceOnly ..)
    (room (TextRecord.decoded_scope parsed)) (fun _ _ => Row.contact _)).2.2.1 i
  have endOnly : first p.gates i = p.gates.length ↔ i ∉ p.gates.flatMap reads := by
    simp only [first,List.findIdx_eq_length,List.mem_flatMap,not_exists,not_and,
      ← Bool.not_eq_true,List.contains_iff]
  rw [endOnly]
  have active : i ∈ (rows p).flatMap Row.births ↔ i ∈ p.gates.flatMap reads := by
    simpa using placed p.gates ∅ i
  rw [← active]
  change (if i ∈ (rows p).flatMap Row.births then (allocate p).slot i < (allocate p).peak
    else (allocate p).slot i = (allocate p).peak) at marks
  split at marks
  · rename_i hit
    exact iff_of_false (Nat.ne_of_lt marks) (fun h => h hit)
  · exact iff_of_true marks (by assumption)

theorem checked_scope {p : Record.Plan}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    SlotSweep.check p (allocate p) = true := by
  obtain ⟨size,bound,fit,_⟩ := intervals scope
  exact check_of_fits bound size (fun k _ => fit k)

theorem checked {source p} (parsed : TextRecord.decodePlan source = some p) :
    SlotSweep.check p (allocate p) = true :=
  checked_scope (TextRecord.decoded_scope parsed)

-- Skipping a comparison-only row in the checker does not lose any
-- overlap. Every wire live there is still live at the next boundary.
private theorem all_intervals {slot peak} (gs : List Gate) (prior : List Nat)
    (fit : ∀ k, (gs[k]?.bind layout).isSome = true → Fits slot peak (overlap gs k prior)) :
    ∀ k, Fits slot peak (overlap gs k prior) := by
  induction gs generalizing prior with
  | nil => simp [Fits,overlap,liveAt]
  | cons g gs ih =>
    have tail := ih (reads g ++ prior) (fun k h => by
      rw [← overlap_cons]
      exact fit (k+1) (by simpa using h))
    intro k
    cases k with
    | succ k => rw [overlap_cons]; exact tail _
    | zero =>
      cases has : layout g with
      | some r => exact fit 0 (by simp [has])
      | none =>
        have sub (i) (h : overlap (g::gs) 0 prior i) : overlap gs 0 (reads g ++ prior) i := by
          simp [overlap,liveAt,reads,has] at h ⊢
          exact ⟨.inr h.1,h.2⟩
        exact fun i h => ⟨(tail 0 i (sub i h)).1,fun j hj => (tail 0 i (sub i h)).2 j (sub j hj)⟩

theorem minimum {source p} (parsed : TextRecord.decodePlan source = some p) :
    SlotSweep.check p (allocate p) = true ∧
      ∀ c, SlotSweep.check p c = true → (allocate p).peak ≤ c.peak := by
  refine ⟨checked parsed,?_⟩
  intro c valid
  have fit := all_intervals p.gates [] (fun _ h => SlotPeak.fits valid h)
  rw [(intervals (TextRecord.decoded_scope parsed)).2.2.2]
  apply FreeList.lower (unique := onceOnly ..)
  intro k
  rw [overlap_eq]
  exact fit k

#print axioms starts_at
#print axioms arrivals
#print axioms departures
#print axioms overlap_eq
#print axioms peak
#print axioms unused
#print axioms checked_scope
#print axioms checked
#print axioms minimum
end No.FieldAllocation
