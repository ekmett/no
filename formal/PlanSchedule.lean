import ExactSweep
import PlanLayout

/- The decoder and the opening scan guarantee a logical schedule
   before any allocation. A generated input is always defined strictly
   earlier, including when its use is a declaration-order publication. -/
namespace No.ExactSweep
open AffineTape Record Boundary

-- A definition's result is available to the gate observer immediately
-- after the write. Only the two operands must already be resident.
def Event.inputs : Event → List Nat
  | .define d => [d.x,d.y]
  | .test g => g.reads
  | .emit i => [i]

private def Prepared : List Event → Prop
  | [] => True
  | e :: es => (∀ i ∈ e.inputs, i ∉ (e :: es).flatMap Event.writes) ∧ Prepared es

private theorem Prepared.read {before tail : List Event} {e : Event}
    (ok : Prepared (before ++ e :: tail)) :
    ∀ i ∈ e.inputs, i ∉ (e :: tail).flatMap Event.writes := by
  induction before with
  | nil => exact ok.1
  | cons _ _ ih => exact ih ok.2

private theorem publish {es : List Event} (safe : Prepared es) (xs : List Nat)
    (available : ∀ i ∈ xs, i ∉ es.flatMap Event.writes) :
    (xs.map Event.emit ++ es).flatMap Event.writes = es.flatMap Event.writes ∧
      Prepared (xs.map Event.emit ++ es) := by
  induction xs with
  | nil => exact ⟨rfl,safe⟩
  | cons i xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp available
    obtain ⟨writes,ok⟩ := ih rest
    exact ⟨writes,by
      refine ⟨?_,ok⟩
      simpa [Event.inputs,Event.writes,Event.definition] using
        (show i ∉ (xs.map Event.emit ++ es).flatMap Event.writes by rwa [writes])⟩

-- The seen set records every gate operand, including comparisons. Thus
-- no input of the current gate can be a destination later in the scan.
private theorem unused {gs slots} {seen : Blocked} {g : Gate} {i : Nat} (hit : i ∈ g.reads) :
    i ∉ (scan .opening slots gs (seen.insertMany g.reads)).map Def.z := by
  intro mem
  obtain ⟨_,inside,rfl⟩ := List.mem_map.mp mem
  exact fresh inside (by simp [hit])

private theorem schedule_ok (slots gs seen waiting pending acc)
    (blockedLater : ∀ d ∈ scan .opening slots gs seen, d.z ∈ waiting) :
    let rows := collectGates .opening slots (fun g d => some (g,d)) gs seen
    ∃ es, schedule rows waiting pending acc = acc.toList ++ es ∧
      es.flatMap Event.writes = (scan .opening slots gs seen).map Def.z ∧ Prepared es := by
  induction gs generalizing seen waiting pending acc with
  | nil =>
    obtain ⟨writes,ok⟩ := publish (es:=[]) trivial pending (by simp)
    simp only [List.append_nil] at writes ok
    exact ⟨_,rfl,writes,ok⟩
  | cons g gs ih =>
    let next := seen.insertMany g.reads
    let later := scan .opening slots gs next
    have release (w : Blocked) (e : Event) (mem : ∀ d ∈ later, d.z ∈ w)
        (inputs : ∀ i ∈ e.inputs, i ∉ e.writes ++ later.map Def.z) :
        let free := fun i => !(w.contains i)
        let out := (pending.takeWhile free).map Event.emit
        let rows := collectGates .opening slots (fun g d => some (g,d)) gs next
        ∃ es, schedule rows w (pending.dropWhile free) (acc.push e ++ out.toArray) =
          acc.toList ++ es ∧ es.flatMap Event.writes = e.writes ++ later.map Def.z ∧
          Prepared es := by
      intro free out rows
      obtain ⟨es,eq,writes,ok⟩ := ih next w (pending.dropWhile free)
        (acc.push e ++ out.toArray) mem
      have available (i) (hit : i ∈ pending.takeWhile free) : i ∉ es.flatMap Event.writes := by
        rw [writes]
        intro future
        obtain ⟨d,inside,rfl⟩ := List.mem_map.mp future
        have := List.all_eq_true.mp (List.all_takeWhile (p:=free)) _ hit
        simp [free,Std.HashSet.mem_iff_contains.mp (mem d inside)] at this
      obtain ⟨same,valid⟩ := publish ok _ available
      refine ⟨e :: (out ++ es),?_,?_,?_,valid⟩
      · rw [eq]
        simp
      · exact congrArg (e.writes ++ ·) (same.trans writes)
      · rw [List.flatMap_cons,show (out ++ es).flatMap Event.writes = _ from same.trans writes]
        exact inputs
    dsimp only
    rw [collectGates,scan,collectGates]
    rw [scan,collectGates] at blockedLater
    cases cut : select .opening slots seen g with
    | none =>
      rw [cut] at blockedLater
      exact release waiting (.test g) blockedLater (fun i hit => unused (g:=g) hit)
    | some d =>
      rw [cut] at blockedLater
      have read : d.x ∈ g.reads ∧ d.y ∈ g.reads ∧ d.z ∈ g.reads := by
        rw [← (selected cut).1]
        cases op : d.op <;> simp [Def.gate,op,Gate.reads]
      have distinct : d.x ≠ d.z ∧ d.y ≠ d.z := by
        simp [select,guard,Option.bind_eq_some_iff] at cut
        exact cut.2.2.2
      have keep : ∀ a ∈ later, a.z ∈ waiting.erase d.z := by
        intro a ma
        have ne : d.z ≠ a.z := fun eq => unused (slots:=slots) (seen:=seen) (gs:=gs) read.2.2
          (List.mem_map.mpr ⟨_,ma,eq.symm⟩)
        simp [ne,blockedLater a (List.mem_cons_of_mem _ ma)]
      apply release _ (.define d) keep
      intro i hit
      simp [Event.inputs] at hit
      rcases hit with rfl|rfl
      · exact fun bad => (List.mem_cons.mp bad).elim distinct.1 (unused (g:=g) read.1)
      · exact fun bad => (List.mem_cons.mp bad).elim distinct.2 (unused (g:=g) read.2.1)

theorem scheduled_inputs (p : Plan) :
    ∀ (before : List Event) (e : Event) (after : List Event),
      events p = before ++ e :: after → ∀ i ∈ e.inputs,
        i ∈ (definitions .opening p).map Def.z → i ∈ before.flatMap Event.writes := by
  obtain ⟨es,eq,writes,ok⟩ := schedule_ok p.slots.toArray p.gates ∅ (blocked p)
    (List.range p.slots.length) #[] (fun d mem => by
      apply Std.HashSet.mem_ofList.mpr
      exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨d,mem,rfl⟩))
  change events p = es at eq
  intro before e after split i input hidden
  have order : es = before ++ e :: after := eq.symm.trans split
  rw [order] at writes ok
  change i ∈ (scan .opening p.slots.toArray p.gates ∅).map Def.z at hidden
  rw [← writes,List.flatMap_append,List.mem_append] at hidden
  exact hidden.resolve_right (ok.read i input)

theorem scheduled {source p} (parsed : TextRecord.decodePlan source = some p) :
    (∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) ∧
    ∀ (before : List Event) (e : Event) (after : List Event),
      events p = before ++ e :: after → ∀ i ∈ e.inputs,
        i ∈ (definitions .opening p).map Def.z → i ∈ before.flatMap Event.writes :=
  ⟨TextRecord.decoded_scope parsed,scheduled_inputs p⟩

#print axioms scheduled_inputs
#print axioms scheduled
end No.ExactSweep
