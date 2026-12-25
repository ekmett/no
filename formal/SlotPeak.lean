import SlotSweep

/- A witness names a gate and distinct wires whose closed lifetimes
   intersect there. The lifetime endpoints depend on the interpreter.
   The lower bound is independent of its choice of colors. -/
namespace No.SlotPeak
open Wiring ResidualSweep SlotSweep

structure Witness where
  gate : Nat
  wires : List Nat

def reads (g : Gate) := if (layout g).isSome then g.reads else []

-- The first access may be a boundary load or a definition. Both
-- halves include this event. A last read and a first write require
-- simultaneous storage even when the first wire retires here.
def liveAt (start use : α → List Nat) (es : List α) (k : Nat) (prior : List Nat) (i : Nat) :=
  i ∈ (es.take (k+1)).flatMap start ++ prior ∧ i ∈ (es.drop k).flatMap use

def cover (start use : α → List Nat) (es : List α) (k : Nat) (ids : List Nat) : Bool :=
  let before := Std.HashSet.ofList ((es.take (k+1)).flatMap start)
  let after := Std.HashSet.ofList ((es.drop k).flatMap use)
  ids.Nodup && ids.all fun i => before.contains i && after.contains i

def certify (safe : Colors → Bool) (test : Witness → Bool) (c : Colors) (w : Option Witness) :=
  safe c && match w with
    | none => c.peak == 0
    | some w => w.wires.length == c.peak && test w

-- Field slots start at the earliest ring access. Comparisons have
-- no field reads and consume no slots.
abbrev overlap := liveAt reads reads

def witness (p : Record.Plan) (w : Witness) : Bool :=
  (p.gates[w.gate]?.bind layout).isSome && cover reads reads p.gates w.gate w.wires

def optimal (p : Record.Plan) := certify (SlotSweep.check p) (witness p)

private theorem extend {live : List Nat} {seen : Std.HashSet Nat} (sub : ∀ i ∈ live, i ∈ seen)
    (xs : List Nat) : ∀ i ∈ xs ++ live, i ∈ seen.insertMany xs := by
  intro i hi
  rcases List.mem_append.mp hi with first|prior
  · simp [first]
  exact Std.HashSet.mem_insertMany_of_mem (sub i prior)

-- A wire used on both sides of a cut already owns its color. Earlier
-- ring reads are also earlier occurrences for definition selection.
private theorem owner {c o slots j gs seen live}
    (ok : validate c ((timeline slots j gs seen live).map access) = some o)
    (sub : ∀ i ∈ live, i ∈ seen) :
    ∀ i ∈ live, i ∈ gs.flatMap reads → o[c.slot i]? = some (some i) := by
  induction gs generalizing seen live o with
  | nil => simp
  | cons g gs ih =>
    intro i earlier later
    rw [timeline] at ok
    rw [List.flatMap_cons,List.mem_append] at later
    cases h : layout g with
    | none =>
      rw [h] at ok
      exact ih ok (fun k hk => Std.HashSet.mem_insertMany_of_mem (sub k hk)) i earlier
        (later.resolve_left (by simp [reads,h]))
    | some r =>
      rw [h] at ok
      simp only [List.map_cons,validate,List.foldrM_cons] at ok
      obtain ⟨after,rest,act⟩ := Option.bind_eq_some_iff.mp ok
      apply (SlotSweep.forward act).2.2 i
      · cases s : Boundary.select .affine slots seen g with
        | none => simp [access,event,earlier]
        | some d =>
          have ne : d.z ≠ i := fun eq => (Boundary.selected s).2 (eq ▸ sub i earlier)
          simp [access,event,earlier,ne]
      rcases later with here|later
      · exact .inl (by simpa [reads,h] using here)
      · exact .inr (ih rest (extend sub _) i (List.mem_append_right _ earlier) later)

def Fits (slot : Nat → Nat) (peak : Nat) (demand : Nat → Prop) :=
  ∀ i, demand i → slot i < peak ∧ ∀ j, demand j → slot i = slot j → i = j

-- Current reads must fit with one another and with every previously
-- established owner, including a wire not mentioned by the current gate.
private theorem room {c x before after} (step : reserve c x after = some before)
    (size : after.size = c.peak) {demand}
    (cover : ∀ i, demand i → i ∈ x.reads ∨ after[c.slot i]? = some (some i)) :
    Fits c.slot c.peak demand := by
  have fits := (SlotSweep.forward step).2.1
  intro i hi
  rcases cover i hi with here|through
  · exact ⟨size ▸ (fits i here).1,fun j hj => (fits i here).2 _ (cover j hj)⟩
  refine ⟨size ▸ (Array.getElem?_eq_some_iff.mp through).choose,?_⟩
  intro j hj eq
  rcases cover j hj with hit|keep
  · exact ((fits j hit).2 _ (.inr through) eq.symm).symm
  rw [eq,keep] at through
  exact (Option.some.inj (Option.some.inj through)).symm

private theorem bound {c o slots j gs seen live k}
    (ok : validate c ((timeline slots j gs seen live).map access) = some o)
    (sub : ∀ i ∈ live, i ∈ seen)
    (active : (gs[k]?.bind layout).isSome = true) :
    Fits c.slot c.peak (overlap gs k live) := by
  induction gs generalizing seen live o k with
  | nil => simp at active
  | cons g gs ih =>
    rw [timeline] at ok
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.bind_some] at active
      obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp active
      rw [h] at ok
      simp only [List.map_cons,validate,List.foldrM_cons] at ok
      obtain ⟨after,rest,act⟩ := Option.bind_eq_some_iff.mp ok
      apply room act (owner_size rest)
      intro i uses
      simp only [overlap,liveAt,List.take_succ_cons,List.take_zero,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.drop_zero] at uses
      rw [show reads g = g.reads by simp [reads,h]] at uses
      rcases List.mem_append.mp uses.2 with here|later
      · exact .inl here
      exact .inr (owner rest (extend sub _) _ uses.1 later)
    | succ k =>
      rw [List.getElem?_cons_succ] at active
      cases h : layout g with
      | none =>
        rw [h] at ok
        have next := ih ok (fun k hk => Std.HashSet.mem_insertMany_of_mem (sub k hk)) active
        simpa [Fits,overlap,liveAt,reads,h] using next
      | some r =>
        rw [h] at ok
        simp only [List.map_cons,validate,List.foldrM_cons] at ok
        obtain ⟨after,rest,act⟩ := Option.bind_eq_some_iff.mp ok
        have next := ih rest (extend sub _) active
        have same : overlap (g :: gs) (k+1) live = overlap gs k (g.reads ++ live) := by
          funext i
          simp [overlap,liveAt,reads,h,or_left_comm]
        rw [same]; exact next

private theorem Fits.count {slot peak demand} {xs : List Nat} (fit : Fits slot peak demand)
    (distinct : xs.Nodup) (used : ∀ i ∈ xs, demand i) :
    xs.length ≤ peak := by
  let occupied := Std.HashSet.ofList (xs.map slot)
  have size : occupied.size = xs.length := by
    have uniq : (xs.map slot).Pairwise (fun a b => (a == b) = false) := by
      apply List.pairwise_map.mpr
      refine (List.nodup_iff_pairwise_ne.mp distinct).imp_of_mem ?_
      intro i j hi hj ne
      exact beq_eq_false_iff_ne.mpr fun eq => ne ((fit i (used i hi)).2 j (used j hj) eq)
    simp [occupied,Std.HashSet.size_ofList uniq]
  have full : (occupied.insertMany (List.range peak)).Equiv
      (Std.HashSet.ofList (List.range peak)) := by
    apply Std.HashSet.Equiv.of_forall_mem_iff
    intro k
    simp [occupied]
    intro i hi eq
    rw [← eq]
    exact (fit _ (used _ hi)).1
  rw [← size]
  calc
    _ ≤ (occupied.insertMany (List.range peak)).size := Std.HashSet.size_le_size_insertMany_list
    _ = (Std.HashSet.ofList (List.range peak)).size := full.size_eq
    _ ≤ (List.range peak).length := Std.HashSet.size_ofList_le
    _ = peak := List.length_range

-- Even a different storage policy must have room for this many
-- values if it keeps all the overlapping lifetimes in distinct slots.
theorem lowerAt {start use : α → List Nat} {es k ids slot peak}
    (active : cover start use es k ids = true)
    (fit : Fits slot peak (liveAt start use es k [])) : ids.length ≤ peak := by
  simp only [cover,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at active
  apply fit.count active.1
  intro i hi
  simpa [liveAt] using active.2 i hi

theorem least {safe test c w} (claimed : certify safe test c w = true)
    (bound : ∀ d, safe d = true → ∀ u, test u = true → u.wires.length ≤ d.peak) :
    safe c = true ∧ ∀ d, safe d = true → c.peak ≤ d.peak := by
  obtain ⟨ok,peak⟩ := Bool.and_eq_true_iff.mp claimed
  refine ⟨ok,fun d hd => ?_⟩
  cases w with
  | none => simp at peak; simp [peak]
  | some u =>
    simp only [Bool.and_eq_true,beq_iff_eq] at peak
    rw [← peak.1]
    exact bound d hd u peak.2

theorem lower {p w slot peak} (active : witness p w = true)
    (fit : Fits slot peak (overlap p.gates w.gate [])) : w.wires.length ≤ peak :=
  lowerAt (Bool.and_eq_true_iff.mp active).2 fit

theorem fits {p c k} (safe : SlotSweep.check p c = true)
    (active : (p.gates[k]?.bind layout).isSome = true) :
    Fits c.slot c.peak (overlap p.gates k []) := by
  obtain ⟨_,ok,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp safe).2
  exact bound ok (by simp) active

theorem minimum {p c w} (claimed : optimal p c w = true) :
    SlotSweep.check p c = true ∧ ∀ d, SlotSweep.check p d = true → c.peak ≤ d.peak := by
  apply least claimed
  intro d ok u active
  exact lower active (fits ok (Bool.and_eq_true_iff.mp active).1)

-- This is minimum physical adjoint storage for the fixed timeline.
-- It covers any pass, either row layout and any valid alternative.
theorem run {F : Type} [Lean.Grind.Field F] {p c w d j} {ts : List (Event × F)}
    (claim : optimal p c w = true) (other : SlotSweep.check p d = true)
    (order : ts.map Prod.fst = timeline p.slots.toArray j p.gates ∅ []) (pass : Pass F) :
    let a := physical c pass p.slots.length ts
    let b := physical d pass p.slots.length ts
    a.bias = b.bias ∧ a.data.size ≤ b.data.size := by
  obtain ⟨ok,least⟩ := minimum claim
  obtain ⟨left,x⟩ := refine_order pass ok order
  obtain ⟨right,y⟩ := refine_order pass other order
  exact ⟨x.trans y.symm,by simpa only [left,right,Array.size_replicate] using least d other⟩

#print axioms lower
#print axioms fits
#print axioms minimum
#print axioms run
end No.SlotPeak
