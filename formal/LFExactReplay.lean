import LFExactSearchSound

/- Account for the exact sequence of tasks visited before the first
   accepted replay, or through the last rejection if none passes.
   This is a proof trace. The producer never constructs it. -/
namespace No.LFRelative.ExactCover
set_option autoImplicit false

inductive Visited (n : Nat) (r : Replay) : List Task → List Task → Option (List Row) → Prop where
  | empty : Visited n r [] [] none
  | done {t ts xs} : advance n t (some r) = .done xs → Visited n r (t::ts) [t] (some xs)
  | next {t ts tasks trace out} : advance n t (some r) = .next tasks →
      Visited n r (tasks ++ ts) trace out → Visited n r (t::ts) (t::trace) out

def terminal : Task → Bool
  | .split b => b.cols.isEmpty
  | .choose .. => false

def charge (r : Replay) (trace : List Task) :=
  (trace.map price).sum + trace.countP terminal * r.cost

variable {n : Nat} {r : Replay} {ts trace : List Task} {out : Option (List Row)}

theorem charge_cons (t : Task) :
    charge r (t::trace) = price t + r.charge t + charge r trace := by
  simp only [charge,List.map_cons,List.sum_cons,List.countP_cons,Nat.add_mul]
  cases t with
  | split b =>
    simp only [terminal,Replay.charge]
    split <;> simp <;> omega
  | choose => simp [terminal,Replay.charge,Nat.add_assoc]

private theorem positive (t : Task) : 0 < price t := by
  cases t with
  | split => simp [price]; omega
  | choose b rs => cases rs <;> simp [price] <;> omega

theorem length_le_charge (r : Replay) (trace : List Task) : trace.length ≤ charge r trace := by
  induction trace with
  | nil => simp
  | cons t ts ih =>
    rw [List.length_cons,charge_cons]
    have := positive t
    omega

theorem Visited.exact (seen : Visited n r ts trace out) (steps fuel : Nat) :
    walk n steps fuel ts (some r) =
      if trace.length ≤ steps ∧ charge r trace ≤ fuel then some (out,fuel-charge r trace)
      else none := by
  induction seen generalizing steps fuel with
  | empty => simp [walk,charge]
  | done hit =>
    cases steps with
    | zero => simp [walk]
    | succ steps => simp [walk,hit,charge_cons,show charge r [] = 0 by simp [charge]]
  | @next t ts tasks trace out hit _ ih =>
    cases steps with
    | zero => simp [walk]
    | succ steps =>
      simp only [walk,Option.map_some,Option.getD_some,hit,List.length_cons,
        Nat.succ_le_succ_iff,charge_cons]
      split
      · rename_i enough
        rw [ih]
        simp only [Nat.le_sub_iff_add_le enough,Nat.sub_sub,Nat.add_comm (charge r trace)]
      · rename_i low
        rw [if_neg (by omega)]

private def Finishes (n : Nat) (r : Replay) (ts : List Task) :=
  ∃ trace out, Visited n r ts trace out

private theorem kept {t : Task} {todo : List Task}
    (step : advance n t (some r) = .next todo)
    (rest : Finishes n r (todo ++ ts)) : Finishes n r (t::ts) := by
  obtain ⟨trace,out,h⟩ := rest
  exact ⟨_,_,.next step h⟩

-- Every selected row removes at least its pivot. All pending
-- alternatives share the original board and form a finite suffix.
private theorem chooseAll {b : Board} {rs : List Row}
    (rest : Finishes n r ts)
    (each : ∀ row ∈ rs, ∀ tail, Finishes n r tail → Finishes n r (.split (b.take n row)::tail)) :
    Finishes n r (.choose b rs::ts) := by
  induction rs with
  | nil => exact kept (todo:=[]) rfl rest
  | cons row rs ih =>
    have one := each row List.mem_cons_self
    have later := ih (fun a m => each a (List.mem_cons_of_mem _ m))
    cases rs with
    | nil => exact kept (todo:=[.split (b.take n row)]) rfl (one ts rest)
    | cons x xs =>
      exact kept (todo:=[.split (b.take n row),.choose b (x::xs)]) rfl (one _ later)

private theorem smaller {b : Board} {row : Row} {k : Nat} (hp : k ∈ b.cols)
    (mem : row ∈ (candidates n k b.rows).map Prod.snd) :
    (b.take n row).cols.length < b.cols.length := by
  obtain ⟨⟨keys,row⟩,cand,rfl⟩ := List.mem_map.mp mem
  have picked : k ∈ row.cols n := by
    simp [candidates,List.mem_filterMap] at cand
    grind
  simp only [Board.take,remove_eq]
  apply Nat.lt_of_not_ge
  intro ge
  have eq := List.filter_sublist.eq_of_length_le ge
  rw [←eq] at hp
  exact (of_decide_eq_true (List.mem_filter.mp hp).2) picked

private theorem splitAll (n : Nat) (r : Replay) (b : Board) :
    ∀ ts, Finishes n r ts → Finishes n r (.split b::ts) := by
  induction size : b.cols.length using Nat.strongRecOn generalizing b with
  | ind size ih =>
    intro ts rest
    by_cases empty : b.cols = []
    · by_cases accepted : r.accept b.picked
      · exact ⟨_,_,Visited.done (xs:=b.picked) (by simp [advance,empty,accepted])⟩
      · exact kept (todo:=[]) (by simp [advance,empty,accepted]) rest
    · let k := pivot n b.cols b.rows
      let rs := (candidates n k b.rows).map Prod.snd
      refine kept (todo:=[.choose b rs]) (by simp [advance,empty,k,rs]) (chooseAll rest ?_)
      intro row mem
      have sm := smaller (pivot_mem n empty b.rows) mem
      rw [size] at sm
      exact ih _ sm _ rfl

-- No well-formedness or success hypothesis is needed. The trace is
-- finite even for an empty matrix, a dead column, or total rejection.
theorem board_billed (n : Nat) (b : Board) (r : Replay) :
    ∃ trace out, Visited n r [.split b] trace out ∧
      ∀ fuel, walk n fuel fuel [.split b] (some r) =
        if charge r trace ≤ fuel then some (out,fuel - charge r trace) else none := by
  obtain ⟨trace,out,seen⟩ := splitAll n r b [] ⟨[],none,.empty⟩
  refine ⟨trace,out,seen,fun fuel => ?_⟩
  rw [seen.exact]
  by_cases enough : charge r trace ≤ fuel
  · simp [enough,Nat.le_trans (length_le_charge r trace) enough]
  · simp [enough]

theorem replay_billed (n : Nat) (ps : Ports) (r : Replay) :
    ∃ trace out, Visited n r [.split (initial n ps)] trace out ∧
      ∀ fuel, walk n fuel fuel [.split (initial n ps)] (some r) =
        if charge r trace ≤ fuel then some (out,fuel - charge r trace) else none := by
  exact board_billed n (initial n ps) r

-- A test on recovered choices may reject arbitrarily many complete
-- covers. Any one passing tuple suffices for eventual success. The
-- returned rows need not be the particular witness of feasibility.
theorem replay_funded {ps : Ports} (cost : Nat) (accept : List Nat → Bool)
    (possible : ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs ∧
      accept (recover xs)) :
    let test : Replay := ⟨cost,fun xs => accept (recover xs)⟩
    ∃ trace xs, Visited n test [.split (initial n ps)] trace (some xs) ∧
      Covers n (List.range (n+ps.length)) (matrix ps) xs ∧ accept (recover xs) ∧
      ∀ fuel, walk n fuel fuel [.split (initial n ps)] (some test) =
        if charge test trace ≤ fuel then some (some xs,fuel - charge test trace) else none := by
  intro test
  obtain ⟨trace,out,seen,run⟩ := replay_billed n ps test
  have funded := run (charge test trace)
  rw [if_pos (Nat.le_refl _)] at funded
  obtain ⟨xs,left,hit⟩ := (replay_complete (n:=n) (ps:=ps) (charge:=cost)
    (steps:=charge test trace) (fuel:=charge test trace) accept (by rw [funded]; simp)).mpr possible
  have ok := replay_found hit
  rw [funded] at hit
  have same := (Prod.mk.inj (Option.some.inj hit)).1
  subst out
  exact ⟨trace,xs,seen,ok.1,ok.2.1,run⟩

#print axioms Visited.exact
#print axioms replay_billed
#print axioms replay_funded
end No.LFRelative.ExactCover
