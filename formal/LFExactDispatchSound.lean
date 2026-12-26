import LFExactDispatch
import LFExactSearchSound

/- Every successful proposal is checked against the original matrix.
   A rejection is decisive only after an independent count proves it.
   Exact cover handles uncertified proposals and ineligible branches. -/
namespace No.LFRelative.ExactCover.Dispatch
set_option autoImplicit false

private theorem perm {xs ys : List Nat} (distinct : ys.Nodup)
    (size : xs.length = ys.length) (all : ys ⊆ xs) : xs.Perm ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs <;> first | exact .refl _ | contradiction
  | cons y ys ih =>
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (all List.mem_cons_self)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    apply List.perm_middle.trans
    refine .cons y (ih tail ?_ ?_)
    · simp at size
      simp
      omega
    · intro x hx
      apply List.mem_append.mpr
      rcases List.mem_append.mp (all (List.mem_cons_of_mem y hx)) with old|later
      · exact .inl old
      exact .inr ((List.mem_cons.mp later).resolve_left (by rintro rfl; contradiction))

variable {n fuel left : Nat} {ps : Ports} {js : List Nat} {xs : List Row}

theorem assign_ok (hit : assign n ps js = some xs) :
    Covers n (List.range (n+ps.length)) (matrix ps) xs ∧ recover xs = js := by
  simp [assign,guard,Option.bind_eq_some_iff,List.all_eq_true] at hit
  obtain ⟨rs,sel,size,full,rfl⟩ := hit
  apply packed_cover sel
  apply perm List.nodup_range (by simpa using size)
  intro i hi
  exact List.mem_flatten.mpr (full i (List.mem_range.mp hi))

private def Verdict (n : Nat) (ps : Ports) : Option (List Row) → Prop
  | some xs => Covers n (List.range (n+ps.length)) (matrix ps) xs
  | none => ¬ ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs

private theorem room (bound : inside n ps) :
    ∀ p ∈ ps, ∀ rs ∈ p, ∀ i ∈ rs, i < n := by
  simpa [inside,List.all_eq_true] using bound

variable {out : Option (List Row)}

private theorem fallback (bound : inside n ps)
    (hit : ExactCover.tryBranch n ps fuel = some (out,left)) :
    left ≤ fuel ∧ Verdict n ps out := by
  cases out <;> exact correct bound hit

private theorem validate_ok {work : Nat} {p : Match.Proposal} (bound : inside n ps)
    (hit : validate n ps work p fuel = some (out,left)) :
    left ≤ fuel ∧ Verdict n ps out := by
  cases p with
  | assignment args =>
    simp only [validate] at hit
    split at hit <;> try contradiction
    cases cert : assign n ps args with
    | none =>
      simp only [cert] at hit
      obtain ⟨le,ok⟩ := fallback bound hit
      exact ⟨Nat.le_trans le (Nat.sub_le ..),ok⟩
    | some rows =>
      simp only [cert] at hit
      cases hit
      exact ⟨Nat.sub_le ..,(assign_ok cert).1⟩
  | obstruction seen =>
    simp only [validate] at hit
    split at hit <;> try contradiction
    split at hit
    · rename_i no
      cases hit
      exact ⟨Nat.sub_le ..,obstructed_none (room bound) no⟩
    obtain ⟨le,ok⟩ := fallback bound hit
    exact ⟨Nat.le_trans le (Nat.sub_le ..),ok⟩

theorem branch_ok : Correct tryBranch := by
  intro n ps fuel out left bound hit
  suffices left ≤ fuel ∧ Verdict n ps out by
    cases out <;> exact this
  unfold tryBranch at hit
  dsimp only at hit
  split at hit <;> try contradiction
  split at hit
  · rename_i over
    cases hit
    exact ⟨Nat.sub_le ..,overfull_none (room bound) over⟩
  generalize (if Match.single ps then 0 else 6*scan ps) = charge at hit
  split at hit <;> try contradiction
  split at hit
  · obtain ⟨⟨p,k⟩,proposed,checked⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨le,ok⟩ := validate_ok bound (p:=p) (work:=scan ps) (fuel:=k) checked
    have remaining := Match.propose_le proposed
    exact ⟨by omega,ok⟩
  obtain ⟨le,ok⟩ := fallback bound hit
  exact ⟨by omega,ok⟩

variable {layout : Select.Layout} {p : Select.Pick}

theorem sound (hit : solve n layout fuel = .found p) : Select.Valid n layout p :=
  soundWith branch_ok hit

theorem absent (hit : solve n layout fuel = .absent) :
    ¬ ∃ p, Select.Valid n layout p := absentWith branch_ok hit

-- Recover the chosen read-free spelling, not just its empty footprint.
-- A missed resource, a repeated read or a missing port cannot pass.
#guard Id.run do
  let ps := [[[0],[1]], [[],[]], [[1],[0]]]
  let some rows := assign 2 ps [1,1,1] | return false
  return recover rows == [1,1,1] && (assign 2 ps [0,1,1]).isNone &&
    (assign 2 ps [0,1]).isNone && (assign 2 ps [0,2,0]).isNone &&
    (assign 3 ps [0,1,0]).isNone

-- The first branch cannot match three ports into just two addresses.
-- Continue to a branch with a multi-read row, preserving its ordinal.
#guard Id.run do
  let blocked := [[[0],[1]], [[0],[1]], [[0],[1]], [[2],[3]]]
  let other := [[[0,0],[0,1]], [[2],[3]], [[3],[2]]]
  let .absent := solve 4 [blocked] | return false
  let .found p := solve 4 [blocked,other] | return false
  return p.branch == 1 && p.choices.head? == some 1

-- Each first-port choice reads address 2. Restore its position and
-- alternative ordinal after matching, then check all original reads.
#guard Id.run do
  let mixed := [[[2,0],[1,2]],[[0]]]
  let conflict := [[[0,1],[0,2]],[[0,2],[0,3]]]
  let .found p := solve 3 [mixed] | return false
  let .absent := solve 4 [conflict] | return false
  return p.choices == [1,0] && !Match.single mixed && Match.eligible mixed &&
    (assign 3 mixed [0,0]).isNone

-- An unverified obstruction or invalid assignment must leave the branch
-- available to exact cover, with no refund of the work already spent.
#guard Id.run do
  let ps := [[[0],[1]], [[0],[1]]]
  let some (some _,first) := validate 2 ps (scan ps) (.obstruction ∅) 512 | return false
  let some (some _,second) := validate 2 ps (scan ps) (.assignment [0,0]) 512 | return false
  return first < 512 && second < 512 && (validate 2 ps (scan ps) (.assignment [0,1]) 0).isNone

#print axioms assign_ok
#print axioms branch_ok
#print axioms sound
#print axioms absent
end No.LFRelative.ExactCover.Dispatch
