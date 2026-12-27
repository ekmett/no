import LFRelativeChain
import EventProof

/- Keep the bindings in source order. Each internal node introduces
   exactly one pair of cells, and no leaf needs a trailing skip. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Usage (Flow run)
open EventProof (cells)

def joint : List Flow → Flow
  | [] => .skip
  | [u] => u
  | u::v::us =>
    let xs := u::v::us
    let mid := xs.length/2
    .seq (joint (xs.take mid)) (joint (xs.drop mid))
termination_by us => us.length
decreasing_by all_goals simp <;> omega

-- The stronger ordered law also holds when a caller supplies open slots.
theorem joint_run (us : List Flow) (r : Usage.Env) :
    run (joint us) r = us.foldlM (fun s u => run u s) r := by
  induction us using joint.induct generalizing r with
  | case1 => rw [joint]; rfl
  | case2 => simp [joint, List.foldlM_cons]
  | case3 u v us xs mid left right =>
    rw [joint,run,funext left,funext right]
    exact (List.foldlM_append (m:=Option) (f:=fun s u => run u s) (b:=r)
      (l:=xs.take mid) (l':=xs.drop mid) |>.symm).trans (by rw [List.take_append_drop])

theorem joint_iff {us : List Flow} : run (joint us) [] = some [] ↔ paid us := by
  rw [joint_run]
  induction us with
  | nil => simp [paid]
  | cons u us ih =>
    rw [List.foldlM_cons]
    cases h : run u [] with
    | none => simp [paid,h]
    | some s =>
      obtain ⟨x,used,fit⟩ := Footprint.extract h
      obtain ⟨t,ok,len⟩ := Footprint.runs used fit
      rw [h] at ok
      have eq : s = [] := Option.some.inj ok |>.trans (List.length_eq_zero_iff.mp len)
      subst s
      simpa [paid,h] using ih

theorem joint_ok {us : List Flow} (h : Footprint.Uses (joint us) Footprint.zero) :
    paid us := by
  apply joint_iff.mp
  rw [h.run_eq Footprint.Uses.skip]; rfl

theorem joint_cells (us : List Flow) :
    cells (joint us) = if us.isEmpty then 2 else (us.map cells).sum + 2 * (us.length - 1) := by
  induction us using joint.induct with
  | case1 => rw [joint]; rfl
  | case2 => simp [joint]
  | case3 u v us xs mid left right =>
    have merge := congrArg (fun ys => (ys.map cells).sum) (List.take_append_drop mid xs)
    simp only [List.map_append,List.sum_append_nat] at merge
    have many : 2 ≤ xs.length := by simp [xs]
    rw [joint,cells,left,right]
    change _ = if xs.isEmpty then 2 else (xs.map cells).sum + 2*(xs.length - 1)
    simp only [List.isEmpty_iff_length_eq_zero,List.length_take,List.length_drop]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    omega

private def room : List Flow → Nat → Bool
  | [], _ => true
  | u::us, n =>
    let used := cells u
    used ≤ n && room us (n - used)

private theorem room_iff (us : List Flow) (n : Nat) :
    room us n ↔ (us.map cells).sum ≤ n := by
  induction us generalizing n with
  | nil => simp [room]
  | cons u us ih => simp [room,ih]; omega

-- At least two cells per binding and two per join. Avoid constructing
-- the tree at all if even its smallest instance would exceed the limit.
def active (us : List Flow) : Bool :=
  let n := us.length
  n ≤ 1024 && room us (4096 - 2*(n-1))

private theorem min_cells (us : List Flow) :
    2*us.length ≤ (us.map cells).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have lower : 2 ≤ cells u := by induction u <;> simp [cells] <;> omega
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem active_iff {us : List Flow} : active us ↔ cells (joint us) ≤ 4096 := by
  have := min_cells us
  rw [joint_cells]
  cases us with
  | nil => simp [active,room]
  | cons => simp only [active,Bool.and_eq_true,decide_eq_true_eq,room_iff,
      List.isEmpty_cons,Bool.false_eq_true,if_false]; omega

-- Count edges, including the bodies of unary nodes. Even many, which
-- introduces no cell, still descends into its body during compilation.
def flowDepth : Flow → Nat
  | .seq x y | .alt x y => max (flowDepth x) (flowDepth y) + 1
  | .bind x | .many x | .erased x => flowDepth x + 1
  | _ => 0

theorem joint_depth {us : List Flow} {d n : Nat} (members : ∀ u ∈ us, flowDepth u ≤ d)
    (size : us.length ≤ 2^n) : flowDepth (joint us) ≤ d+n := by
  induction us using joint.induct generalizing n with
  | case1 => simp [joint,flowDepth]
  | case2 u => rw [joint]; exact Nat.le_trans (members u (by simp)) (Nat.le_add_right d n)
  | case3 =>
    rename_i u v us xs mid left right
    cases n with
    | zero => simp at size
    | succ n =>
      rw [joint,flowDepth]
      rw [Nat.pow_succ] at size
      change xs.length ≤ _ at size
      apply Nat.succ_le_succ
      exact Nat.max_le.mpr ⟨left (fun _ h => members _ (List.mem_of_mem_take h))
          (by rw [List.length_take]; omega),
        right (fun _ h => members _ (List.mem_of_mem_drop h)) (by rw [List.length_drop]; omega)⟩

theorem active_depth {us : List Flow} {d : Nat} (ok : active us)
    (members : ∀ u ∈ us, flowDepth u ≤ d) : flowDepth (joint us) ≤ d+10 :=
  joint_depth members (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)

#print axioms joint_run
#print axioms joint_iff
#print axioms joint_ok
#print axioms joint_cells
#print axioms active_iff
#print axioms active_depth
end No.LFRelative.Sequence
