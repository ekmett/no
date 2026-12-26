import PublicPropagate

/- Bounds count gate visits, including unsupported gates, repeats,
   failed writes and visits to already fixed cells. They do not charge
   arithmetic on wide numbers as a constant-time operation. -/
namespace No.PublicPropagate
open Record (Plan)

private theorem push (xs : List (List Nat)) (i j : Nat) :
    (xs.modify i (j :: ·)).flatten.length ≤ xs.flatten.length + 1 := by
  induction xs generalizing i with
  | nil => cases i <;> simp [List.modify]
  | cons x xs ih =>
    cases i with
    | zero => simp [List.modify]
    | succ i => simpa [List.modify,Nat.add_assoc] using Nat.add_le_add_left (ih i) x.length

private theorem row (a : Index) (j : Nat) (reads : List Nat) :
    let b := reads.foldl (fun a i => a.modify i (j :: ·)) a
    b.size = a.size ∧ b.toList.flatten.length ≤ a.toList.flatten.length + reads.length := by
  induction reads generalizing a with
  | nil => simp
  | cons i is ih =>
    obtain ⟨size,le⟩ := ih (a.modify i (j :: ·))
    refine ⟨size.trans Array.size_modify,Nat.le_trans le ?_⟩
    rw [Array.toList_modify,List.length_cons]
    have := push a.toList i j
    omega

private theorem rows (a : Index) (entries : List (Gate × Nat)) :
    let b := entries.foldl (fun a e =>
      (triggers e.1).foldl (fun b i => b.modify i (e.2 :: ·)) a) a
    b.size = a.size ∧ b.toList.flatten.length ≤ a.toList.flatten.length + 2 * entries.length := by
  induction entries generalizing a with
  | nil => simp
  | cons e es ih =>
    obtain ⟨size,le⟩ := row a e.2 (triggers e.1)
    obtain ⟨len,bound⟩ := ih ((triggers e.1).foldl (fun b i => b.modify i (e.2 :: ·)) a)
    refine ⟨len.trans size,Nat.le_trans bound ?_⟩
    have : (triggers e.1).length ≤ 2 := by cases e.1 <;> simp [triggers]
    rw [List.length_cons]
    omega

theorem storage (P : Plan) : (index P).size = P.slots.length ∧
    (index P).toList.flatten.length ≤ 2 * P.gates.length := by
  simpa [index] using rows (Array.replicate P.slots.length []) P.gates.zipIdx

-- Charge the entire incidence list only when a blank wire becomes
-- fixed. Repeated operands retain each copy of their gate index.
private def reserve : List (List Nat) → List (Option Nat) → Nat
  | d::ds, x::xs => (if x = none then d.length else 0) + reserve ds xs
  | _, _ => 0

private theorem reserve_le (ds : List (List Nat)) (xs : List (Option Nat)) :
    reserve ds xs ≤ ds.flatten.length := by
  induction ds generalizing xs with
  | nil => simp [reserve]
  | cons d ds ih =>
    cases xs with
    | nil => simp [reserve]
    | cons x xs =>
      simp only [reserve,List.flatten_cons,List.length_append]
      exact Nat.add_le_add (by split <;> simp) (ih _)

private theorem pay (ds : List (List Nat)) (xs : List (Option Nat)) (i n : Nat)
    (fresh : xs[i]? = some none) :
    reserve ds (xs.set i (some n)) + (ds[i]?.getD []).length = reserve ds xs := by
  induction ds generalizing i xs with
  | nil => simp [reserve]
  | cons d ds ih =>
    cases xs with
    | nil => simp at fresh
    | cons x xs =>
      cases i with
      | zero =>
        simp at fresh
        simp [reserve,fresh,Nat.add_comm]
      | succ i =>
        simp at fresh
        simp [reserve,Nat.add_assoc,ih xs i fresh]

-- Graph of the actual worklist, recording one visit per popped ID.
-- Filling a cell prepends the original list, with no deduplication.
inductive Visits (bound : Nat) (gates : Array Gate) (dep : Index) :
    Cells → List Nat → Option Cells → Nat → Prop where
  | done (a : Cells) : Visits bound gates dep a [] (some a) 0
  | skip {a : Cells} {j rest out t}
      (idle : ∀ i n, gates[j]?.bind (candidate a) = some (i,n) → a[i]? ≠ some none)
      (tail : Visits bound gates dep a rest out t) :
      Visits bound gates dep a (j::rest) out (t+1)
  | write {a : Cells} {j rest out t i n}
      (step : gates[j]?.bind (candidate a) = some (i,n))
      (fresh : a[i]? = some none) (small : n < bound)
      (tail : Visits bound gates dep (a.setIfInBounds i (some n))
        (dep[i]?.getD [] ++ rest) out t) :
      Visits bound gates dep a (j::rest) out (t+1)
  | overflow {a : Cells} {j rest i n}
      (step : gates[j]?.bind (candidate a) = some (i,n))
      (fresh : a[i]? = some none) (large : ¬n < bound) :
      Visits bound gates dep a (j::rest) none 1

theorem trace (bound : Nat) (gates : Array Gate) (dep : Index) (a : Cells) (todo : List Nat) :
    ∃ t, Visits bound gates dep a todo (run bound gates dep a todo) t := by
  induction a,todo using run.induct bound gates dep with
  | case1 a => rw [run]; exact ⟨_,.done _⟩
  | case2 a j rest idle ih =>
    obtain ⟨_,tail⟩ := ih
    rw [run,idle]
    refine ⟨_,.skip ?_ tail⟩
    intro _ _ hit
    rw [idle] at hit
    contradiction
  | case3 a j rest i n step fresh small ih =>
    obtain ⟨_,tail⟩ := ih
    rw [run,step]
    simp only [dif_pos fresh,if_pos small]
    exact ⟨_,.write step fresh small tail⟩
  | case4 a j rest i n step fresh large =>
    rw [run,step]
    simp only [dif_pos fresh,if_neg large]
    exact ⟨_,.overflow step fresh large⟩
  | case5 a j rest i n step busy ih =>
    obtain ⟨_,tail⟩ := ih
    rw [run,step]
    simp only [dif_neg busy]
    refine ⟨_,.skip ?_ tail⟩
    intro _ _ hit
    rw [step] at hit
    cases hit
    exact busy

private theorem charged {bound t : Nat} {gates : Array Gate} {dep : Index} {a : Cells}
    {todo : List Nat} {out : Option Cells} (record : Visits bound gates dep a todo out t) :
    t ≤ todo.length + reserve dep.toList a.toList := by
  induction record with
  | done => omega
  | skip _ _ ih => rw [List.length_cons]; omega
  | overflow => rw [List.length_cons]; omega
  | @write a j rest out t i n _ fresh _ _ ih =>
    have used := pay dep.toList a.toList i n (by simpa using fresh)
    rw [Array.getElem?_toList] at used
    rw [List.length_append,Array.toList_setIfInBounds] at ih
    rw [List.length_cons]
    omega

theorem Visits.bound {P : Plan} {t : Nat} {out : Option Cells}
    (record : Visits (2^P.width) P.gates.toArray (index P) P.slots.toArray
      (List.range P.gates.length) out t) : t ≤ 3 * P.gates.length := by
  have le := charged record
  rw [List.length_range] at le
  have slots := reserve_le (index P).toList P.slots.toArray.toList
  have count := (storage P).2
  omega

theorem linear (P : Plan) :
    let start := P.slots.toArray
    let todo := List.range P.gates.length
    ∃ t ≤ 3 * P.gates.length, Visits (2^P.width) P.gates.toArray (index P) start todo
      (run (2^P.width) P.gates.toArray (index P) start todo) t := by
  obtain ⟨t,record⟩ := trace (2^P.width) P.gates.toArray (index P) P.slots.toArray
    (List.range P.gates.length)
  exact ⟨t,record.bound,record⟩

#print axioms storage
#print axioms Visits.bound
#print axioms linear
end No.PublicPropagate
