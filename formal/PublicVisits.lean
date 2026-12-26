import PublicPropagate

/- Bounds count gate visits, including unsupported gates, repeats,
   failed writes and visits to already fixed cells. They do not charge
   arithmetic on wide numbers as a constant-time operation. -/
namespace No.PublicPropagate
open Record (Plan)

theorem storage (P : Plan) : (index P).size = P.slots.length ∧
    (index P).toList.flatten.length ≤ 2 * P.gates.length :=
  GateIndex.storage P (fun g => by cases g <;> simp [triggers])

-- A blank wire can be filled only once.
private def rank (x : Option Nat) := if x.isNone then 1 else 0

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
    t ≤ todo.length + GateIndex.reserve rank dep.toList a.toList := by
  induction record with
  | done => omega
  | skip _ _ ih => rw [List.length_cons]; omega
  | overflow => rw [List.length_cons]; omega
  | @write a j rest out t i n _ fresh _ _ ih =>
    have used := GateIndex.pay rank dep.toList a.toList i (f := none) (t := some n)
      (by simpa using fresh) (by simp [rank])
    rw [Array.getElem?_toList] at used
    rw [List.length_append,Array.toList_setIfInBounds] at ih
    rw [List.length_cons]
    omega

theorem Visits.bound {P : Plan} {t : Nat} {out : Option Cells}
    (record : Visits (2^P.width) P.gates.toArray (index P) P.slots.toArray
      (List.range P.gates.length) out t) : t ≤ 3 * P.gates.length := by
  have le := charged record
  rw [List.length_range] at le
  have slots := GateIndex.reserve_le rank (index P).toList P.slots.toArray.toList 1
    (by intro f _; cases f <;> simp [rank])
  rw [Nat.mul_one] at slots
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
