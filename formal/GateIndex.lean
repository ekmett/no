import Record

/- The same reverse index supports public assignment and honest
   width propagation. A repeated operand contributes one entry for
   each occurrence, even when the gate positions coincide. -/
namespace No.GateIndex
open Record (Plan)

abbrev Index := Array (List Nat)

@[inline] def build (triggers : Gate → List Nat) (p : Plan) : Index :=
  p.gates.zipIdx.foldl (fun entries pair =>
    (triggers pair.1).foldl (fun a i => a.modify i (pair.2 :: ·)) entries)
    (Array.replicate p.slots.length [])

variable {triggers : Gate → List Nat} {arity : Nat}

private theorem insert {i j : Nat} (a : Index) (inside : i < a.size) (reads : List Nat) :
    let b := reads.foldl (fun a k => a.modify k (j :: ·)) a
    i < b.size ∧ ∀ t, t ∈ a[i]?.getD [] ∨ (t = j ∧ i ∈ reads) → t ∈ b[i]?.getD [] := by
  induction reads generalizing a with
  | nil => simp [inside]
  | cons k ks ih =>
    obtain ⟨len,more⟩ := ih (a.modify k (j :: ·)) (by simpa using inside)
    refine ⟨len, fun t hit => more t ?_⟩
    rw [Array.getElem?_modify]
    by_cases eq : k = i
    · subst k
      simp only [if_true,Array.getElem?_eq_getElem inside,Option.map_some,Option.getD_some,
        List.mem_cons] at *
      grind
    · simp only [if_neg eq,List.mem_cons] at *
      grind

private theorem collect {i j : Nat} {g : Gate} (a : Index) (inside : i < a.size)
    (entries : List (Gate × Nat))
    (hit : j ∈ a[i]?.getD [] ∨ ((g,j) ∈ entries ∧ i ∈ triggers g)) :
    j ∈ (entries.foldl (fun a e =>
      (triggers e.1).foldl (fun b k => b.modify k (e.2 :: ·)) a) a)[i]?.getD [] := by
  induction entries generalizing a with
  | nil => simpa using hit
  | cons e es ih =>
    obtain ⟨len,more⟩ := insert (j := e.2) a inside (triggers e.1)
    apply ih _ len
    rcases hit with h | ⟨h,read⟩
    · exact .inl (more j (.inl h))
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (more j (.inr ⟨rfl,read⟩))
    · exact .inr ⟨h,read⟩

theorem indexed {P : Plan} {i j : Nat} {g : Gate}
    (gate : P.gates[j]? = some g) (inside : i < P.slots.length)
    (trigger : i ∈ triggers g) : j ∈ (build triggers P)[i]?.getD [] :=
  collect (triggers := triggers) (g := g) _ (by simpa using inside) _
    (.inr ⟨List.mem_zipIdx_iff_getElem?.mpr gate,trigger⟩)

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

private theorem rows (limit : ∀ g, (triggers g).length ≤ arity)
    (a : Index) (entries : List (Gate × Nat)) :
    let b := entries.foldl (fun a e =>
      (triggers e.1).foldl (fun b i => b.modify i (e.2 :: ·)) a) a
    b.size = a.size ∧ b.toList.flatten.length ≤ a.toList.flatten.length + arity * entries.length := by
  induction entries generalizing a with
  | nil => simp
  | cons e es ih =>
    obtain ⟨size,le⟩ := row a e.2 (triggers e.1)
    obtain ⟨len,bound⟩ := ih ((triggers e.1).foldl (fun b i => b.modify i (e.2 :: ·)) a)
    refine ⟨len.trans size,Nat.le_trans bound ?_⟩
    have := limit e.1
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem storage (P : Plan) (limit : ∀ g, (triggers g).length ≤ arity) :
    (build triggers P).size = P.slots.length ∧
    (build triggers P).toList.flatten.length ≤ arity * P.gates.length := by
  simpa [build] using rows limit (Array.replicate P.slots.length []) P.gates.zipIdx

-- Each strict rank decrease can pay for waking the entire incidence
-- list of that wire. The measure is used only in proofs.
variable {α : Type} (rank : α → Nat)

def reserve : List (List Nat) → List α → Nat
  | d::ds, f::fs => d.length * rank f + reserve ds fs
  | _, _ => 0

theorem reserve_le (ds : List (List Nat)) (fs : List α) (w : Nat)
    (small : ∀ f ∈ fs, rank f ≤ w) :
    reserve rank ds fs ≤ ds.flatten.length * w := by
  induction ds generalizing fs with
  | nil => simp [reserve]
  | cons d ds ih =>
    cases fs with
    | nil => simp [reserve]
    | cons f fs =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp small
      rw [reserve,List.flatten_cons,List.length_append,Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ head) (ih _ tail)

theorem pay (ds : List (List Nat)) (fs : List α) (i : Nat) {f t : α}
    (atWire : fs[i]? = some f) (less : rank t < rank f) :
    reserve rank ds (fs.set i t) + (ds[i]?.getD []).length ≤ reserve rank ds fs := by
  induction ds generalizing i fs with
  | nil => simp [reserve]
  | cons d ds ih =>
    cases fs with
    | nil => simp at atWire
    | cons x xs =>
      cases i with
      | zero =>
        simp at atWire
        have h := Nat.mul_le_mul_left d.length less
        rw [Nat.mul_succ] at h
        simp [reserve,atWire]
        omega
      | succ i =>
        simp at atWire
        simp [reserve,Nat.add_assoc,ih xs i atWire]

#print axioms reserve_le
#print axioms pay
#print axioms indexed
#print axioms storage
end No.GateIndex
