import PlanTelescope

/- A marker is a unary application to a bare lexical index. Keep its
   original index, and leave every other type in the residual supply.
   The partition keeps source order and retains multiplicities. -/
namespace No.Pattern.Markers
open Index

def get (key : Nat) : Ty → Option Nat
  | .family k (.nat (.var i) .nil) => if k = key then some i else none
  | _ => none

theorem get_iff {key i : Nat} {t : Ty} :
    get key t = some i ↔ t = Ty.pred key (.var i) := by
  constructor
  · intro found
    unfold get at found
    split at found
    · split at found <;> simp_all
    · contradiction
  · rintro rfl
    simp [get]

def split (key : Nat) : List Ty → List Nat × List Ty
  | [] => ([],[])
  | t::ts =>
    let (xs,rest) := split key ts
    match get key t with
    | some i => (i::xs,rest)
    | none => (xs,t::rest)

private theorem classified (key : Nat) (supply : List Ty) :
    supply.Perm (((split key supply).1.map (fun i => Ty.pred key (.var i))) ++
      (split key supply).2) ∧
    supply.filterMap (get key) = (split key supply).1 := by
  induction supply with
  | nil => exact ⟨.refl _,rfl⟩
  | cons t ts ih =>
    cases h : get key t with
    | some i =>
      simp only [split,h,List.map_cons,List.cons_append,List.filterMap_cons,ih.2]
      exact ⟨get_iff.mp h ▸ ih.1.cons _,trivial⟩
    | none =>
      simp only [split,h,List.filterMap_cons,ih.2]
      exact ⟨(ih.1.cons _).trans List.perm_middle.symm,trivial⟩

theorem characterize (key : Nat) (supply : List Ty) :
    supply.Perm (((split key supply).1.map (fun i => Ty.pred key (.var i))) ++
      (split key supply).2) :=
  (classified key supply).1

-- At full marker arity no marker can hide in the residual supply.
-- This implication uses length alone, without a distinctness premise.
theorem orders {key : Nat} {supply other : List Ty} {xs : List Nat}
    (bound : xs.length = (split key supply).1.length) :
    supply.Perm ((xs.map (fun i => Ty.pred key (.var i))) ++ other) ↔
      (split key supply).1.Perm xs ∧ (split key supply).2.Perm other := by
  obtain ⟨shape,reads⟩ := classified key supply
  constructor
  · intro perm
    have selected := perm.filterMap (get key)
    rw [reads,List.filterMap_append] at selected
    have direct : (xs.map (fun i => Ty.pred key (.var i))).filterMap (get key) = xs := by
      simp [List.filterMap_map,Function.comp_def,get]
    rw [direct] at selected
    have none : other.filterMap (get key) = [] := by
      have len := selected.length_eq
      rw [List.length_append] at len
      apply List.length_eq_zero_iff.mp
      omega
    rw [none,List.append_nil] at selected
    refine ⟨selected,?_⟩
    have aligned := shape.trans ((selected.map (fun i => Ty.pred key (.var i))).append_right _)
    exact (List.perm_append_left_iff _).mp (aligned.symm.trans perm)
  · rintro ⟨selected,rest⟩
    exact shape.trans ((selected.map _).append rest)

#guard split 7 [Ty.pred 7 (.var 9),Ty.pred 2 (.var 9),Ty.pred 7 (.var 9),
    Ty.pred 7 (.lit 9)] = ([9,9],[Ty.pred 2 (.var 9),Ty.pred 7 (.lit 9)])

#print axioms get_iff
#print axioms characterize
#print axioms orders
end No.Pattern.Markers
