import PublicValues

/- Select only marked positions from the displayed tuple. No hidden
   input suffix or assignment wire index belongs to this projection. -/
namespace No.PublicValues

def select (marks : List Nat) (values : Array Int) : Option Claims :=
  marks.mapM fun i => values[i]?.map (i,·)

theorem select_iff {marks : List Nat} {values : Array Int} {claims : Claims} :
    select marks values = some claims ↔
      claims.map Prod.fst = marks ∧ ∀ c ∈ claims, values[c.1]? = some c.2 := by
  unfold select
  induction marks generalizing claims with
  | nil => cases claims <;> simp
  | cons i marks ih =>
    rw [List.mapM_cons]
    cases claims with
    | nil => simp [Option.bind_eq_some_iff]
    | cons c cs =>
      simp [Option.bind_eq_some_iff,Option.map_eq_some_iff,ih]
      grind

#print axioms select_iff

-- The projection only depends on the selected tuple entries.
theorem select_congr {marks : List Nat} {left right : Array Int}
    (same : ∀ i ∈ marks, left[i]? = right[i]?) : select marks left = select marks right := by
  unfold select
  induction marks with
  | nil => rfl
  | cons i rest ih =>
    rw [List.mapM_cons,List.mapM_cons,same i List.mem_cons_self,
      ih (fun j mem => same j (List.mem_cons_of_mem _ mem))]

#print axioms select_congr
end No.PublicValues
