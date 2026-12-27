import ChoiceWalkCost

/- Reserve a full walk for every digit of every row. Sorting can
   save work by solving later rows, but this bound does not depend
   on which seeds succeed or on the order among equal widths. -/
namespace No.ChoiceRelation.Propagation
set_option autoImplicit false

variable {ns : List Nat} {ts : List Observation} {g : Graph ns ts}

private theorem carry {P : List Nat → Prop} {α : Type} {fuel left a b : Nat}
    {res : Except (Stop P) (α × Nat)}
    (spent : fuel ≤ left + a) (rest : Paid left b res) :
    Paid fuel (a+b) res := by
  cases res with
  | ok => simp only [Paid] at rest ⊢; omega
  | error stop => cases stop <;> simp only [Paid] at rest ⊢ <;> omega

-- One rejected seed passes its actual remaining fuel to the tail.
private theorem component_paid (ok : GraphOK g)
    {done : Picks} {row fuel n : Nat} (atRow : ns[row]? = some n) {xs : List Nat}
    (small : ∀ j ∈ xs, j < n)
    (cover : ∀ js, Valid ns ts js → ∃ j ∈ xs, js[row]? = some j)
    (room : xs.length * seedCost g ≤ fuel) :
    Paid fuel (xs.length * seedCost g) (component g done row fuel xs cover) := by
  induction xs generalizing fuel with
  | nil => rw [component]; simp [Paid]
  | cons j xs ih =>
    let valid : ∀ js, Valid ns ts js ∧ js[row]? = some j → Valid ns ts js := fun _ h => h.1
    let x : Fact (fun js => Valid ns ts js ∧ js[row]? = some j) := ⟨row,j,fun _ h => h.2⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm] at room ⊢
    have result := walk_paid (fuel:=fuel) (n:=n) ok valid x atRow (small j List.mem_cons_self)
      (by omega)
    rw [component]
    cases run : walk g valid ∅ [.assign x] fuel with
    | error stop =>
      rw [run] at result
      cases stop with
      | exhausted | failed => exact False.elim result
      | conflict left no =>
        change fuel ≤ left + seedCost g at result
        apply carry result
        exact ih (fun k h => small k (List.mem_cons_of_mem _ h)) _ (by omega)
    | ok p =>
      obtain ⟨seen,left⟩ := p
      rw [run] at result
      change fuel ≤ left + seedCost g at result
      change fuel ≤ left + (seedCost g + xs.length * seedCost g)
      omega

private theorem fold_paid {α : Type} (width : α → Nat) (unit : Nat)
    (step : Picks × Nat → α → Except (Stop (Valid ns ts)) (Picks × Nat))
    (pay : ∀ d f x, width x * unit ≤ f → Paid f (width x * unit) (step (d,f) x))
    (roots : List α) {done : Picks} {fuel : Nat}
    (room : (roots.map width).sum * unit ≤ fuel) :
    Paid fuel ((roots.map width).sum * unit) (roots.foldlM step (done,fuel)) := by
  induction roots generalizing done fuel with
  | nil => change fuel ≤ fuel + _; exact Nat.le_add_right ..
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_mul] at room ⊢
    have first := pay done fuel x (by omega)
    rw [List.foldlM_cons]
    cases hit : step (done,fuel) x with
    | error stop =>
      rw [hit] at first
      cases stop with
      | exhausted | failed => exact False.elim first
      | conflict left no =>
        change fuel ≤ left + width x * unit at first
        change fuel ≤ left + _
        omega
    | ok state =>
      obtain ⟨next,left⟩ := state
      rw [hit] at first
      change fuel ≤ left + width x * unit at first
      exact carry first (ih (done:=next) (by omega))

private theorem total {xs ys : List Nat} (same : xs.Perm ys) : xs.sum = ys.sum := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem search_paid (ok : GraphOK g) (fuel : Nat) (room : ns.sum * seedCost g ≤ fuel) :
    Paid fuel (ns.sum * seedCost g) (search g fuel) := by
  let width := fun x : {p // p ∈ ns.zipIdx} => x.val.1
  let roots := ns.zipIdx.attach.mergeSort (fun x y => x.val.1 ≤ y.val.1)
  have sum : (roots.map width).sum = ns.sum := by
    rw [total ((List.mergeSort_perm ..).map width)]
    simp only [width,List.attach_map_val (f:=Prod.fst),List.zipIdx_map_fst]
  rw [←sum] at room ⊢
  unfold search
  refine fold_paid width (seedCost g) _ ?_ roots room
  intro d f x paid
  have slot := List.mem_zipIdx_iff_getElem?.mp x.property
  dsimp only
  split
  · simp [Paid]
  · simpa only [List.length_range,width] using
      component_paid (done:=d) (fuel:=f) ok slot (xs:=List.range x.val.1)
        (fun _ h => List.mem_range.mp h) (fun _ h => options h.1 slot)
        (by simpa only [List.length_range] using paid)

#print axioms search_paid
end No.ChoiceRelation.Propagation
