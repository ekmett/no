import SharedCalc

/- Recover each source variable by its original ordinal. A direct
   occurrence may share a value with a hidden input, but it does not
   change the position or sort of any computed output. -/
namespace No.SharedCalc
open SignedText

-- Build an inverse index once. The suffix can omit direct inputs or
-- supply a variable also used in the visible prefix. Filling from the
-- right gives the first occurrence even for a list with duplicates.
private def place (entry : Nat × Nat) (ranks : Array Nat) :=
  ranks.setIfInBounds entry.1 entry.2

private def inverse (count : Nat) (names : List Nat) :=
  names.zipIdx.foldr place (Array.replicate count names.length)

private theorem inverse_at {i count} (within : i < count) (names : List Nat) :
    (inverse count names)[i]? = some (names.idxOf i) := by
  have size (xs : List (Nat × Nat)) (n) :
      (xs.foldr place (Array.replicate count n)).size = count := by
    induction xs <;> simp_all [place]
  suffices aux : ∀ start, ((names.zipIdx start).foldr place
      (Array.replicate count (start + names.length)))[i]? = some (start + names.idxOf i) by
    simpa [inverse] using aux 0
  induction names with
  | nil => intro start; simp [within]
  | cons x xs ih =>
    intro start
    rw [List.zipIdx_cons,List.foldr_cons,place]
    by_cases same : x = i
    · subst x
      rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [size]; exact within)]
      simp
    · rw [Array.getElem?_setIfInBounds_ne same,List.idxOf_cons,beq_eq_false_iff_ne.mpr same]
      simpa [Nat.add_assoc,Nat.add_comm 1] using ih (start+1)

def positioned (d : Application) (names : List Nat) (count : Nat) (vs : Array Int) :
    (Nat → Bool) × Array Int :=
  let ranks := inverse count names
  let hidden := d.hidden vs
  (fun i => d.native vs (d.arity + ranks[i]?.getD names.length),
    ranks.map fun j => hidden[j]?.getD 0)

def sourceInputs (d : Application) (xs : Array Calc) (count : Nat) (vs : Array Int) :=
  positioned d (Application.ordinals count xs) count vs

abbrev sourceKinds (d xs count vs) := (sourceInputs d xs count vs).1
abbrev sourceValues (d xs count vs) := (sourceInputs d xs count vs).2

def demand (d : Application) (vs : Array Int) (i : Nat) (v : Scalar) : Bool :=
  decide ((d.shown vs)[i]? = some v.1 ∧ (d.family.sorts[i]? = some true → v.2 = true))

private theorem named {xs : List Nat} {i} (mem : i ∈ xs) :
    xs[xs.idxOf i]? = some i := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    by_cases same : j = i
    · subst j; simp
    · rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr same]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))

-- Position each free operand by its first source occurrence. The
-- inverse map is shared with the physical register initialization.
theorem positioned_at {i count} (within : i < count) (d names vs) :
    let (kinds,values) := positioned d names count vs
    let j := names.idxOf i
    (values[i]?.getD 0,kinds i) =
      ((d.hidden vs)[j]?.getD 0,d.native vs (d.arity+j)) := by
  simp [positioned,inverse_at within]

-- No completeness assumption on the proposed record. If its hidden
-- suffix is short, both executions use the same missing-value default.
private theorem input_at {i count} (within : i < count) (d xs vs) :
    let j := (Application.ordinals count xs).idxOf i
    ((sourceValues d xs count vs)[i]?.getD 0,sourceKinds d xs count vs i) =
      (vs[d.arity+j]?.getD 0,d.native vs (d.arity+j)) := by
  refine (positioned_at within d (Application.ordinals count xs) vs).trans ?_
  simp only [Application.hidden,Array.getElem?_extract]
  split
  · rfl
  next missing =>
    rw [Array.getElem?_eq_none (by omega)]

private theorem remapped {t u : Calc} {slots : Array Nat}
    {a b : Array Int} {f g : Nat → Bool} (ok : t.remap slots = some u)
    (agree : ∀ i ∈ t.variables, ∀ j, slots[i]? = some j →
      (a[i]?.getD 0,f i) = (b[j]?.getD 0,g j)) :
    t.run f a = u.run g b := by
  induction t generalizing u with
  | var i =>
    simp [Calc.remap,Option.bind_eq_some_iff] at ok
    obtain ⟨j,hit,rfl⟩ := ok
    exact congrArg some (agree i List.mem_cons_self j hit)
  | lit => cases ok; rfl
  | widen _ ih =>
    obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [Calc.run,Calc.run,ih hit agree]
  | bin _ _ _ _ l r =>
    obtain ⟨_,left,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,right,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [Calc.variables,List.forall_mem_append] at agree
    rw [Calc.run,Calc.run,l left agree.1,r right agree.2]

private theorem zip_at {xs : List Calc} {ys : List Bool} {x y} {i : Nat} :
    (xs.zip ys)[i]? = some (x,y) ↔ xs[i]? = some x ∧ ys[i]? = some y := by
  induction xs generalizing ys i with
  | nil => simp
  | cons a xs ih => cases ys <;> cases i <;> simp [ih]

private theorem original_iff {xs : List Calc} {ys : List Bool} {i n t} :
    (i,n,t) ∈ Application.originals (xs.zip ys) ↔
      xs[i]? = some t ∧ ys[i]? = some n ∧ Application.computedField t = true := by
  rw [Application.originals,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨x,y⟩,j⟩,mem,hit⟩
    dsimp only at hit
    split at hit
    next comp =>
      cases hit
      obtain ⟨field,sort⟩ := zip_at.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)
      exact ⟨field,sort,comp⟩
    · contradiction
  · rintro ⟨field,sort,comp⟩
    exact ⟨((t,n),i),List.mk_mem_zipIdx_iff_getElem?.mpr (zip_at.mpr ⟨field,sort⟩),by simp [comp]⟩

private theorem reference_rows {d : Application} {xs : Array Calc} (width : xs.size = d.arity)
    (f a vs) :
    reference xs.toList f a (demand d vs) = true ↔
      ∀ row ∈ Application.originals (xs.toList.zip d.family.sorts.toList),
        (row.2.2.run f a).any (demand d vs row.1) = true := by
  rw [reference,List.all_eq_true]
  constructor
  · rintro check ⟨i,n,t⟩ mem
    obtain ⟨field,_,comp⟩ := original_iff.mp mem
    simpa only [comp,Bool.not_true,Bool.false_or] using
      check (t,i) (List.mk_mem_zipIdx_iff_getElem?.mpr field)
  · rintro check ⟨t,i⟩ hit
    have field := List.mk_mem_zipIdx_iff_getElem?.mp hit
    have enough : i < d.family.sorts.toList.length := by
      simpa [width,Application.arity] using (List.getElem?_eq_some_iff.mp field).choose
    cases comp : Application.computedField t with
    | false => simp [comp]
    | true =>
      have mem := original_iff.mpr ⟨field,List.getElem?_eq_getElem enough,comp⟩
      simpa only [comp,Bool.not_true,Bool.false_or] using check _ mem

private theorem map_all {α β : Type} {xs : List α} {ys : List β}
    {f : α → Option β} {P : α → Prop} {Q : β → Prop} (ok : xs.mapM f = some ys)
    (same : ∀ x ∈ xs, ∀ y, f x = some y → (P x ↔ Q y)) :
    (∀ x ∈ xs, P x) ↔ ∀ y ∈ ys, Q y := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨y,hit,tail,more,rfl⟩ := ok
    obtain ⟨start,rest⟩ := List.forall_mem_cons.mp same
    rw [List.forall_mem_cons,List.forall_mem_cons,start y hit,ih more rest]

private theorem run_eq {d : Application} {xs : Array Calc} {count} {slots : Array Nat}
    (support : ∀ t ∈ xs, t.supported count)
    (placeAt : ∀ j i, (Application.ordinals count xs)[j]? = some i →
      slots[i]? = some (d.arity + j))
    {t u : Calc} (field : t ∈ xs) (comp : Application.computedField t)
    (mapped : t.remap slots = some u) (vs : Array Int) :
    t.run (sourceKinds d xs count vs) (sourceValues d xs count vs) = u.run (d.native vs) vs := by
  apply remapped mapped
  intro i used j slot
  have use : i ∈ t.computedVars := by
    cases eq : t.inner <;> simp [Calc.computedVars,Application.computedField,eq] at comp ⊢
    exact used
  have inside := (support _ field).2 _ use
  have marked : i ∈ Application.ordinals count xs := by
    rw [Application.ordinals,QueryRows.resolve_eq count xs support]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr inside,
      List.contains_iff.mpr (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr field,use⟩)⟩
  have address := placeAt _ _ (named marked)
  rw [Option.some.inj (slot.symm.trans address)]
  exact input_at inside d xs vs

-- Each visible computation retains its own output and domain check,
-- including two uses of one shared expression at different sorts.
theorem reference_eq {source all d xs count} (parsed : Application.parse source all = some d)
    (read : Calc.fields d.family = some (xs,count)) (vs : Array Int) :
    reference xs.toList (sourceKinds d xs count vs) (sourceValues d xs count vs) (demand d vs) =
      true ↔ ∀ e ∈ d.equations, ∃ value n, (d.shown vs)[e.output]? = some value ∧
        e.expr.run (d.native vs) vs = some (value,n) ∧ (e.natural = true → n = true) := by
  obtain ⟨support,_,slots,_,placeAt,mapped⟩ := Application.input_order parsed read
  rw [reference_rows (d:=d) (Application.fields_size read)]
  apply map_all mapped
  rintro ⟨i,n,t⟩ mem e projected
  obtain ⟨field,sort,comp⟩ := original_iff.mp mem
  rw [Array.getElem?_toList] at field sort
  simp [Application.project,Option.bind_eq_some_iff] at projected
  obtain ⟨u,seen,rfl⟩ := projected
  have agree := run_eq (d:=d) support placeAt (Array.mem_of_getElem? field) comp seen vs
  simp [agree,Option.any_eq_true,demand,sort,and_comm,and_left_comm]

-- Replay only the arithmetic. The full query check also enforces
-- arity, direct bindings, pins and the original family predicates.
def computations (d : Application) (vs : Array Int) : Bool :=
  match Calc.fields d.family with
  | none => false
  | some (xs,count) =>
    let (kinds,values) := sourceInputs d xs count vs
    walk count xs kinds values (demand d vs)

theorem computations_iff {source all d} (parsed : Application.parse source all = some d)
    (vs : Array Int) :
    computations d vs = true ↔
      ∀ e ∈ d.equations, ∃ value n, (d.shown vs)[e.output]? = some value ∧
        e.expr.run (d.native vs) vs = some (value,n) ∧ (e.natural = true → n = true) := by
  obtain ⟨_,_,xs,count,fields,_,_⟩ := Application.parsed parsed
  rw [computations,fields]
  dsimp only
  rw [walk_eq _ _ _ _ (Application.input_order parsed fields).1 (Calc.fields_bound fields)]
  exact reference_eq parsed fields vs

-- Two occurrences read the same subtraction. A stale second result
-- fails even if the first agrees. A negative intermediate fails at
-- the widening even if both displayed numbers agree with the result.
#guard Id.run do
  let some d := Application.parse
    "p : int -> int -> type = a b => ne a 0. %query p (X-2) (of_nat (X-2))."
    | return false
  return computations d #[3,3,5] &&
    !(computations d #[3,2,5]) && !(computations d #[-1,-1,1])

#print axioms reference_eq
#print axioms computations_iff
end No.SharedCalc
