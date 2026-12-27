import ChoicePortLayout

namespace No.ChoiceRelation.Port
set_option autoImplicit false
open ChoiceTape (Within)

variable {s : Shape} {row : List (List Nat)} {ns js digits : List Nat}
    {ds : List (List Nat)} {i j : Nat}

theorem arity_le_iff {n : Nat} :
    arity row ≤ n ↔ ∀ ws ∈ row, ws.length ≤ n := by
  induction row with
  | nil => simp [arity]
  | cons _ _ ih => simp [arity,Nat.max_le] at ih ⊢; exact fun _ => ih

theorem le_arity (choice : row[j]? = some ns) : ns.length ≤ arity row :=
  arity_le_iff.mp (Nat.le_refl _) _ (List.mem_of_getElem? choice)

private def emit (i : Nat) (s : Shape) :=
  (s.zipIdx i).flatMap fun (row,j) => columns j row

private theorem emit_cons :
    emit i (row::s) = columns i row ++ emit (i+1) s := by
  simp [emit,List.zipIdx_cons]

theorem columns_cost :
    ((columns i row).map fun p => p.widths.length).sum = arity row * row.length := by
  simp [columns,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]

private theorem dimensions (i : Nat) (s : Shape) :
    (emit i s).length = (s.map arity).sum ∧
      ((emit i s).map fun p => p.widths.length).sum = layoutCost s := by
  induction s generalizing i with
  | nil => simp [emit,layoutCost]
  | cons r s ih =>
    rw [emit_cons,List.length_append,List.map_append,List.sum_append_nat,columns_cost,(ih _).1,(ih _).2]
    simp [columns,layoutCost]

theorem layout_cost :
    ((layout s).map fun p => p.widths.length).sum = layoutCost s :=
  (dimensions 0 s).2

theorem layout_length : (layout s).length = (s.map arity).sum := (dimensions 0 s).1

theorem layout_bound : (layout s).length ≤ layoutCost s := by
  rw [layout_length]
  induction s with
  | nil => exact Nat.le_refl _
  | cons r s ih =>
    have step : arity r ≤ arity r * r.length := by
      cases r with
      | nil => exact Nat.le_refl _
      | cons a r =>
        rw [List.length_cons,Nat.mul_succ]
        omega
    exact Nat.add_le_add step ih

theorem checkedLayout_iff {ps : List Slot} :
    checkedLayout s = some ps ↔ layoutCost s ≤ 4095 ∧ layout s = ps := by
  simp [checkedLayout,guard,Option.bind_eq_some_iff]

theorem layout_fits (h : s.map List.length = ns.take s.length) : Fits ns (layout s) := by
  intro p mem
  obtain ⟨⟨r,k⟩,atRow,slot⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,low,eq⟩ := List.mem_zipIdx atRow
  simp only [Nat.zero_add,Nat.sub_zero] at low eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp slot
  have pos := congrArg (fun l : List Nat => l[k]?) h
  simp [low] at pos
  simpa [eq] using pos.symm

theorem Rows.selectors (ok : Rows s js ds) : Within (s.map List.length) js := by
  induction s generalizing js ds with
  | nil => cases js <;> cases ds <;> first | contradiction | exact .nil
  | cons r s ih =>
    cases js <;> cases ds <;> try contradiction
    obtain ⟨_,atRow,_,rest⟩ := ok
    exact .cons (List.getElem?_eq_some_iff.mp atRow).choose (ih rest)

private theorem padded {n : Nat} (h : ns.length ≤ n) :
    (List.range n).map (fun k => ns[k]?.getD 1) =
      ns ++ List.replicate (n - ns.length) 1 := by
  apply List.ext_getElem?
  intro k
  by_cases before : k < ns.length
  · simp [List.getElem?_range (Nat.lt_of_lt_of_le before h),List.getElem?_append_left before,
      List.getElem?_eq_getElem before]
  rw [List.getElem?_append_right (Nat.le_of_not_lt before),List.getElem?_replicate]
  by_cases inside : k < n
  · simp [List.getElem?_range inside,List.getElem?_eq_none (Nat.le_of_not_lt before),
      show k - ns.length < n - ns.length by omega]
  rw [List.getElem?_eq_none (by simp; omega),if_neg (by omega)]

private theorem zeros {n : Nat} :
    Within (List.replicate n 1) digits ↔ digits = List.replicate n 0 := by
  induction n generalizing digits with
  | zero =>
    cases digits
    · exact iff_of_true .nil rfl
    · constructor <;> intro h <;> cases h
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    cases digits with
    | nil => constructor <;> intro h <;> cases h
    | cons d ds =>
      constructor
      · intro h
        cases h with
        | cons lt rest => rw [ih.mp rest,show d = 0 by omega]
      · intro h; cases h; exact .cons (by decide) (ih.mpr rfl)

private def atColumn (i : Nat) (row : List (List Nat)) (k : Nat) : Slot :=
  ⟨i,(row.map List.toArray).map (fun ws => ws[k]?.getD 1)⟩

private theorem selected (atRow : js[i]? = some j) (choice : row[j]? = some ns)
    (ks : List Nat) (ps : List Slot) :
    Valid (ks.map (atColumn i row) ++ ps) js digits ↔
      ∃ x y, digits = x ++ y ∧ Within (ks.map (fun k => ns[k]?.getD 1)) x ∧ Valid ps js y := by
  induction ks generalizing digits with
  | nil =>
    constructor
    · exact fun h => ⟨[],digits,rfl,.nil,h⟩
    · rintro ⟨x,y,rfl,wx,tail⟩; cases wx; exact tail
  | cons k ks ih =>
    cases digits with
    | nil =>
      constructor
      · intro h; contradiction
      · rintro ⟨x,y,e,wx,_⟩; cases wx; contradiction
    | cons d ds =>
      rw [List.map_cons,List.cons_append,Valid,List.map_cons,ih]
      have this (d : Nat) :
          (∃ a w, js[(atColumn i row k).row]? = some a ∧
            (atColumn i row k).widths[a]? = some w ∧ d < w) ↔ d < ns[k]?.getD 1 := by
        simp [atColumn,atRow,choice]
      rw [this]
      constructor
      · rintro ⟨small,x,y,rfl,wx,tail⟩
        exact ⟨d::x,y,rfl,.cons small wx,tail⟩
      · rintro ⟨x,y,e,wx,tail⟩
        cases wx with
        | cons small rest =>
          cases e
          exact ⟨small,_,_,rfl,rest,tail⟩

-- A row consumes its active operands first. Every unused column
-- contributes a forced zero regardless of the other candidates.
theorem columns_iff (atRow : js[i]? = some j) (choice : row[j]? = some ns)
    (ps : List Slot) :
    Valid (columns i row ++ ps) js digits ↔
      ∃ d tail, Within ns d ∧ Valid ps js tail ∧
        digits = d ++ List.replicate (arity row - d.length) 0 ++ tail := by
  change Valid ((List.range (arity row)).map (atColumn i row) ++ ps) js digits ↔ _
  rw [selected atRow choice,padded (le_arity choice)]
  constructor
  · rintro ⟨xs,tail,rfl,wx,rest⟩
    obtain ⟨d,extra,rfl,wd,we⟩ := Within.append_iff.mp wx
    exact ⟨d,tail,wd,rest,by rw [zeros.mp we,wd.length_eq]⟩
  · rintro ⟨d,tail,wd,rest,rfl⟩
    rw [wd.length_eq]
    exact ⟨_,tail,rfl,wd.append (zeros.mpr rfl),rest⟩

private theorem full_iff (bound : Within (s.map List.length) js) (prior : List Nat) :
    Valid (emit prior.length s) (prior ++ js) digits ↔
      ∃ ds, Rows s js ds ∧ digits = pack s ds := by
  induction s generalizing prior js digits with
  | nil =>
    cases bound
    constructor
    · intro h; cases digits
      · exact ⟨[],trivial,rfl⟩
      · contradiction
    · rintro ⟨xs,h,rfl⟩; cases xs <;> first | contradiction | trivial
  | cons row s ih =>
    cases bound with
    | @cons j _ _ js lt rest =>
      have atRow : (prior ++ j::js)[prior.length]? = some j := by simp
      have hit := List.getElem?_eq_getElem lt
      rw [emit_cons,columns_iff atRow hit]
      have later := fun ws => ih (digits:=ws) rest (prior ++ [j])
      simp only [List.length_append,List.length_singleton,List.append_assoc,
        List.singleton_append] at later
      constructor
      · rintro ⟨d,tail,wd,valid,rfl⟩
        obtain ⟨ds,rows,rfl⟩ := (later _).mp valid
        exact ⟨d::ds,⟨_,hit,wd,rows⟩,rfl⟩
      · rintro ⟨ds,rows,rfl⟩
        cases ds with
        | nil => contradiction
        | cons d ds =>
          obtain ⟨_,choice,wd,rows⟩ := rows
          rw [hit] at choice
          cases choice
          exact ⟨d,_,wd,(later _).mpr ⟨ds,rows,rfl⟩,rfl⟩

theorem layout_valid (bound : Within (s.map List.length) js) :
    Valid (layout s) js digits ↔ ∃ ds, Rows s js ds ∧ digits = pack s ds :=
  full_iff bound []

theorem unpack_pack (ok : Rows s js ds) : unpack s js (pack s ds) = ds := by
  induction s generalizing js ds with
  | nil => cases js <;> cases ds <;> first | contradiction | rfl
  | cons row s ih =>
    cases js <;> cases ds <;> try contradiction
    rename_i j js d ds
    obtain ⟨fields,hit,wd,rest⟩ := ok
    have size : (d ++ List.replicate (arity row - d.length) 0).length = arity row := by
      simp [wd.length_eq,Nat.add_sub_of_le (le_arity hit)]
    rw [unpack,pack,hit,Option.getD_some,← wd.length_eq]
    have after : (d ++ List.replicate (arity row - d.length) 0 ++ pack s ds).drop (arity row) =
        pack s ds := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq size.symm),
        List.drop_eq_nil_of_le (Nat.le_of_eq size),List.nil_append]
    rw [after,List.append_assoc,List.take_left,ih rest]

theorem pack_ok (ok : Rows s js ds) :
    Valid (layout s) js (pack s ds) ∧ unpack s js (pack s ds) = ds :=
  ⟨(layout_valid ok.selectors).mpr ⟨ds,ok,rfl⟩,unpack_pack ok⟩

theorem unpack_ok (bound : Within (s.map List.length) js)
    (valid : Valid (layout s) js digits) :
    Rows s js (unpack s js digits) ∧ pack s (unpack s js digits) = digits := by
  obtain ⟨ds,ok,rfl⟩ := (layout_valid bound).mp valid
  rw [unpack_pack ok]
  exact ⟨ok,rfl⟩

theorem pack_injective {xs ys : List (List Nat)} (hx : Rows s js xs) (hy : Rows s js ys)
    (eq : pack s xs = pack s ys) : xs = ys := by
  rw [← unpack_pack hx,eq,unpack_pack hy]

theorem pack_length (ok : Rows s js ds) :
    (pack s ds).length = (layout s).length := by
  rw [layout_length]
  induction s generalizing js ds with
  | nil => rfl
  | cons row s ih =>
    cases js <;> cases ds <;> try contradiction
    obtain ⟨_,choice,inside,tail⟩ := ok
    simp only [pack,List.length_append,List.length_replicate,inside.length_eq,
      Nat.add_sub_of_le (le_arity choice),List.map_cons,List.sum_cons,ih tail]

theorem unpack_injective {x y : List Nat} (bound : Within (s.map List.length) js)
    (hx : Valid (layout s) js x) (hy : Valid (layout s) js y)
    (eq : unpack s js x = unpack s js y) : x = y := by
  rw [← (unpack_ok bound hx).2,eq,(unpack_ok bound hy).2]

-- Different arities and forced slots keep their original site order.
private def sample : Shape := [[[2,3],[4],[]],[[5],[2,2]],[[]]]
#guard (layout sample).map (fun p => (p.row,p.widths)) ==
  [(0,[2,4,1]),(0,[3,1,1]),(1,[5,2]),(1,[1,2])]
#guard pack sample [[3],[4],[]] == [3,0,4,0]
#guard unpack sample [1,0,0] [3,0,4,0] == [[3],[4],[]]
#guard unpack sample [2,1,0] [0,0,1,1] == [[],[1,1],[]]
#guard (checkedLayout [List.replicate 65 (List.replicate 65 1)]).isNone

-- Trimming alone would hide the nonzero digit in the second column.
example : ¬ Valid (layout sample) [1,0,0] [3,1,4,0] := by
  simp [Valid,layout,sample,columns,arity,List.zipIdx_cons,List.range_succ]

example : ¬ Valid (layout sample) [1,0,0] [4,0,4,0] := by
  simp [Valid,layout,sample,columns,arity,List.zipIdx_cons,List.range_succ]

#print axioms layout_fits
#print axioms layout_cost
#print axioms layout_length
#print axioms layout_bound
#print axioms checkedLayout_iff
#print axioms columns_iff
#print axioms layout_valid
#print axioms pack_ok
#print axioms unpack_ok
#print axioms pack_injective
#print axioms unpack_injective
#print axioms pack_length
end No.ChoiceRelation.Port
