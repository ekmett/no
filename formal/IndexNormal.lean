import Index

/- Normalizing a binder body before specialization does not change its
   final normal form. The interesting case is a natural arrow: normal
   introduces an index binder, so substitution has to cross a weakening. -/
namespace No.Index

private theorem replace_square {σ σ' : Nat → Ix} {ν ν' : Nat → Nat}
    (h : ∀ i, σ' (ν i) = replace (Ix.var ∘ ν') (σ i)) (x : Ix) :
    replace σ' (replace (Ix.var ∘ ν) x) = replace (Ix.var ∘ ν') (replace σ x) := by
  induction x <;> simp_all [replace]

private theorem lifted {σ σ' : Nat → Ix} {ν ν' : Nat → Nat}
    (h : ∀ i, σ' (ν i) = replace (Ix.var ∘ ν') (σ i)) :
    ∀ i, lift σ' (Core.liftIndex ν i) = replace (Ix.var ∘ Core.liftIndex ν') (lift σ i) := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    rw [Core.liftIndex,lift,lift,h]
    unfold shift
    exact (replace_square (ν:=Nat.succ) (ν':=Nat.succ)
      (σ:=Ix.var ∘ ν') (σ':=Ix.var ∘ Core.liftIndex ν') (fun _ => rfl) (σ i)).symm

-- The two substitutions agree at renamed variables. Under a new binder
-- the renamings change only for the sort bound by that binder.
mutual
  theorem mixed_square {σ σ' : Nat → Ix} {τ τ' : Nat → Ty} {ν ν' μ μ' κ : Nat → Nat}
      (hx : ∀ i, σ' (ν i) = replace (Ix.var ∘ ν') (σ i))
      (ht : ∀ i, τ' (μ i) = renAll ν' μ' κ (τ i)) (a : Ty) :
      mixed σ' τ' (renAll ν μ κ a) = renAll ν' μ' κ (mixed σ τ a) := by
    cases a with
    | base => rfl
    | tvar i => exact ht i
    | family p xs => exact congrArg (Ty.family p) (args_mixed_square hx ht xs)
    | lt | ne => simp only [mixed,renAll,replace_square hx]
    | motive =>
      simp only [mixed,renAll,List.map_map]
      apply congrArg (Ty.motive _)
      exact List.map_congr_left fun x _ => replace_square hx x
    | pi q b =>
      apply congrArg (Ty.pi q)
      apply mixed_square (lifted hx)
      intro i
      simp only [Function.comp_apply,ht,weaken,ren,renAll_comp]
      rfl
    | allTy b =>
      apply congrArg Ty.allTy
      apply mixed_square hx
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        simp only [Core.liftIndex,Core.cons,Function.comp_apply,ht,weakenTy,ren,renAll_comp]
        rfl
    | allMotive k b =>
      apply congrArg (Ty.allMotive k)
      apply mixed_square hx
      intro i
      simp only [Function.comp_apply,ht,weakenMotive,renAll_comp]
      rfl
    | arr _ a b | both a b =>
      simp only [mixed,renAll,mixed_square hx ht a,mixed_square hx ht b]
    | neg a => exact congrArg Ty.neg (mixed_square hx ht a)
  termination_by structural a

  theorem args_mixed_square {σ σ' : Nat → Ix} {τ τ' : Nat → Ty} {ν ν' μ μ' κ : Nat → Nat}
      (hx : ∀ i, σ' (ν i) = replace (Ix.var ∘ ν') (σ i))
      (ht : ∀ i, τ' (μ i) = renAll ν' μ' κ (τ i)) (xs : Args) :
      Args.mixed σ' τ' (xs.renAll ν μ κ) = (xs.mixed σ τ).renAll ν' μ' κ := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [Args.mixed,Args.renAll,replace_square hx,args_mixed_square hx ht xs]
    | ty a xs => simp only [Args.mixed,Args.renAll,mixed_square hx ht a,args_mixed_square hx ht xs]
  termination_by structural xs
end

theorem mixed_weaken (σ τ b) :
    mixed (lift σ) (weaken ∘ τ) (weaken b) = weaken (mixed σ τ b) :=
  mixed_square (ν:=Nat.succ) (ν':=Nat.succ) (μ:=id) (μ':=id) (κ:=id)
    (fun _ => rfl) (fun _ => rfl) b


theorem instMany_rename (ν μ κ b) (xs : List Ix) :
    instMany (renAll (liftMany xs.length ν) μ κ b) (xs.map (replace (Ix.var ∘ ν))) =
      renAll ν μ κ (instMany b xs) := by
  unfold instMany map
  apply mixed_square
  · have agree : extend (xs.map (replace (Ix.var ∘ ν))) Ix.var ∘ liftMany xs.length ν =
        replace (Ix.var ∘ ν) ∘ extend xs Ix.var := by
      rw [extend_map]
      simpa only [List.length_map] using extend_lift (xs.map (replace (Ix.var ∘ ν))) Ix.var ν
    exact congrFun agree
  · intro i; rfl

theorem inst_rename (ν μ κ b x) :
    inst (renAll (Core.liftIndex ν) μ κ b) (replace (Ix.var ∘ ν) x) =
      renAll ν μ κ (inst b x) :=
  instMany_rename ν μ κ b [x]

mutual
  theorem motives_square {π π' : MotiveSub} {ν μ κ κ' : Nat → Nat}
      (h : ∀ i n, π' (κ i) n = renAll (liftMany n ν) μ κ' (π i n)) (a : Ty) :
      motives π' (renAll ν μ κ a) = renAll ν μ κ' (motives π a) := by
    cases a with
    | base | tvar | lt | ne => rfl
    | motive i xs => rw [renAll,motives,motives,List.length_map,h,instMany_rename]
    | family p xs => exact congrArg (Ty.family p) (args_motives_square h xs)
    | pi q b =>
      apply congrArg (Ty.pi q)
      apply motives_square
      intro i n
      simp only [h,liftFree,ren,renAll_comp,liftMany_comp]
      rfl
    | allTy b =>
      apply congrArg Ty.allTy
      apply motives_square
      intro i n
      simp only [h,weakenTy,ren,renAll_comp]
      rfl
    | allMotive k b =>
      apply congrArg (Ty.allMotive k)
      apply motives_square
      intro i n
      cases i with
      | zero => simp only [Core.liftIndex,Core.cons,motiveId,renAll,boundIndices_rename]
      | succ i =>
        simp only [Core.liftIndex,Core.cons,h,weakenMotive,renAll_comp]
        rfl
    | arr _ a b | both a b =>
      simp only [motives,renAll,motives_square h a,motives_square h b]
    | neg a => exact congrArg Ty.neg (motives_square h a)
  termination_by structural a

  theorem args_motives_square {π π' : MotiveSub} {ν μ κ κ' : Nat → Nat}
      (h : ∀ i n, π' (κ i) n = renAll (liftMany n ν) μ κ' (π i n)) (xs : Args) :
      Args.motives π' (xs.renAll ν μ κ) = (xs.motives π).renAll ν μ κ' := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [Args.motives,Args.renAll,args_motives_square h xs]
    | ty a xs => simp only [Args.motives,Args.renAll,motives_square h a,args_motives_square h xs]
  termination_by structural xs
end

theorem motives_weaken (π b) :
    motives (fun i n => liftFree n (π i n)) (weaken b) = weaken (motives π b) :=
  motives_square (ν:=Nat.succ) (μ:=id) (κ:=id) (κ':=id) (fun _ _ => rfl) b


-- An index that was folded to a numeral is independent of the
-- substitution. Indices still open may acquire new redexes.
theorem Ix.replace_normal {σ σ' : Nat → Ix} (h : ∀ i, (σ i).normal = (σ' i).normal)
    (x : Ix) : (replace σ x.normal).normal = (replace σ' x).normal := by
  induction x with
  | var i => exact h i
  | lit => rfl
  | add x y hx hy | mul x y hx hy =>
    rw [normal,replace]
    conv => rhs; rw [normal,←hx,←hy]
    cases x.normal <;> cases y.normal <;> rfl

private theorem lifted_normal {σ σ' : Nat → Ix} (h : ∀ i, (σ i).normal = (σ' i).normal) :
    ∀ i, (lift σ i).normal = (lift σ' i).normal := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    change (replace (Ix.var ∘ Nat.succ) (σ i)).normal =
      (replace (Ix.var ∘ Nat.succ) (σ' i)).normal
    rw [Ix.normal_ren,Ix.normal_ren,h]

mutual
  theorem normal_mixed {σ σ' : Nat → Ix} (h : ∀ i, (σ i).normal = (σ' i).normal)
      (τ : Nat → Ty) (a : Ty) :
      normal (mixed σ τ (normal a)) = normal (mixed σ' τ a) := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_normal_mixed h τ xs)
    | lt | ne => simp only [mixed,normal,Ix.replace_normal h]
    | motive =>
      simp only [mixed,normal,List.map_map]
      apply congrArg (Ty.motive _)
      exact List.map_congr_left fun x _ => Ix.replace_normal h x
    | pi q b => exact congrArg (Ty.pi q) (normal_mixed (lifted_normal h) (weaken ∘ τ) b)
    | allTy b =>
      exact congrArg Ty.allTy
        (normal_mixed h (Core.cons (.tvar 0) (weakenTy ∘ τ)) b)
    | allMotive k b => exact congrArg (Ty.allMotive k) (normal_mixed h (weakenMotive ∘ τ) b)
    | arr q a b =>
      rw [normal,arrow]
      split
      · rename_i nat
        have domain := normal_mixed h τ a
        rw [nat,mixed,normal] at domain
        rw [mixed,mixed_weaken,normal,weaken,normal_ren,normal_mixed h τ b,
          mixed,normal,←domain,arrow,if_pos rfl]
        rfl
      · rw [mixed,normal,mixed,normal,normal_mixed h τ a,normal_mixed h τ b]
    | both a b => simp only [mixed,normal,normal_mixed h τ a,normal_mixed h τ b]
    | neg a => exact congrArg Ty.neg (normal_mixed h τ a)
  termination_by structural a

  theorem args_normal_mixed {σ σ' : Nat → Ix} (h : ∀ i, (σ i).normal = (σ' i).normal)
      (τ : Nat → Ty) (xs : Args) :
      (Args.mixed σ τ xs.normal).normal = (Args.mixed σ' τ xs).normal := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [Args.mixed,Args.normal,Ix.replace_normal h,args_normal_mixed h τ xs]
    | ty a xs => simp only [Args.mixed,Args.normal,normal_mixed h τ a,args_normal_mixed h τ xs]
  termination_by structural xs
end

theorem normal_instMany (b xs) : normal (instMany (normal b) xs) = normal (instMany b xs) :=
  normal_mixed (σ:=extend xs Ix.var) (fun _ => rfl) Ty.tvar b

theorem normal_inst (b x) : normal (inst (normal b) x) = normal (inst b x) :=
  normal_instMany b [x]

theorem normal_instTy (b x) : normal (instTy (normal b) x) = normal (instTy b x) :=
  normal_mixed (σ:=Ix.var) (fun _ => rfl) (Core.cons x Ty.tvar) b


theorem normal_instMany_args (b : Ty) (xs : List Ix) :
    normal (instMany b (xs.map Ix.normal)) = normal (instMany b xs) := by
  rw [← normal_instMany b (xs.map Ix.normal)]
  apply normal_mixed
  have eq : Ix.normal ∘ extend (xs.map Ix.normal) Ix.var = Ix.normal ∘ extend xs Ix.var := by
    rw [extend_map,extend_map,List.map_map]
    simp only [Function.comp_def,Ix.normal_idem]
  exact congrFun eq

theorem normal_inst_arg (b : Ty) (x : Ix) :
    normal (inst b x.normal) = normal (inst b x) :=
  normal_instMany_args b [x]

theorem instMany_congr {b c : Ty} {xs ys : List Ix}
    (family : normal b = normal c) (indices : xs.map Ix.normal = ys.map Ix.normal) :
    normal (instMany b xs) = normal (instMany c ys) := by
  rw [← normal_instMany_args b xs,indices,← normal_instMany b,family,
    normal_instMany,normal_instMany_args]

theorem inst_congr {b c : Ty} {x y : Ix}
    (family : normal b = normal c) (index : x.normal = y.normal) :
    normal (inst b x) = normal (inst c y) :=
  instMany_congr (xs:=[x]) (ys:=[y]) family (by simp [index])

mutual
  theorem normal_motives (π : MotiveSub) (a : Ty) :
      normal (motives π (normal a)) = normal (motives π a) := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_normal_motives π xs)
    | lt | ne => simp only [motives,normal,Ix.normal_idem]
    | motive i xs =>
      rw [normal,motives,motives,List.length_map,normal_instMany_args]
    | pi q b => exact congrArg (Ty.pi q) (normal_motives (fun i n => liftFree n (π i n)) b)
    | allTy b => exact congrArg Ty.allTy (normal_motives (fun i n => weakenTy (π i n)) b)
    | allMotive k b =>
      exact congrArg (Ty.allMotive k)
        (normal_motives (Core.cons (motiveId 0) (fun i n => weakenMotive (π i n))) b)
    | arr q a b =>
      rw [normal,arrow]
      split
      · rename_i nat
        have domain := normal_motives π a
        rw [nat,motives,normal] at domain
        rw [motives,motives_weaken,normal,weaken,normal_ren,normal_motives π b,
          motives,normal,←domain,arrow,if_pos rfl]
        rfl
      · rw [motives,normal,motives,normal,normal_motives π a,normal_motives π b]
    | both a b => simp only [motives,normal,normal_motives π a,normal_motives π b]
    | neg a => exact congrArg Ty.neg (normal_motives π a)
  termination_by structural a

  theorem args_normal_motives (π : MotiveSub) (xs : Args) :
      (Args.motives π xs.normal).normal = (Args.motives π xs).normal := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [Args.motives,Args.normal,Ix.normal_idem,args_normal_motives π xs]
    | ty a xs => simp only [Args.motives,Args.normal,normal_motives π a,args_normal_motives π xs]
  termination_by structural xs
end

theorem normal_instMotive (b p) :
    normal (instMotive (normal b) p) = normal (instMotive b p) :=
  normal_motives (Core.cons (fun _ => p) motiveId) b

-- The first actual is open, so the nested natural binder must shift it.
-- The second actual occupies the nearer slot and folds independently.
example : normal (instMany (.pi .one (.ne (.var 2) (.var 1)))
    [.var 0,.add (.lit 2) (.lit 3)]) = .pi .one (.ne (.var 1) (.lit 5)) := rfl

#print axioms instMany_rename
#print axioms normal_instMany
#print axioms normal_instMany_args
#print axioms normal_inst
#print axioms instMany_congr
#print axioms inst_congr
#print axioms normal_instTy
#print axioms normal_instMotive

end No.Index
