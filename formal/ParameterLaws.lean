import ParameterSquare

/- The two erased binders use different slots but the same movement
   of the supplied argument across the intervening telescope. -/
namespace No.Index.TypeSubst

private def familyMap (s : TypeSubst) (i k : Nat) := ((s.slotAt .motive i).map (fun j => motiveId j k)).getD (s.family k)

private theorem typeOuter (s : TypeSubst) (k) (ne : k ≠ .typeVar) :
    (s.under k).typeMap = (Renaming.insert k).ty ∘ s.typeMap := by
  funext i
  rw [typeMap,Function.comp_apply,typeMap,slot_outer s .typeVar (Ne.symm ne)]
  cases slotAt s .typeVar i with
  | none => rfl
  | some j =>
    change Ty.tvar j = (Renaming.insert k).ty (.tvar j)
    simp [Renaming.ty,renAll,Renaming.insert,Ne.symm ne]

private theorem typeNext (s : TypeSubst) :
    (s.under .typeVar).typeMap = Core.cons (.tvar 0) (weakenTy ∘ s.typeMap) := by
  funext i
  have zero := slot_zero s .typeVar
  have step := slot_next s .typeVar
  simp only [ErasedKind.kind] at zero step
  cases i with
  | zero => rw [typeMap,zero]; rfl
  | succ i =>
    rw [typeMap,Core.cons,Function.comp_apply,typeMap,step]
    cases slotAt s .typeVar i <;> rfl

private theorem identityIx (x : Ix) : replace Ix.var x = x := by
  induction x <;> simp_all [replace]

mutual
  private theorem ordinary {s : TypeSubst} (sort : s.sort = .typeVar) (a : Ty) :
      s.act a = mixed Ix.var s.typeMap a := by
    cases a with
    | tvar => rfl
    | motive => simp [act,slotAt,sort,mixed,show replace Ix.var = id from funext identityIx]
    | family j xs => exact congrArg (Ty.family j) (ordinaryArgs sort xs)
    | pi q b =>
      have h := ordinary (s:=s.under .index) sort b
      rw [typeOuter s _ (by decide)] at h
      have fixed : lift Ix.var = Ix.var := by funext i; cases i <;> rfl
      rw [act,mixed,fixed]
      exact congrArg (Ty.pi q) h
    | allTy b =>
      have h := ordinary (s:=s.under .typeVar) sort b
      rw [typeNext] at h
      exact congrArg Ty.allTy h
    | allMotive k b =>
      have h := ordinary (s:=s.under .motive) sort b
      rw [typeOuter s _ (by decide)] at h
      exact congrArg (Ty.allMotive k) h
    | arr _ a b | both a b => simp only [act,mixed,ordinary sort a,ordinary sort b]
    | neg b => exact congrArg Ty.neg (ordinary sort b)
    | _ => simp [act,mixed,identityIx]
  termination_by structural a

  private theorem ordinaryArgs {s : TypeSubst} (sort : s.sort = .typeVar) (xs : Args) :
      s.args xs = xs.mixed Ix.var s.typeMap := by
    cases xs with
    | nil => rfl
    | nat x xs => simp [args,Args.mixed,identityIx,ordinaryArgs sort xs]
    | ty a xs => simp only [args,Args.mixed,ordinary sort a,ordinaryArgs sort xs]
  termination_by structural xs
end

theorem type_subst (F : Nat → Ty) (b : Ty) :
    (TypeSubst.mk .typeVar 0 F).act b = instTy b (F 0) := by
  rw [ordinary (s:=TypeSubst.mk .typeVar 0 F) rfl]
  have h : (TypeSubst.mk .typeVar 0 F).typeMap = Core.cons (F 0) Ty.tvar := by
    funext i; cases i <;> rfl
  rw [h]; rfl

theorem type_zero (a b) : (TypeSubst.bind .typeVar 0 a).act b = instTy b a :=
  type_subst (atWidth 0 a) b

private theorem motiveNext (s : TypeSubst) :
    (s.under .motive).familyMap = Core.cons (motiveId 0) (fun i k => weakenMotive (s.familyMap i k)) := by
  funext i k
  have zero := slot_zero s .motive
  have step := slot_next s .motive
  simp only [ErasedKind.kind] at zero step
  cases i with
  | zero => rw [familyMap,zero]; rfl
  | succ i =>
    simp only [familyMap,Core.cons,step]
    cases slotAt s .motive i with
    | none => simp [under,protect,Renaming.insert,Renaming.ty,liftMany_id,weakenMotive]
    | some j =>
      change motiveId (j+1) k = weakenMotive (motiveId j k)
      simp [weakenMotive,motiveId,renAll,show replace Ix.var = id from funext identityIx]

private theorem motiveTy (s : TypeSubst) :
    (s.under .typeVar).familyMap = fun i k => weakenTy (s.familyMap i k) := by
  funext i k
  rw [familyMap,familyMap,slot_outer s .motive (by decide)]
  cases slotAt s .motive i with
  | none => simp [under,protect,Renaming.insert,Renaming.ty,liftMany_id,weakenTy,ren]
  | some j =>
    change motiveId j k = weakenTy (motiveId j k)
    simp [weakenTy,ren,motiveId,renAll,show replace Ix.var = id from funext identityIx]

private theorem motiveIndex (s : TypeSubst) :
    (s.under .index).familyMap = fun i k => liftFree k (s.familyMap i k) := by
  funext i k
  rw [familyMap,familyMap,slot_outer s .motive (by decide)]
  cases slotAt s .motive i with
  | none => rfl
  | some j =>
    change motiveId j k = liftFree k (motiveId j k)
    simp [motiveId,liftFree,ren,renAll,boundIndices_rename]

mutual
  private theorem viaMotive {s : TypeSubst} (sort : s.sort = .motive) (a : Ty) :
      s.act a = motives s.familyMap a := by
    cases a with
    | tvar => simp [act,typeMap,slotAt,sort,motives]
    | motive i xs =>
      rw [act,motives,familyMap]
      cases s.slotAt .motive i with
      | none => rfl
      | some => simp [instMany,Index.map,motiveId,mixed,boundIndices_replace]
    | family j xs => exact congrArg (Ty.family j) (viaMotiveArgs sort xs)
    | pi q b =>
      rw [act,viaMotive (s:=s.under .index) sort,motiveIndex]; rfl
    | allTy b =>
      rw [act,viaMotive (s:=s.under .typeVar) sort,motiveTy]; rfl
    | allMotive k b =>
      rw [act,viaMotive (s:=s.under .motive) sort,motiveNext]; rfl
    | arr _ a b | both a b => simp only [act,motives,viaMotive sort a,viaMotive sort b]
    | neg b => exact congrArg Ty.neg (viaMotive sort b)
    | _ => rfl
  termination_by structural a

  private theorem viaMotiveArgs {s : TypeSubst} (sort : s.sort = .motive) (xs : Args) :
      s.args xs = xs.motives s.familyMap := by
    cases xs with
    | nil => rfl
    | nat x xs => exact congrArg (Args.nat x) (viaMotiveArgs sort xs)
    | ty a xs => simp only [args,Args.motives,viaMotive sort a,viaMotiveArgs sort xs]
  termination_by structural xs
end

theorem motive_subst (F : Nat → Ty) (b : Ty) :
    (TypeSubst.mk .motive 0 F).act b = motives (Core.cons F motiveId) b := by
  rw [viaMotive (s:=⟨.motive,0,F⟩) rfl]
  have h : (TypeSubst.mk .motive 0 F).familyMap = Core.cons F motiveId := by
    funext i k; cases i <;> rfl
  rw [h]

-- The result is independent of every other entry in the family.
-- The checked binder enforces the exact width at each occurrence.
theorem motive_at {b : Ty} {k} (ok : b.arityOk 0 k) (F : Nat → Ty) :
    (TypeSubst.mk .motive 0 F).act b = instMotive b (F k) := by
  rw [motive_subst]
  apply Scope.motives_congr_at ok
  rintro (_|i) n hit
  · rw [hit rfl]; rfl
  · rfl

theorem motive_zero (a : Ty) {b : Ty} {k} (ok : b.arityOk 0 k) :
    (TypeSubst.bind .motive k a).act b = instMotive b a := by
  rw [TypeSubst.bind,motive_at ok,atWidth_self]

private theorem canonical (q a b) : normal (arrow q a b) = arrow q (normal a) (normal b) := by
  by_cases h : a = .base .nat
  · subst a; simp [arrow,normal,weaken,normal_ren]
  · rw [arrow,if_neg h]; rfl

theorem arrow_image (s : TypeSubst) (q a b) :
    normal (s.act (arrow q a b)) = arrow q (normal (s.act a)) (normal (s.act b)) := by
  by_cases h : a = .base .nat
  · subst a
    simp [arrow,act,shift_index,normal]
    exact normal_ren ..
  · rw [arrow,if_neg h]; rfl

theorem arrow_convert (s : TypeSubst) (q a b) :
    normal (s.act (arrow q a b)) = normal (arrow q (s.act a) (s.act b)) := by
  rw [arrow_image,canonical]

theorem normal_act (s : TypeSubst) (a) : normal (s.act (normal a)) = normal (s.act a) := by
  cases sort : s.sort with
  | typeVar =>
    rw [ordinary sort,ordinary sort]
    exact normal_mixed (fun _ => rfl) _ _
  | motive =>
    rw [viaMotive sort,viaMotive sort]
    exact normal_motives _ _

#print axioms type_subst
#print axioms type_zero
#print axioms arrow_convert
#print axioms motive_subst
#print axioms motive_at
#print axioms motive_zero
#print axioms normal_act
end No.Index.TypeSubst
