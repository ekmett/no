import ParameterSquare

/- The two erased binders use different slots but the same movement
   of the supplied argument across the intervening telescope. -/
namespace No.Index.TypeSubst

private def typeMap (s : TypeSubst) (i : Nat) := s.lookup .typeVar i Ty.tvar
private def familyMap (s : TypeSubst) (i k : Nat) := s.lookup .motive i (fun j => motiveId j k)

private theorem typeOuter (s : TypeSubst) (k) (ne : k ≠ .typeVar) :
    (s.under k).typeMap = (Renaming.insert k).ty ∘ s.typeMap := by
  funext i
  rw [typeMap,Function.comp_apply,typeMap,lookup_eq,lookup_eq,slot_outer s .typeVar (Ne.symm ne)]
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
  | zero => rw [typeMap,lookup_eq,zero]; rfl
  | succ i =>
    rw [typeMap,Core.cons,Function.comp_apply,typeMap,lookup_eq,lookup_eq,step]
    cases slotAt s .typeVar i <;> rfl

private theorem identityIx (x : Ix) : replace Ix.var x = x := by
  induction x <;> simp_all [replace]

mutual
  private theorem ordinary {s : TypeSubst} (sort : s.sort = .typeVar) (a : Ty) :
      s.act a = mixed Ix.var s.typeMap a := by
    cases a with
    | tvar => rfl
    | motive => simp [act,lookup,sort,mixed,show replace Ix.var = id from funext identityIx]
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

theorem type_zero (a b) : (TypeSubst.mk .typeVar 0 a).act b = instTy b a := by
  rw [ordinary (s:=⟨.typeVar,0,a⟩) rfl]
  have h : (TypeSubst.mk .typeVar 0 a).typeMap = Core.cons a Ty.tvar := by
    funext i; cases i <;> rfl
  rw [h]; rfl

private theorem motiveNext (s : TypeSubst) :
    (s.under .motive).familyMap = Core.cons (motiveId 0) (fun i k => weakenMotive (s.familyMap i k)) := by
  funext i k
  have zero := slot_zero s .motive
  have step := slot_next s .motive
  simp only [ErasedKind.kind] at zero step
  cases i with
  | zero => rw [familyMap,lookup_eq,zero]; rfl
  | succ i =>
    simp only [familyMap,Core.cons,lookup_eq,step]
    cases slotAt s .motive i with
    | none => rfl
    | some j =>
      change motiveId (j+1) k = weakenMotive (motiveId j k)
      simp [weakenMotive,motiveId,renAll,show replace Ix.var = id from funext identityIx]

private theorem motiveTy (s : TypeSubst) :
    (s.under .typeVar).familyMap = fun i k => weakenTy (s.familyMap i k) := by
  funext i k
  rw [familyMap,familyMap,lookup_eq,lookup_eq,slot_outer s .motive (by decide)]
  cases slotAt s .motive i with
  | none => rfl
  | some j =>
    change motiveId j k = weakenTy (motiveId j k)
    simp [weakenTy,ren,motiveId,renAll,show replace Ix.var = id from funext identityIx]

private theorem motiveIndex {s : TypeSubst} (sort : s.sort = .motive) :
    Scope.Agree (s.under .index).familyMap (fun i k => liftFree k (s.familyMap i k)) s.slot 0 := by
  intro i k used
  simp [familyMap,lookup,under,sort,ErasedKind.kind]
  by_cases hit : i = s.slot
  · rw [used hit,if_pos hit,if_pos hit]
    rfl
  · simp [hit,motiveId,liftFree,ren,renAll,boundIndices_rename]

mutual
  private theorem constant {s : TypeSubst} (sort : s.sort = .motive) {a : Ty}
      (arity : a.arityOk s.slot 0) : s.act a = motives s.familyMap a := by
    cases a with
    | tvar => simp [act,lookup,sort,motives]
    | motive i xs =>
      by_cases same : i = s.slot
      · obtain rfl := List.eq_nil_of_length_eq_zero (of_decide_eq_true arity same)
        simp [act,motives,familyMap,lookup,same,sort]
      · simp [act,motives,familyMap,lookup,same,sort,instMany,Index.map,motiveId,mixed,boundIndices_replace]
    | family j xs => exact congrArg (Ty.family j) (constantArgs sort arity)
    | pi q b =>
      have h := constant (s:=s.under .index) sort (a:=b) (by
        simpa [under,sort,ErasedKind.kind] using arity)
      exact congrArg (Ty.pi q) (h.trans (Scope.motives_congr_at arity (motiveIndex sort)))
    | allTy b =>
      have h := constant (s:=s.under .typeVar) sort (a:=b) (by simpa [under,sort,ErasedKind.kind] using arity)
      rw [motiveTy] at h
      exact congrArg Ty.allTy h
    | allMotive k b =>
      have h := constant (s:=s.under .motive) sort (a:=b) (by
        simpa [under,sort,ErasedKind.kind] using arity)
      rw [motiveNext] at h
      exact congrArg (Ty.allMotive k) h
    | arr _ a b | both a b =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp arity
      simp only [act,motives,constant sort (a:=a) left,constant sort (a:=b) right]
    | neg b => exact congrArg Ty.neg (constant sort (a:=b) arity)
    | _ => rfl
  termination_by structural a

  private theorem constantArgs {s : TypeSubst} (sort : s.sort = .motive) {xs : Args}
      (arity : xs.arityOk s.slot 0) : s.args xs = xs.motives s.familyMap := by
    cases xs with
    | nil => rfl
    | nat x xs => exact congrArg (Args.nat x) (constantArgs sort (xs:=xs) arity)
    | ty a xs =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp arity
      simp only [args,Args.motives,constant sort (a:=a) left,constantArgs sort (xs:=xs) right]
  termination_by structural xs
end

theorem motive_zero (a : Ty) {b : Ty} (ok : b.arityOk 0 0) :
    (TypeSubst.mk .motive 0 a).act b = instMotive b a := by
  rw [constant (s:=⟨.motive,0,a⟩) rfl ok]
  have h : (TypeSubst.mk .motive 0 a).familyMap = Core.cons (fun _ => a) motiveId := by
    funext i k; cases i <;> rfl
  rw [h]; rfl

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

mutual
  theorem normal_act (s : TypeSubst) (a) : normal (s.act (normal a)) = normal (s.act a) := by
    cases a with
    | motive i xs =>
      simp only [normal,act,lookup]
      split
      · split <;> simp [normal,Function.comp_def,Ix.normal_idem]
      · simp [normal,Function.comp_def,Ix.normal_idem]
    | family _ xs => exact congrArg (Ty.family _) (normal_args s xs)
    | arr _ a b => rw [normal,arrow_image,normal_act s a,normal_act s b]; rfl
    | pi _ b => exact congrArg (Ty.pi _) (normal_act (s.under .index) b)
    | allTy b => exact congrArg Ty.allTy (normal_act (s.under .typeVar) b)
    | allMotive _ b => exact congrArg (Ty.allMotive _) (normal_act (s.under .motive) b)
    | both a b => simp only [normal,act,normal_act s a,normal_act s b]
    | neg a => exact congrArg Ty.neg (normal_act s a)
    | lt | ne => simp [act,normal,Ix.normal_idem]
    | _ => rfl
  termination_by structural a
  theorem normal_args (s : TypeSubst) (xs) : (s.args xs.normal).normal = (s.args xs).normal := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [Args.normal,args,Ix.normal_idem,normal_args s xs]
    | ty a xs => simp only [Args.normal,args,normal_act s a,normal_args s xs]
  termination_by structural xs
end

#print axioms type_zero
#print axioms motive_zero
#print axioms arrow_convert
#print axioms normal_act
end No.Index.TypeSubst
