import IndexParameter

/- Erased substitution through dependent products. Track the slot
   being removed separately from the term used at that slot. All
   indices in the remaining telescope keep their own sort. -/
namespace No.Index.TypeSubst

theorem slot_shift (s : TypeSubst) (j : Kind) (k : ErasedKind) (i : Nat) :
    slotAt (s.under j) k (Renaming.insert j k.kind i) =
      (slotAt s k i).map (Renaming.insert j k.kind) := by
  by_cases same : s.sort = k
  · by_cases here : k.kind = j
    · subst j
      simp only [under,slotAt,Renaming.insert,same,if_true,Nat.succ.injEq,Nat.succ_lt_succ_iff]
      split
      · rfl
      next ne =>
        split
        · rfl
        next ge =>
          simp only [Option.map_some]
          congr 1
          omega
    · simp [slotAt,under,Renaming.insert,same,here,Ne.symm here]
  · simp [slotAt,under,same]

theorem slot_zero (s : TypeSubst) (k : ErasedKind) :
    slotAt (s.under k.kind) k 0 = some 0 := by
  by_cases same : s.sort = k <;> simp [slotAt,under,same]

theorem slot_outer {j : Kind} (s : TypeSubst) (k) (h : k.kind ≠ j) (i) :
    slotAt (s.under j) k i = slotAt s k i := by
  simpa [Renaming.insert,h] using slot_shift s j k i

theorem slot_next (s : TypeSubst) (k : ErasedKind) (i) :
    slotAt (s.under k.kind) k (i+1) = (slotAt s k i).map Nat.succ := by
  simpa [Renaming.insert] using slot_shift s k.kind k i

private structure Moves (s t : TypeSubst) (ρ : Renaming) : Prop where
  argument : ∀ n, t.family n = renAll (liftMany n (ρ .index)) (ρ .typeVar) (ρ .motive) (s.family n)
  position : ∀ k i, slotAt t k (ρ k.kind i) = (slotAt s k i).map (ρ k.kind)

private theorem Moves.under {s t ρ} (ok : Moves s t ρ) (j : Kind) :
    Moves (s.under j) (t.under j) (ρ.under j) := by
  constructor
  · intro n
    simp only [TypeSubst.under,ok.argument,Renaming.ty,protect,renAll_comp,↓reduceIte,liftMany_comp]
    cases j <;> rfl
  intro k i
  by_cases hit : k.kind = j
  · subst j
    simp only [Renaming.under,if_true]
    cases i with
    | zero => rw [Core.liftIndex,slot_zero,slot_zero]; rfl
    | succ i =>
      rw [Core.liftIndex,slot_next,slot_next,ok.position,Option.map_map,Option.map_map]
      rfl
  · rw [slot_outer t k hit,slot_outer s k hit,Renaming.under,if_neg hit,ok.position]

mutual
  private theorem ren_act {s t ρ} (ok : Moves s t ρ) (b : Ty) :
      t.act (ρ.ty b) = ρ.ty (s.act b) := by
    cases b with
    | tvar i =>
      have pos := ok.position .typeVar i
      simp only [ErasedKind.kind] at pos
      rw [Renaming.ty,renAll,act,act,typeMap,typeMap,pos]
      cases slotAt s .typeVar i with
      | none => exact ok.argument 0
      | some => rfl
    | motive i xs =>
      have pos := ok.position .motive i
      simp only [ErasedKind.kind] at pos
      rw [Renaming.ty,renAll,act,act,pos]
      cases slotAt s .motive i with
      | none =>
        simp only [Option.map_none,List.length_map,ok.argument]
        exact instMany_rename ..
      | some => rfl
    | family i xs => exact congrArg (Ty.family i) (ren_args ok xs)
    | pi q b => exact congrArg (Ty.pi q) (ren_act (ok.under .index) b)
    | allTy b => exact congrArg Ty.allTy (ren_act (ok.under .typeVar) b)
    | allMotive k b => exact congrArg (Ty.allMotive k) (ren_act (ok.under .motive) b)
    | arr _ a b | both a b =>
      have l := ren_act ok a
      have r := ren_act ok b
      simp only [Renaming.ty,renAll,act] at l r ⊢
      rw [l,r]
    | neg a => exact congrArg Ty.neg (ren_act ok a)
    | _ => rfl
  termination_by structural b

  private theorem ren_args {s t ρ} (ok : Moves s t ρ) (xs : Args) :
      t.args (xs.renAll (ρ .index) (ρ .typeVar) (ρ .motive)) =
        (s.args xs).renAll (ρ .index) (ρ .typeVar) (ρ .motive) := by
    cases xs with
    | nil => rfl
    | nat x xs => exact congrArg (Args.nat (ρ.ix x)) (ren_args ok xs)
    | ty a xs =>
      have eq := ren_act ok a
      simp only [Renaming.ty] at eq
      simp only [Args.renAll,args,eq,ren_args ok xs]
  termination_by structural xs
end

private theorem shift (s : TypeSubst) (k : Kind) (b) :
    (s.under k).act ((Renaming.insert k).ty b) = (Renaming.insert k).ty (s.act b) :=
  ren_act ⟨fun _ => rfl,slot_shift s k⟩ b

theorem shift_index (s : TypeSubst) (b) :
    (s.under .index).act (weaken b) = weaken (s.act b) := shift s .index b

theorem shift_type (s : TypeSubst) (b) :
    (s.under .typeVar).act (weakenTy b) = weakenTy (s.act b) := shift s .typeVar b

theorem shift_motive (s : TypeSubst) (b) :
    (s.under .motive).act (weakenMotive b) = weakenMotive (s.act b) := shift s .motive b

#print axioms shift_index
#print axioms shift_type
#print axioms shift_motive

private theorem slots_under {s t k} (same : ∀ i, slotAt s k i = slotAt t k i) (j i) :
    slotAt (s.under j) k i = slotAt (t.under j) k i := by
  by_cases h : k.kind = j
  · subst j
    cases i with
    | zero => rw [slot_zero,slot_zero]
    | succ i => rw [slot_next,slot_next,same]
  · rw [slot_outer s k h,slot_outer t k h,same]

theorem under_type (s : TypeSubst) : (s.under .typeVar).family = weakenTy ∘ s.family := by
  funext n
  simp [under,protect,Renaming.ty,Renaming.insert,liftMany_id,weakenTy,ren]

theorem under_motive (s : TypeSubst) : (s.under .motive).family = weakenMotive ∘ s.family := by
  funext n
  simp [under,protect,Renaming.ty,Renaming.insert,liftMany_id,weakenMotive]

theorem under_index (s : TypeSubst) : (s.under .index).family =
    fun k => liftFree k (s.family k) := rfl

-- The ordinary instantiation square follows from the supplied
-- argument, the surviving motive slots and type-variable lookup.
private structure Mixed (s t : TypeSubst) (σ : Nat → Ix) (τ υ : Nat → Ty) : Prop where
  arg : s.family = liftFamily σ υ t.family
  slots : ∀ i, slotAt s .motive i = slotAt t .motive i
  vars : ∀ i, s.act (τ i) = mixed σ υ (t.act (.tvar i))

variable {s t : TypeSubst} {σ : Nat → Ix} {τ υ : Nat → Ty}

private theorem Mixed.index (h : Mixed s t σ τ υ) :
    Mixed (s.under .index) (t.under .index) (lift σ) (weaken ∘ τ) (weaken ∘ υ) := by
  refine ⟨?_,slots_under h.slots _,?_⟩
  · rw [under_index,under_index,liftFamily_ix,h.arg]
  · intro i
    change (s.under .index).act (weaken (τ i)) =
      mixed _ _ ((t.under .index).act (weaken (.tvar i)))
    rw [shift_index,shift_index,mixed_weaken,h.vars]

private theorem fresh (s : TypeSubst) : (s.under .typeVar).act (.tvar 0) = .tvar 0 := by
  have atZero : slotAt (s.under .typeVar) .typeVar 0 = some 0 := slot_zero s .typeVar
  rw [act,typeMap,atZero]
  rfl

private theorem Mixed.type (h : Mixed s t σ τ υ) :
    Mixed (s.under .typeVar) (t.under .typeVar) σ
      (Core.cons (.tvar 0) (weakenTy ∘ τ)) (Core.cons (.tvar 0) (weakenTy ∘ υ)) := by
  refine ⟨?_,slots_under h.slots _,?_⟩
  · rw [under_type,under_type,liftFamily_ty,h.arg]
  · rintro (_|i)
    · rw [Core.cons,fresh,fresh]; rfl
    · change (s.under .typeVar).act (weakenTy (τ i)) =
        mixed _ _ ((t.under .typeVar).act (weakenTy (.tvar i)))
      rw [shift_type,shift_type,mixed_weakenTy,h.vars]

private theorem Mixed.motive (h : Mixed s t σ τ υ) :
    Mixed (s.under .motive) (t.under .motive) σ (weakenMotive ∘ τ) (weakenMotive ∘ υ) := by
  refine ⟨?_,slots_under h.slots _,?_⟩
  · rw [under_motive,under_motive,liftFamily_motive,h.arg]
  · intro i
    change (s.under .motive).act (weakenMotive (τ i)) =
      mixed _ _ ((t.under .motive).act (weakenMotive (.tvar i)))
    rw [shift_motive,shift_motive,mixed_weakenMotive,h.vars]

mutual
  private theorem Mixed.ty {s t σ τ υ} (h : Mixed s t σ τ υ) (b : Ty) :
      s.act (mixed σ τ b) = mixed σ υ (t.act b) := by
    cases b with
    | tvar i => exact h.vars i
    | motive i xs =>
      rw [mixed,act,act,h.slots]
      cases slotAt t .motive i with
      | none =>
        simp only [List.length_map,h.arg]
        exact (instMany_mixed ..).symm
      | some => rfl
    | family k xs => exact congrArg (Ty.family k) (Mixed.fields h xs)
    | pi q b => exact congrArg (Ty.pi q) (Mixed.ty h.index b)
    | allTy b => exact congrArg Ty.allTy (Mixed.ty h.type b)
    | allMotive k b => exact congrArg (Ty.allMotive k) (Mixed.ty h.motive b)
    | arr _ a b | both a b => simp only [act,mixed,Mixed.ty h a,Mixed.ty h b]
    | neg b => exact congrArg Ty.neg (Mixed.ty h b)
    | _ => rfl
  termination_by structural b
  private theorem Mixed.fields {s t σ τ υ} (h : Mixed s t σ τ υ) (xs : Args) :
      s.args (xs.mixed σ τ) = (t.args xs).mixed σ υ := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [args,Args.mixed,Mixed.fields h xs]
    | ty a xs => simp only [args,Args.mixed,Mixed.ty h a,Mixed.fields h xs]
  termination_by structural xs
end

private theorem at_many (s : TypeSubst) (b : Ty) (xs : List Ix) :
    s.act (instMany b xs) = instMany ((s.underMany xs.length).act b) xs := by
  have arg : s.arg = instMany (s.underMany xs.length).arg xs :=
    (instMany_weaken s.arg xs).symm
  apply Mixed.ty (σ:=extend xs Ix.var) (τ:=Ty.tvar) (υ:=Ty.tvar)
  refine ⟨(liftFamily_cancel xs s.family).symm,fun _ => rfl,?_⟩
  intro i
  rw [act,act,typeMap,typeMap]
  have eq : slotAt (s.underMany xs.length) .typeVar i = slotAt s .typeVar i := rfl
  rw [eq]
  cases slotAt s .typeVar i with
  | none => exact arg
  | some => rfl

theorem at_index (s : TypeSubst) (b x) :
    s.act (inst b x) = inst ((s.under .index).act b) x := by
  have eq : s.underMany 1 = s.under .index := by
    cases s with | mk k slot a => cases k <;> rfl
  simpa only [List.length_singleton,eq,instMany_single] using at_many s b [x]

theorem at_type (s : TypeSubst) (b a) :
    s.act (instTy b a) = instTy ((s.under .typeVar).act b) (s.act a) := by
  apply Mixed.ty (σ:=Ix.var) (τ:=Core.cons a Ty.tvar) (υ:=Core.cons (s.act a) Ty.tvar)
  refine ⟨?_,
    fun i => (slot_outer s .motive (j:=.typeVar) (by decide) i).symm,?_⟩
  · rw [under_type]
    exact funext fun k => (liftTy_cancel k (s.act a) (s.family k)).symm
  rintro (_|i)
  · rw [fresh]; rfl
  · change s.act (.tvar i) = instTy ((s.under .typeVar).act (weakenTy (.tvar i))) (s.act a)
    rw [shift_type,instTy_weakenTy]

#print axioms at_index
#print axioms at_type

private theorem protect_argument (s : TypeSubst) (j : Kind) (n : Nat) :
    Moves (s.underMany n) ((s.under j).underMany n) (protect j n) := by
  constructor
  · intro k
    have commute (i : Nat) :
        liftMany n (Renaming.insert j .index) (i+n) = Renaming.insert j .index i + n := by
      induction n with
      | zero => rfl
      | succ _ ih => exact congrArg Nat.succ ih
    have eq : liftMany n (Renaming.insert j .index) ∘ (· + n) =
        (· + n) ∘ Renaming.insert j .index := funext commute
    simp only [underMany,under,Renaming.ty,renAll_comp,protect,if_true,liftMany_comp,eq]
    rfl
  · intro k i
    cases k <;> exact slot_shift s j _ i

private structure Lifted (j : Kind) (π π' : MotiveSub) : Prop where
  outer : ∀ i n, π' (Renaming.insert j .motive i) n = (protect j n).ty (π i n)
  bound : j = .motive → ∀ n, π' 0 n = motiveId 0 n

private theorem Lifted.index (π : MotiveSub) :
    Lifted .index π (fun i n => liftFree n (π i n)) :=
  ⟨fun _ _ => rfl,by simp⟩

private theorem Lifted.type (π : MotiveSub) :
    Lifted .typeVar π (fun i n => weakenTy (π i n)) := by
  refine ⟨?_,by simp⟩
  intro i n
  simp [protect,Renaming.ty,Renaming.insert,liftMany_id,weakenTy,ren]

private theorem Lifted.motive (π : MotiveSub) :
    Lifted .motive π (Core.cons (motiveId 0) (fun i n => weakenMotive (π i n))) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro i n
  simp [protect,Renaming.ty,Renaming.insert,liftMany_id,weakenMotive,Core.cons]

-- A motive occurrence is resolved at its actual arity n. If its
-- slot was removed by the erased substitution, read the supplied
-- family at that same width instead.
private structure Families (s t : TypeSubst) (π δ : MotiveSub) (slot width : Nat) : Prop where
  arg : s.family = liftMotives δ t.family
  slots : ∀ i, slotAt s .typeVar i = slotAt t .typeVar i
  read : ∀ i n, (i = slot → n = width) →
    (s.underMany n).act (π i n) =
      ((slotAt t .motive i).map (fun k => δ k n)).getD (s.family n)

private theorem Families.under {π δ π' δ' slot width j} (h : Families s t π δ slot width)
    (l : Lifted j π π') (r : Lifted j δ δ')
    (moved : (s.under j).family = liftMotives δ' (t.under j).family) :
    Families (s.under j) (t.under j) π' δ' (Renaming.insert j .motive slot) width := by
  refine ⟨moved,slots_under h.slots _,?_⟩
  have old (i n) (hit : i = slot → n = width) :
      ((s.under j).underMany n).act (π' (Renaming.insert j .motive i) n) =
      ((slotAt (t.under j) .motive (Renaming.insert j .motive i)).map
        (fun k => δ' k n)).getD ((s.under j).family n) := by
    have pos := slot_shift t j .motive i
    change slotAt (t.under j) .motive (Renaming.insert j .motive i) =
      (slotAt t .motive i).map (Renaming.insert j .motive) at pos
    rw [l.outer,ren_act (protect_argument s j n),h.read i n hit,pos]
    cases slotAt t .motive i with
    | none => rfl
    | some k => exact (r.outer k n).symm
  by_cases bind : j = .motive
  · subst j
    rintro (_|i) n hit
    · have zero (s : TypeSubst) : slotAt (s.under .motive) .motive 0 = some 0 :=
        slot_zero s .motive
      have many : slotAt ((s.under .motive).underMany n) .motive 0 = some 0 := zero s
      rw [l.bound rfl,zero,Option.map_some,Option.getD_some,r.bound rfl,motiveId,act,many]
    · exact old i n (fun eq => hit (congrArg Nat.succ eq))
  · intro i n hit
    simp only [Renaming.insert,if_neg (Ne.symm bind)] at old hit
    exact old i n hit

mutual
  private theorem Families.ty {s t π δ slot width} (h : Families s t π δ slot width)
      (b : Ty) (valid : b.arityOk slot width) :
      s.act (motives π b) = motives δ (t.act b) := by
    cases b with
    | tvar i =>
      rw [motives,act,act,typeMap,typeMap,h.slots]
      cases slotAt t .typeVar i with
      | none =>
        have eq := congrFun h.arg 0
        simp only [liftMotives,show (· + 0) = (id : Nat → Nat) from rfl,liftMany_id,renAll_id] at eq
        exact eq
      | some => rfl
    | motive i xs =>
      rw [motives,at_many,h.read i xs.length (of_decide_eq_true valid),act]
      cases slotAt t .motive i with
      | none =>
        simp only [Option.map_none,Option.getD_none,h.arg]
        exact (instMany_motives ..).symm
      | some => rfl
    | family k xs => exact congrArg (Ty.family k) (Families.fields h xs valid)
    | pi q b =>
      exact congrArg (Ty.pi q) (Families.ty (h.under (.index _) (.index _)
        (by rw [under_index,under_index,liftMotives_ix,h.arg])) b valid)
    | allTy b =>
      exact congrArg Ty.allTy (Families.ty (h.under (.type _) (.type _)
        (by rw [under_type,under_type,liftMotives_ty,h.arg])) b valid)
    | allMotive k b =>
      exact congrArg (Ty.allMotive k) (Families.ty (h.under (.motive _) (.motive _)
        (by rw [under_motive,under_motive,liftMotives_motive,h.arg])) b valid)
    | arr _ a b | both a b =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp valid
      simp only [act,motives,Families.ty h a l,Families.ty h b r]
    | neg b => exact congrArg Ty.neg (Families.ty h b valid)
    | _ => rfl
  termination_by structural b

  private theorem Families.fields {s t π δ slot width} (h : Families s t π δ slot width)
      (xs : Args) (valid : xs.arityOk slot width) :
      s.args (xs.motives π) = (t.args xs).motives δ := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [args,Args.motives,Families.fields h xs valid]
    | ty a xs =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp valid
      simp only [args,Args.motives,Families.ty h a l,Families.fields h xs r]
  termination_by structural xs
end

-- Applying the formal indices themselves restores the original
-- body, even when it has additional free natural variables.
private theorem formals (n : Nat) (p : Ty) :
    instMany (renAll (liftMany n (· + n)) id id p) (boundIndices n) = p := by
  apply mixed_ren (ν:=liftMany n (· + n)) (μ:=id) _ (fun _ => rfl)
  intro i
  have atSlot := extend_lift (boundIndices n) Ix.var (· + n)
  rw [boundIndices_length] at atSlot
  change (extend (boundIndices n) Ix.var ∘ liftMany n (· + n)) i = _
  rw [atSlot]
  by_cases localSlot : i < n
  · have lookup := extend_formals (boundIndices n) (Ix.var ∘ (· + n))
    rw [boundIndices_length] at lookup
    exact List.map_inj_left.mp lookup i (by simp [localSlot])
  · have outer := extend_outer (boundIndices n) (Ix.var ∘ (· + n)) (i-n)
    rw [boundIndices_length,Nat.sub_add_cancel (Nat.le_of_not_gt localSlot)] at outer
    simpa only [Function.comp_apply,Nat.sub_add_cancel (Nat.le_of_not_gt localSlot)] using outer

theorem at_motive (s : TypeSubst) {b : Ty} {k} (p : Ty) (h : b.arityOk 0 k) :
    s.act (instMotive b p) =
      instMotive ((s.under .motive).act b) ((s.underMany k).act p) := by
  unfold instMotive
  refine Families.ty ?_ b h
  refine ⟨?_,fun i => (slot_outer s .typeVar (j:=.motive) (by decide) i).symm,?_⟩
  · rw [under_motive,liftMotives_cancel]
  rintro (_|i) n hit
  · have zero : slotAt (s.under .motive) .motive 0 = some 0 := slot_zero s .motive
    rw [zero,hit rfl]
    rfl
  · have next : slotAt (s.under .motive) .motive (i+1) =
        (slotAt s .motive i).map Nat.succ := slot_next s .motive i
    have many : slotAt (s.underMany n) .motive i = slotAt s .motive i := rfl
    rw [Core.cons,motiveId,act,many,next]
    cases slotAt s .motive i with
    | some => rfl
    | none =>
      simp only [boundIndices_length,underMany]
      exact formals n (s.family n)

#print axioms at_motive

end No.Index.TypeSubst
