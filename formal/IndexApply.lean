import IndexNormal

/- A motive body carries its own natural telescope. Substitution
   beneath those formals must agree with substitution after applying
   the motive to the actual indices, including in open contexts. -/
namespace No.Index

def liftSub : Nat → (Nat → Ix) → Nat → Ix
  | 0,σ => σ
  | n+1,σ => lift (liftSub n σ)

def liftTy (n : Nat) := renAll (· + n) id id

private theorem under_cancel {σ : Nat → Ix} {ν : Nat → Nat}
    (h : ∀ i, σ (ν i) = Ix.var i) (n : Nat) :
    ∀ i, liftSub n σ (liftMany n ν i) = Ix.var i := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [liftSub,liftMany,Core.liftIndex,lift,ih]
      rfl

theorem liftTy_cancel (k : Nat) (x p : Ty) :
    mixed (liftSub k Ix.var) (liftTy k ∘ Core.cons x Ty.tvar) (weakenTy p) = p := by
  apply mixed_ren (ν:=id) (μ:=Nat.succ) _ (fun _ => rfl)
  have h := under_cancel (σ:=Ix.var) (ν:=id) (fun _ => rfl) k
  rw [liftMany_id] at h
  exact h

theorem replace_comp (σ τ : Nat → Ix) (x : Ix) :
    replace τ (replace σ x) = replace (replace τ ∘ σ) x := by
  induction x <;> simp_all [replace]

private theorem lift_after (σ τ : Nat → Ix) :
    replace (lift σ) ∘ lift τ = lift (replace σ ∘ τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp_apply,lift,shift,replace_comp]
    rfl

private theorem ix_identity (x : Ix) : replace (Ix.var ∘ id) x = x := by
  induction x <;> simp_all [replace]

theorem mixed_weakenTy (σ τ b) :
    mixed σ (Core.cons (.tvar 0) (weakenTy ∘ τ)) (weakenTy b) =
      weakenTy (mixed σ τ b) :=
  mixed_square (ν:=id) (ν':=id) (μ:=Nat.succ) (μ':=Nat.succ) (κ:=id)
    (fun _ => (ix_identity _).symm) (fun _ => rfl) b

theorem mixed_weakenMotive (σ τ b) :
    mixed σ (weakenMotive ∘ τ) (weakenMotive b) = weakenMotive (mixed σ τ b) :=
  mixed_square (ν:=id) (ν':=id) (μ:=id) (μ':=id) (κ:=Nat.succ)
    (fun _ => (ix_identity _).symm) (fun _ => rfl) b

mutual
  theorem mixed_comp (σ τ δ θ p) :
      mixed σ τ (mixed δ θ p) = mixed (replace σ ∘ δ) (mixed σ τ ∘ θ) p := by
    cases p with
    | base | tvar => rfl
    | family k xs => exact congrArg (Ty.family k) (args_mixed_comp σ τ δ θ xs)
    | lt | ne => simp only [mixed,replace_comp]
    | motive i xs =>
      have comp : replace σ ∘ replace δ = replace (replace σ ∘ δ) := funext (replace_comp δ σ)
      simp only [mixed,List.map_map,comp]
    | pi q b =>
      rw [mixed,mixed,mixed,mixed_comp _ _ _ _ b,lift_after]
      have h : mixed (lift σ) (weaken ∘ τ) ∘ (weaken ∘ θ) = weaken ∘ (mixed σ τ ∘ θ) :=
        funext fun _ => mixed_weaken ..
      rw [h]
    | allTy b =>
      rw [mixed,mixed,mixed,mixed_comp _ _ _ _ b]
      congr 2
      funext i
      cases i with
      | zero => rfl
      | succ i => exact mixed_weakenTy _ _ _
    | allMotive k b =>
      rw [mixed,mixed,mixed,mixed_comp _ _ _ _ b]
      have h : mixed σ (weakenMotive ∘ τ) ∘ (weakenMotive ∘ θ) =
          weakenMotive ∘ (mixed σ τ ∘ θ) := funext fun _ => mixed_weakenMotive ..
      rw [h]
    | arr _ a b | both a b => simp only [mixed,mixed_comp σ τ δ θ a,mixed_comp σ τ δ θ b]
    | neg a => exact congrArg Ty.neg (mixed_comp σ τ δ θ a)
  termination_by structural p

  theorem args_mixed_comp (σ τ δ θ xs) :
      Args.mixed σ τ (Args.mixed δ θ xs) = Args.mixed (replace σ ∘ δ) (mixed σ τ ∘ θ) xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.mixed,replace_comp,args_mixed_comp σ τ δ θ xs]
    | ty a xs => simp only [Args.mixed,mixed_comp σ τ δ θ a,args_mixed_comp σ τ δ θ xs]
  termination_by structural xs
end

-- Source arguments are added on the right, so the last argument
-- occupies slot zero. The ambient substitution follows the telescope.
theorem replace_liftSub (xs : List Ix) (σ : Nat → Ix) :
    replace (extend xs Ix.var) ∘ liftSub xs.length σ = extend xs σ := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil =>
    funext i
    exact ix_identity (σ i)
  | cons y ys ih =>
    rw [List.reverse_cons,extend_snoc,extend_snoc,List.length_append,List.length_singleton,liftSub]
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Function.comp_apply,lift,shift,replace_comp,Core.cons]
      exact congrFun ih i

theorem instMany_mixed (σ τ p) (xs : List Ix) :
    mixed σ τ (instMany p xs) =
      instMany (mixed (liftSub xs.length σ) (liftTy xs.length ∘ τ) p) (xs.map (replace σ)) := by
  unfold instMany map
  rw [mixed_comp,mixed_comp,extend_map]
  have ix := replace_liftSub (xs.map (replace σ)) σ
  rw [List.length_map] at ix
  have ty : mixed (extend (xs.map (replace σ)) Ix.var) Ty.tvar ∘ (liftTy xs.length ∘ τ) = τ := by
    funext i
    simpa only [Function.comp_apply,liftTy,instMany,map,ren,List.length_map] using
      instMany_weaken (τ i) (xs.map (replace σ))
  rw [ix,ty]
  rfl

#print axioms liftTy_cancel
#print axioms mixed_comp
#print axioms instMany_mixed

def liftFamily (σ τ) (p : Nat → Ty) :=
  fun k => mixed (liftSub k σ) (liftTy k ∘ τ) (p k)

theorem liftFamily_cancel (xs : List Ix) (p : Nat → Ty) :
    liftFamily (extend xs Ix.var) Ty.tvar
      (fun k => renAll (liftMany k (· + xs.length)) id id (p k)) = p := by
  funext k
  exact mixed_ren (ν:=liftMany k (· + xs.length)) (μ:=id)
    (under_cancel (extend_outer xs Ix.var) k) (fun _ => rfl) (p k)

theorem liftSub_cancel (k : Nat) (x : Ix) (p : Ty) :
    mixed (liftSub k (Core.cons x Ix.var)) (liftTy k ∘ Ty.tvar) (liftFree k p) = p :=
  congrFun (liftFamily_cancel [x] (fun _ => p)) k

#print axioms liftFamily_cancel
#print axioms liftSub_cancel

private theorem liftSub_free (σ : Nat → Ix) (n : Nat) :
    ∀ i, liftSub n (lift σ) (liftMany n Nat.succ i) =
      replace (Ix.var ∘ liftMany n Nat.succ) (liftSub n σ i) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftSub,liftMany,Core.liftIndex,lift,ih,shift,replace_comp]
      rfl

private theorem liftMany_outer (k : Nat) (ν : Nat → Nat) (i : Nat) :
    liftMany k ν (i+k) = ν i + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [liftMany,Nat.add_succ,Core.liftIndex,ih]
    rfl

theorem liftFamily_ix (σ τ p) :
    liftFamily (lift σ) (weaken ∘ τ) (fun k => liftFree k (p k)) =
      (fun k => liftFree k (liftFamily σ τ p k)) := by
  funext k
  apply mixed_square (ν:=liftMany k Nat.succ) (ν':=liftMany k Nat.succ)
    (μ:=id) (μ':=id) (κ:=id) (liftSub_free σ k)
  intro i
  have eq : liftMany k Nat.succ ∘ (· + k) = (· + k) ∘ Nat.succ :=
    funext (liftMany_outer k Nat.succ)
  simp only [Function.comp_apply,id_eq,liftTy,weaken,ren,renAll_comp,eq]

theorem liftFamily_ty (σ τ p) :
    liftFamily σ (Core.cons (.tvar 0) (weakenTy ∘ τ)) (weakenTy ∘ p) =
      weakenTy ∘ liftFamily σ τ p := by
  funext k
  have eq : liftTy k ∘ Core.cons (.tvar 0) (weakenTy ∘ τ) =
      Core.cons (.tvar 0) (weakenTy ∘ (liftTy k ∘ τ)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Function.comp_apply,Core.cons,liftTy,weakenTy,ren,renAll_comp]
      rfl
  unfold liftFamily
  rw [eq]
  exact mixed_weakenTy _ _ _

theorem liftFamily_motive (σ τ p) :
    liftFamily σ (weakenMotive ∘ τ) (weakenMotive ∘ p) = weakenMotive ∘ liftFamily σ τ p := by
  funext k
  have eq : liftTy k ∘ (weakenMotive ∘ τ) = weakenMotive ∘ (liftTy k ∘ τ) := by
    funext i
    simp only [Function.comp_apply,liftTy,weakenMotive,renAll_comp]
    rfl
  unfold liftFamily
  rw [eq]
  exact mixed_weakenMotive _ _ _

#print axioms liftFamily_ix
#print axioms liftFamily_ty
#print axioms liftFamily_motive

theorem liftSub_lt {n i : Nat} (σ : Nat → Ix) (h : i < n) :
    liftSub n σ i = Ix.var i := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [liftSub,lift,ih (Nat.lt_of_succ_lt_succ h)]
      rfl

theorem map_formals (σ : Nat → Ix) (k i : Nat) :
    map (liftSub k σ) (motiveId i k) = motiveId i k := by
  simp only [map,motiveId,mixed,boundIndices,List.map_map]
  apply congrArg (Ty.motive i)
  apply List.map_congr_left
  intro j hj
  rw [List.mem_reverse,List.mem_range] at hj
  exact liftSub_lt σ hj

theorem type_identity :
    Core.cons (.tvar 0) (weakenTy ∘ Ty.tvar) = Ty.tvar := by
  funext i
  cases i <;> rfl

-- Motive lookup substitutes at the occurrence's own arity. Transport
-- the ambient index map beneath exactly that many local parameters.
mutual
  theorem motives_map {σ : Nat → Ix} {π π' : MotiveSub}
      (ok : ∀ i k, map (liftSub k σ) (π' i k) = π i k) (b : Ty) :
      motives π (map σ b) = map σ (motives π' b) := by
    cases b with
    | base | tvar | lt | ne => rfl
    | family p xs => exact congrArg (Ty.family p) (args_motives_map ok xs)
    | motive i xs =>
      simp only [map,mixed,motives,List.length_map,instMany_mixed]
      rw [← ok i xs.length]
      rfl
    | pi q b =>
      apply congrArg (Ty.pi q)
      apply motives_map (σ:=lift σ)
      intro i k
      have natural := congrFun (liftFamily_ix σ Ty.tvar (π' i)) k
      change map (liftSub k (lift σ)) (liftFree k (π' i k)) =
        liftFree k (map (liftSub k σ) (π' i k)) at natural
      rw [natural,ok]
    | allTy b =>
      simp only [map,mixed,motives,type_identity]
      apply congrArg Ty.allTy
      apply motives_map (σ:=σ)
      intro i k
      have natural := mixed_weakenTy (liftSub k σ) Ty.tvar (π' i k)
      rw [type_identity] at natural
      rw [← ok i k]
      exact natural
    | allMotive k b =>
      apply congrArg (Ty.allMotive k)
      apply motives_map (σ:=σ)
      intro i n
      cases i with
      | zero => exact map_formals σ n 0
      | succ j =>
        change map (liftSub n σ) (weakenMotive (π' j n)) = weakenMotive (π j n)
        rw [← ok j n]
        exact mixed_weakenMotive _ Ty.tvar _
    | arr _ a b | both a b =>
      have l := motives_map ok a
      have r := motives_map ok b
      simp only [map,mixed,motives] at l r ⊢
      rw [l,r]
    | neg a => exact congrArg Ty.neg (motives_map ok a)
  termination_by structural b

  private theorem args_motives_map {σ : Nat → Ix} {π π' : MotiveSub}
      (ok : ∀ i k, map (liftSub k σ) (π' i k) = π i k) (xs : Args) :
      Args.motives π (xs.mixed σ Ty.tvar) = (xs.motives π').mixed σ Ty.tvar := by
    cases xs with
    | nil => rfl
    | nat _ xs => simp only [Args.mixed,Args.motives,args_motives_map ok xs]
    | ty a xs =>
      have h := motives_map ok a
      simp only [map] at h
      simp only [Args.mixed,Args.motives,h,args_motives_map ok xs]
  termination_by structural xs
end

theorem instMany_motives (π p) (xs : List Ix) :
    motives π (instMany p xs) =
      instMany (motives (fun i k => renAll (liftMany k (· + xs.length)) id id (π i k)) p) xs := by
  apply motives_map
  intro i k
  apply mixed_ren (ν:=liftMany k (· + xs.length)) (μ:=id)
  · exact under_cancel (extend_outer xs Ix.var) k
  · intro j; rfl

#print axioms instMany_motives

-- Ambient motives live outside the local index telescope. Each one
-- protects its own arguments while crossing the family's parameters.
def liftMotives (π : MotiveSub) (p : Nat → Ty) :=
  fun k => motives (fun i n => renAll (liftMany n (· + k)) id id (π i n)) (p k)

theorem liftMotives_ix (π : MotiveSub) (p : Nat → Ty) :
    liftMotives (fun i n => liftFree n (π i n)) (fun k => liftFree k (p k)) =
      (fun k => liftFree k (liftMotives π p k)) := by
  funext k
  apply motives_square (ν:=liftMany k Nat.succ) (μ:=id) (κ:=id) (κ':=id)
  intro i n
  have eq : liftMany k Nat.succ ∘ (· + k) = (· + k) ∘ Nat.succ :=
    funext (liftMany_outer k Nat.succ)
  simp only [id_eq,liftFree,ren,renAll_comp,liftMany_comp,eq]

theorem liftMotives_ty (π : MotiveSub) (p : Nat → Ty) :
    liftMotives (fun i n => weakenTy (π i n)) (weakenTy ∘ p) =
      weakenTy ∘ liftMotives π p := by
  funext k
  apply motives_square (ν:=id) (μ:=Nat.succ) (κ:=id) (κ':=id)
  intro i n
  simp only [id_eq,weakenTy,ren,renAll_comp,liftMany_id]
  rfl

theorem liftMotives_motive (π : MotiveSub) (p : Nat → Ty) :
    liftMotives (Core.cons (motiveId 0) (fun i n => weakenMotive (π i n))) (weakenMotive ∘ p) =
      weakenMotive ∘ liftMotives π p := by
  funext k
  apply motives_square (ν:=id) (μ:=id) (κ:=Nat.succ) (κ':=Nat.succ)
  intro i n
  simp only [Core.cons,weakenMotive,renAll_comp,liftMany_id]
  rfl

theorem liftMotives_cancel (x : Ty) (p : Nat → Ty) :
    liftMotives (Core.cons (fun _ => x) motiveId) (weakenMotive ∘ p) = p := by
  funext k
  apply motives_ren (κ:=Nat.succ)
  intro i n
  simp only [Core.cons,motiveId,renAll,id_eq,boundIndices_rename]

#print axioms liftMotives_ix
#print axioms liftMotives_ty
#print axioms liftMotives_motive
#print axioms liftMotives_cancel
end No.Index
