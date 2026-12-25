import Index

/- Preserve every constructor and mark just one free natural. Moving
   under an index binder fixes the new position and shifts the older
   names. Type and motive binders keep their own lexical scopes. -/
namespace No.Pattern.Occurrence
open Index

def mark (i n : Nat) := if i = n then 0 else 1

abbrev present (i : Nat) (p : Ty) :=
  ren (mark i) id p ≠ ren (fun _ => 1) id p

private abbrev Keeps (f g h k : Nat → Nat) := ∀ i, f i = g i → h i = k i

variable {f g h k : Nat → Nat}

private theorem lifted (keep : Keeps f g h k) :
    Keeps (Core.liftIndex f) (Core.liftIndex g) (Core.liftIndex h) (Core.liftIndex k) := by
  rintro (_|i) eq
  · rfl
  · exact congrArg Nat.succ (keep i (Nat.succ.inj eq))

private theorem index (keep : Keeps f g h k) (a : Ix)
    (eq : replace (Ix.var ∘ f) a = replace (Ix.var ∘ g) a) :
    replace (Ix.var ∘ h) a = replace (Ix.var ∘ k) a := by
  induction a with
  | var i => exact congrArg Ix.var (keep i (Ix.var.inj eq))
  | lit => rfl
  | add _ _ l r | mul _ _ l r =>
    simp [replace] at eq ⊢
    exact ⟨l eq.1,r eq.2⟩

private theorem indices (keep : Keeps f g h k) (xs : List Ix)
    (eq : xs.map (replace (Ix.var ∘ f)) = xs.map (replace (Ix.var ∘ g))) :
    xs.map (replace (Ix.var ∘ h)) = xs.map (replace (Ix.var ∘ k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.cons.injEq] at eq ⊢
    exact ⟨index keep x eq.1,ih eq.2⟩

mutual
  private theorem type_eq (p : Ty) {f g h k τ κ : Nat → Nat} (keep : Keeps f g h k)
      (eq : renAll f τ κ p = renAll g τ κ p) : renAll h τ κ p = renAll k τ κ p := by
    cases p with
    | base | tvar => rfl
    | motive i xs => exact congrArg (Ty.motive (κ i)) (indices keep xs (Ty.motive.inj eq).2)
    | family i xs => exact congrArg (Ty.family i) (args_eq xs keep (Ty.family.inj eq).2)
    | lt a b | ne a b =>
      simp [renAll] at eq ⊢
      exact ⟨index keep a eq.1,index keep b eq.2⟩
    | pi q b => exact congrArg (Ty.pi q) (type_eq b (lifted keep) (Ty.pi.inj eq).2)
    | allTy b => exact congrArg Ty.allTy (type_eq b keep (Ty.allTy.inj eq))
    | allMotive n b => exact congrArg (Ty.allMotive n) (type_eq b keep (Ty.allMotive.inj eq).2)
    | arr _ a b | both a b =>
      simp [renAll] at eq ⊢
      exact ⟨type_eq a keep eq.1,type_eq b keep eq.2⟩
    | neg a => exact congrArg Ty.neg (type_eq a keep (Ty.neg.inj eq))
  termination_by structural p

  private theorem args_eq (xs : Args) {f g h k τ κ : Nat → Nat} (keep : Keeps f g h k)
      (eq : xs.renAll f τ κ = xs.renAll g τ κ) : xs.renAll h τ κ = xs.renAll k τ κ := by
    cases xs with
    | nil => rfl
    | nat x xs =>
      simp [Args.renAll] at eq ⊢
      exact ⟨index keep x eq.1,args_eq xs keep eq.2⟩
    | ty a xs =>
      simp [Args.renAll] at eq ⊢
      exact ⟨type_eq a keep eq.1,args_eq xs keep eq.2⟩
  termination_by structural xs
end

-- The equalities of names matter exactly where they occur.
theorem coarser {p : Ty} (eq : ren f id p = ren g id p)
    (keep : ∀ i, f i = g i → h i = k i) : ren h id p = ren k id p :=
  type_eq p keep eq

variable {p q : Ty} {x y : Nat}

theorem present_transfer (active : present x p)
    (matchAt : ren (mark x) id p = ren (mark y) id q) : present y q := by
  have blank := congrArg (ren (fun _ => 1) id) matchAt
  rw [ren_comp,ren_comp] at blank
  exact fun absent => active (matchAt.trans (absent.trans blank.symm))

theorem present_iff (matchAt : ren (mark x) id p = ren (mark y) id q) :
    present x p ↔ present y q :=
  ⟨fun active => present_transfer active matchAt, fun active => present_transfer active matchAt.symm⟩

theorem forced (active : present x p)
    (matchAt : ren (mark x) id p = ren (mark y) id q) (applied : ren f id p = q) :
    f x = y := by
  rw [← applied,ren_comp] at matchAt
  apply Decidable.byContradiction
  intro miss
  apply active
  apply coarser (g:=mark y ∘ f) matchAt
  intro i agree
  by_cases used : x = i
  · subst i
    simp [mark,Ne.symm miss] at agree
  · exact if_neg used

#print axioms coarser
#print axioms present_transfer
#print axioms present_iff
#print axioms forced
end No.Pattern.Occurrence
