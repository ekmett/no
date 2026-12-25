import IndexedUsage
import IndexNormal

/- Scope of indexed annotations under renaming and specialization.
   The same criterion applies to evidence reconstructed from a graph
   and to explicit conversions on the result of eliminating a product. -/
namespace No.Index.Scope

-- Lift successor under the binders of each kind. This renaming moves
-- exactly the free slots. Testing whether it fixes a type characterizes
-- scope and lets the substitution laws handle all three specializations.
def raise : Nat → Nat → Nat
  | 0 => Nat.succ
  | n+1 => Core.liftIndex (raise n)

theorem raise_eq (n i : Nat) : raise n i = i ↔ i < n := by
  induction n generalizing i with
  | zero => simp [raise]
  | succ n ih => cases i <;> simp [raise,Core.liftIndex,ih]

theorem ix_scope (n : Nat) (x : Ix) :
    x.fits n = true ↔ replace (Ix.var ∘ raise n) x = x := by
  induction x <;> simp_all [Ix.fits,replace,raise_eq]

theorem indices_scope (n : Nat) (xs : List Ix) :
    xs.all (Ix.fits n) = true ↔ xs.map (replace (Ix.var ∘ raise n)) = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.all_cons,Bool.and_eq_true,ix_scope,List.map_cons,
      List.cons.injEq,ih]

mutual
  theorem ty_scope (m u n : Nat) (a : Ty) :
      a.fitsIn m u n = true ↔ renAll (raise n) (raise u) (raise m) a = a := by
    cases a with
    | family k xs => simp only [Ty.fitsIn,renAll,args_scope m u n xs,Ty.family.injEq,true_and]
    | pi q b => simp only [Ty.fitsIn,renAll,ty_scope m u (n+1) b,raise,Ty.pi.injEq,true_and]
    | allTy b => simp only [Ty.fitsIn,renAll,ty_scope m (u+1) n b,raise,Ty.allTy.injEq]
    | allMotive k b => simp only [Ty.fitsIn,renAll,ty_scope (m+1) u n b,raise,Ty.allMotive.injEq,true_and]
    | arr q a b | both a b => simp [Ty.fitsIn,renAll,ty_scope m u n a,ty_scope m u n b]
    | neg a => simp only [Ty.fitsIn,renAll,ty_scope m u n a,Ty.neg.injEq]
    | motive i xs => simp only [Ty.fitsIn,renAll,Bool.and_eq_true,decide_eq_true_eq,
        indices_scope,Ty.motive.injEq,raise_eq]
    | _ => simp [Ty.fitsIn,renAll,raise_eq,ix_scope]
  termination_by structural a
  private theorem args_scope (m u n : Nat) (xs : Args) :
      xs.fitsIn m u n = true ↔ xs.renAll (raise n) (raise u) (raise m) = xs := by
    cases xs with
    | nil => simp [Args.fitsIn,Args.renAll]
    | nat x xs => simp [Args.fitsIn,Args.renAll,ix_scope,args_scope m u n xs]
    | ty a xs => simp [Args.fitsIn,Args.renAll,ty_scope m u n a,args_scope m u n xs]
  termination_by structural xs
end

theorem normal_fits {a : Ty} {m u n} (h : a.fitsIn m u n) : (normal a).fitsIn m u n := by
  apply (ty_scope ..).mpr
  rw [← normal_renAll,(ty_scope ..).mp h]

theorem weaken_fits {a : Ty} {m u n} (h : a.fitsIn m u n) : (weaken a).fitsIn m u (n+1) := by
  apply (ty_scope ..).mpr
  have e := congrArg weaken ((ty_scope ..).mp h)
  simp only [raise,weaken,ren,renAll_comp] at e ⊢
  exact e

theorem weakenTy_fits {a : Ty} {m u n} (h : a.fitsIn m u n) : (weakenTy a).fitsIn m (u+1) n := by
  apply (ty_scope ..).mpr
  have e := congrArg weakenTy ((ty_scope ..).mp h)
  simp only [raise,weakenTy,ren,renAll_comp] at e ⊢
  exact e

theorem weakenMotive_fits {a : Ty} {m u n} (h : a.fitsIn m u n) : (weakenMotive a).fitsIn (m+1) u n := by
  apply (ty_scope ..).mpr
  have e := congrArg weakenMotive ((ty_scope ..).mp h)
  simp only [raise,weakenMotive,renAll_comp] at e ⊢
  exact e

theorem arrow_fits {a b : Ty} {m u n} (q) (ha : a.fitsIn m u n) (hb : b.fitsIn m u n) :
    (arrow q a b).fitsIn m u n := by
  rw [arrow]
  split
  · exact weaken_fits hb
  · exact Bool.and_eq_true_iff.mpr ⟨ha,hb⟩

theorem raise_add (n k) : raise (n+k) = liftMany k (raise n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,raise,liftMany,ih]

theorem instMany_fits {b : Ty} {xs : List Ix} {m u n}
    (body : b.fitsIn m u (n+xs.length)) (args : ∀ x ∈ xs, x.fits n) :
    (instMany b xs).fitsIn m u n := by
  have closed := (ty_scope ..).mp body
  rw [raise_add] at closed
  have scopedArgs : xs.map (replace (Ix.var ∘ raise n)) = xs := by
    conv => rhs; rw [← List.map_id xs]
    exact List.map_congr_left fun x mem => (ix_scope ..).mp (args x mem)
  apply (ty_scope ..).mpr
  rw [← instMany_rename,closed,scopedArgs]

theorem inst_fits {b : Ty} {x : Ix} {m u n}
    (body : b.fitsIn m u (n+1)) (arg : x.fits n) : (inst b x).fitsIn m u n :=
  instMany_fits (xs:=[x]) body (by simpa using arg)

theorem instTy_fits {b a : Ty} {m u n}
    (body : b.fitsIn m (u+1) n) (arg : a.fitsIn m u n) : (instTy b a).fitsIn m u n := by
  have eq := mixed_square (σ:=Ix.var) (σ':=Ix.var) (ν:=raise n) (ν':=raise n)
    (μ:=raise (u+1)) (μ':=raise u) (κ:=raise m)
    (τ:=Core.cons a Ty.tvar) (τ':=Core.cons a Ty.tvar) (fun _ => rfl)
    (by intro i; cases i with
        | zero => exact ((ty_scope ..).mp arg).symm
        | succ i => rfl) b
  rw [(ty_scope ..).mp body] at eq
  exact (ty_scope ..).mpr eq.symm

-- A checked binder only observes its replacement at the declared arity.
-- The other slots are unconstrained and must therefore agree everywhere.
def Agree (π π' : MotiveSub) (i k : Nat) :=
  ∀ j l, (j = i → l = k) → π j l = π' j l

mutual
  theorem motives_congr_at {a : Ty} {π π' i k}
      (ok : a.arityOk i k) (same : Agree π π' i k) : motives π a = motives π' a := by
    cases a with
    | motive j xs =>
      exact congrArg (fun t => instMany t xs) (same j _ (of_decide_eq_true ok))
    | family p xs => exact congrArg (Ty.family p) (args_congr_at ok same)
    | pi q b =>
      apply congrArg (Ty.pi q)
      exact motives_congr_at (a:=b) ok (fun j l hit => congrArg (liftFree l) (same j l hit))
    | allTy b =>
      apply congrArg Ty.allTy
      exact motives_congr_at (a:=b) ok (fun j l hit => congrArg weakenTy (same j l hit))
    | allMotive arity b =>
      apply congrArg (Ty.allMotive arity)
      apply motives_congr_at (a:=b) (i:=i+1) (k:=k) ok
      rintro (_|j) l hit
      · rfl
      · exact congrArg weakenMotive (same j l fun e => hit (congrArg Nat.succ e))
    | arr _ a b | both a b =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      simp only [motives,motives_congr_at (a:=a) left same,motives_congr_at (a:=b) right same]
    | neg a => exact congrArg Ty.neg (motives_congr_at (a:=a) ok same)
    | _ => rfl
  termination_by structural a
  private theorem args_congr_at {xs : Args} {π π' i k}
      (ok : xs.arityOk i k) (same : Agree π π' i k) : xs.motives π = xs.motives π' := by
    cases xs with
    | nil => rfl
    | nat _ xs => exact congrArg (Args.nat _) (args_congr_at (xs:=xs) ok same)
    | ty a xs =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Args.motives,motives_congr_at (a:=a) left same,args_congr_at (xs:=xs) right same]
  termination_by structural xs
end

theorem instMotive_fits {b p : Ty} {m u n k} (ok : b.arityOk 0 k)
    (body : b.fitsIn (m+1) u n) (arg : p.fitsIn m u (n+k)) :
    (instMotive b p).fitsIn m u n := by
  let π := Core.cons (fun _ : Nat => p) motiveId
  let π' := Core.cons (fun l => renAll (liftMany l (raise n)) (raise u) (raise m) p) motiveId
  have eq := motives_square (π:=π) (π':=π') (ν:=raise n) (μ:=raise u)
    (κ:=raise (m+1)) (κ':=raise m) (by
      intro i l
      cases i with
      | zero => rfl
      | succ i => simp only [raise,Core.liftIndex,Core.cons,motiveId,renAll,boundIndices_rename,π,π']) b
  rw [(ty_scope ..).mp body] at eq
  apply (ty_scope ..).mpr
  exact eq.symm.trans (motives_congr_at ok (by
    rintro (_|j) l hit
    · rw [hit rfl]
      simpa only [raise_add] using (ty_scope ..).mp arg
    · rfl))

#print axioms instTy_fits
#print axioms instMotive_fits
#print axioms instMany_fits
#print axioms normal_fits
#print axioms inst_fits
end No.Index.Scope
