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

#print axioms instMany_fits
#print axioms normal_fits
#print axioms inst_fits
end No.Index.Scope
