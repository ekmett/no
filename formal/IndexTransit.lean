import IndexApply
import IndexScope

/-! Natural substitution through the three distinct applications.
The equations are on raw types, before any arithmetic conversion. -/
namespace No.Index

theorem map_inst (σ : Nat → Ix) (b : Ty) (x : Ix) :
    map σ (inst b x) = inst (map (lift σ) b) (replace σ x) :=
  instMany_mixed σ Ty.tvar b [x]

theorem map_instTy (σ : Nat → Ix) (b a : Ty) :
    map σ (instTy b a) = instTy (map σ b) (map σ a) := by
  unfold map instTy
  rw [mixed_comp,mixed_comp]
  have ix : replace Ix.var ∘ σ = σ := replace_liftSub [] σ
  have ty : mixed σ Ty.tvar ∘ Core.cons a Ty.tvar = Core.cons (mixed σ Ty.tvar a) Ty.tvar := by
    funext i
    cases i <;> rfl
  rw [ix,ty]
  rfl

theorem map_arrow (σ : Nat → Ix) (q : Kernel.Grade) (a b : Ty) :
    map σ (arrow q a b) = arrow q (map σ a) (map σ b) := by
  have test : (map σ a = .base .nat) ↔ a = .base .nat := by
    cases a <;> simp [map,mixed]
  simp only [arrow,test]
  split
  · exact congrArg (Ty.pi q) (mixed_weaken σ Ty.tvar b)
  · rfl

mutual
  theorem map_arity (σ : Nat → Ix) (a : Ty) (i k : Nat) :
      (map σ a).arityOk i k = a.arityOk i k := by
    cases a with
    | motive => simp only [map,mixed,Ty.arityOk,List.length_map]
    | family _ xs => exact args_map_arity σ xs i k
    | pi _ b => exact map_arity (lift σ) b i k
    | allTy b =>
      rw [map,mixed,type_identity]
      exact map_arity σ b i k
    | allMotive _ b => exact map_arity σ b (i+1) k
    | arr _ a b | both a b =>
      have eq := congr (congrArg and (map_arity σ a i k)) (map_arity σ b i k)
      exact eq
    | neg b => exact map_arity σ b i k
    | _ => rfl
  termination_by structural a
  private theorem args_map_arity (σ : Nat → Ix) (xs : Args) (i k : Nat) :
      (xs.mixed σ Ty.tvar).arityOk i k = xs.arityOk i k := by
    cases xs with
    | nil => rfl
    | nat _ xs => exact args_map_arity σ xs i k
    | ty a xs =>
      have eq := congr (congrArg and (map_arity σ a i k)) (args_map_arity σ xs i k)
      exact eq
  termination_by structural xs
end

-- The formal index telescope local to a motive remains bound. Its
-- length is recovered at each occurrence using the arity check.
theorem map_instMotive (σ : Nat → Ix) {b : Ty} {k : Nat} (p : Ty)
    (arity : b.arityOk 0 k) :
    map σ (instMotive b p) = instMotive (map σ b) (map (liftSub k σ) p) := by
  let π := Core.cons (fun _ => p) motiveId
  unfold instMotive
  calc
    _ = motives (fun i n => map (liftSub n σ) (π i n)) (map σ b) :=
      (motives_map (σ:=σ) (π':=π) (fun _ _ => rfl) b).symm
    _ = _ := by
      apply Scope.motives_congr_at (i:=0) (k:=k) (by rwa [map_arity])
      intro i n same
      cases i with
      | zero => rw [same rfl]; rfl
      | succ i => exact map_formals σ n i

#print axioms map_inst
#print axioms map_instTy
#print axioms map_arrow
#print axioms map_arity
#print axioms map_instMotive

end No.Index
