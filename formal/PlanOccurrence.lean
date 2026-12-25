import Index

/- Visit free natural occurrences in order, preserving repeats.
   Bound variables do not contribute positions. A type or motive
   binder leaves the natural namespace unchanged. -/
namespace No.Pattern.Occurrence
open Index

private def name (k i : Nat) := if i < k then none else some (i-k)

private def index (k : Nat) : Ix → List Nat → List Nat
  | .var i, tail => match name k i with
    | some n => n::tail
    | none => tail
  | .lit _, tail => tail
  | .add x y, tail | .mul x y, tail => index k x (index k y tail)

mutual
  private def collect (k : Nat) : Ty → List Nat → List Nat
    | .base _, tail | .tvar _, tail => tail
    | .family _ xs, tail => args k xs tail
    | .motive _ xs, tail => xs.foldr (index k) tail
    | .lt x y, tail | .ne x y, tail => index k x (index k y tail)
    | .pi _ b, tail => collect (k+1) b tail
    | .allTy b, tail | .allMotive _ b, tail | .neg b, tail => collect k b tail
    | .arr _ a b, tail | .both a b, tail => collect k a (collect k b tail)
  termination_by structural t _ => t

  private def args (k : Nat) : Args → List Nat → List Nat
    | .nil, tail => tail
    | .nat x xs, tail => index k x (args k xs tail)
    | .ty t xs, tail => collect k t (args k xs tail)
  termination_by structural xs _ => xs
end

def names (p : Ty) := collect 0 p []

private abbrev Lifts (k : Nat) (ν f : Nat → Nat) :=
  ∀ i, name k (ν i) = (name k i).map f

variable {k : Nat} {ν f : Nat → Nat}

private theorem under (h : Lifts k ν f) : Lifts (k+1) (Core.liftIndex ν) f := by
  intro i
  cases i with
  | zero => simp [name,Core.liftIndex]
  | succ i => simpa [name,Core.liftIndex] using h i

private theorem index_ren (ok : Lifts k ν f) (x : Ix) (tail) :
    index k (replace (Ix.var ∘ ν) x) (tail.map f) = (index k x tail).map f := by
  induction x generalizing tail with
  | var i =>
    simp only [replace,Function.comp_apply,index,ok i]
    cases name k i <;> rfl
  | lit => rfl
  | add _ _ ih jh | mul _ _ ih jh => simp [replace,index,jh,ih]

private theorem tuple_ren (ok : Lifts k ν f) (xs : List Ix) (tail) :
    (xs.map (replace (Ix.var ∘ ν))).foldr (index k) (tail.map f) =
      (xs.foldr (index k) tail).map f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih,index_ren ok]

mutual
  private theorem collect_ren (a : Ty) {k ν f τ κ} (ok : Lifts k ν f) (tail : List Nat) :
      collect k (renAll ν τ κ a) (tail.map f) = (collect k a tail).map f := by
    cases a with
    | base | tvar => rfl
    | family _ xs => exact args_ren xs ok _
    | motive => exact tuple_ren ok _ _
    | lt | ne => simp [renAll,collect,index_ren ok]
    | pi _ b => exact collect_ren b (under ok) _
    | allTy b | allMotive _ b | neg b => exact collect_ren b ok _
    | arr _ a b | both a b =>
      simp only [renAll,collect]
      rw [collect_ren b ok,collect_ren a ok]
  termination_by structural a

  private theorem args_ren (xs : Args) {k ν f τ κ} (ok : Lifts k ν f) (tail : List Nat) :
      args k (xs.renAll ν τ κ) (tail.map f) = (args k xs tail).map f := by
    cases xs with
    | nil => rfl
    | nat _ xs =>
      simp only [Args.renAll,args]
      rw [args_ren xs ok,index_ren ok]
    | ty a xs =>
      simp only [Args.renAll,args]
      rw [args_ren xs ok,collect_ren a ok]
  termination_by structural xs
end

theorem names_ren (f : Nat → Nat) (p : Ty) : names (ren f id p) = (names p).map f :=
  collect_ren p (k:=0) (ν:=f) (τ:=id) (κ:=id) (f:=f) (by intro i; simp [name]) []

#print axioms names_ren
end No.Pattern.Occurrence
