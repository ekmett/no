import Index

/- Measure the raw instance before constructing it. Each occurrence of
   a variable contributes the size and height of its entire argument.
   A binder shifts the appropriate table of dimensions, but shifting the
   other sort inside an argument leaves its dimensions unchanged. -/
namespace No.Index

private abbrev Size := Nat × Nat
private def leaf : Size := (1,1)
private def leaves : Nat → Size := fun _ => leaf
private def unarySize (x : Size) : Size := (x.1+1,x.2+1)
private def binarySize (x y : Size) : Size := (x.1+y.1+1,max x.2 y.2+1)

private def ixExtent (n : Nat → Size) : Ix → Size
  | .var i => n i
  | .lit _ => leaf
  | .add x y | .mul x y => binarySize (ixExtent n x) (ixExtent n y)

-- A family head has no row of its own. Every argument adds an
-- application to the preceding prefix, in source order.
mutual
  private def extent (n t : Nat → Size) : Ty → Size
    | .base _ => leaf
    | .tvar i => t i
    | .family _ xs => spine n t (0,0) xs
    | .lt x y | .ne x y => binarySize (ixExtent n x) (ixExtent n y)
    | .pi _ b => unarySize (extent (Core.cons leaf n) t b)
    | .allTy b => unarySize (extent n (Core.cons leaf t) b)
    | .arr _ a b | .both a b => binarySize (extent n t a) (extent n t b)
    | .neg a => unarySize (extent n t a)
  private def spine (n t : Nat → Size) (acc : Size) : Args → Size
    | .nil => acc
    | .nat x xs => spine n t (binarySize acc (ixExtent n x)) xs
    | .ty a xs => spine n t (binarySize acc (extent n t a)) xs
end

def Ix.dimensions (x : Ix) : Nat × Nat := ixExtent leaves x
def dimensions (a : Ty) : Nat × Nat := extent leaves leaves a

private theorem leaf_lift : Core.cons leaf leaves = leaves := by
  funext i; cases i <;> rfl

private theorem ix_ren (ν : Nat → Nat) (x : Ix) :
    ixExtent leaves (replace (Ix.var ∘ ν) x) = ixExtent leaves x := by
  induction x <;> simp_all [replace,ixExtent,leaves]

mutual
  private theorem size_ren (ν τ a) :
      extent leaves leaves (ren ν τ a) = extent leaves leaves a := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact spine_ren ν τ (0,0) xs
    | lt | ne => simp only [ren,extent,ix_ren]
    | pi _ b | allTy b => simp only [ren,extent,leaf_lift,size_ren _ _ b]
    | arr _ a b | both a b => simp only [ren,extent,size_ren ν τ a,size_ren ν τ b]
    | neg a => exact congrArg unarySize (size_ren ν τ a)
  termination_by structural a

  private theorem spine_ren (ν τ acc xs) :
      spine leaves leaves acc (Args.ren ν τ xs) = spine leaves leaves acc xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.ren,spine,ix_ren,spine_ren ν τ _ xs]
    | ty a xs => simp only [Args.ren,spine,size_ren ν τ a,spine_ren ν τ _ xs]
  termination_by structural xs
end

private theorem ix_mixed (σ x) :
    ixExtent leaves (replace σ x) = ixExtent (Ix.dimensions ∘ σ) x := by
  induction x <;> simp_all [ixExtent,replace,Ix.dimensions]

private theorem size_lift (σ : Nat → Ix) :
    Ix.dimensions ∘ lift σ = Core.cons leaf (Ix.dimensions ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact ix_ren Nat.succ (σ i)

private theorem size_weaken (τ : Nat → Ty) :
    dimensions ∘ (weaken ∘ τ) = dimensions ∘ τ :=
  funext fun i => size_ren Nat.succ id (τ i)

private theorem size_lift_ty (τ : Nat → Ty) :
    dimensions ∘ Core.cons (.tvar 0) (weakenTy ∘ τ) = Core.cons leaf (dimensions ∘ τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact size_ren id Nat.succ (τ i)

mutual
  private theorem size_mixed (σ τ a) :
      extent leaves leaves (mixed σ τ a) = extent (Ix.dimensions ∘ σ) (dimensions ∘ τ) a := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact spine_mixed σ τ (0,0) xs
    | lt | ne => simp only [mixed,extent,ix_mixed]
    | pi _ b => simp only [mixed,extent,leaf_lift,size_mixed _ _ b,size_lift,size_weaken]
    | allTy b => simp only [mixed,extent,leaf_lift,size_mixed _ _ b,size_lift_ty]
    | arr _ a b | both a b => simp only [mixed,extent,size_mixed σ τ a,size_mixed σ τ b]
    | neg a => exact congrArg unarySize (size_mixed σ τ a)
  termination_by structural a

  private theorem spine_mixed (σ τ acc xs) :
      spine leaves leaves acc (Args.mixed σ τ xs) =
        spine (Ix.dimensions ∘ σ) (dimensions ∘ τ) acc xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.mixed,spine,ix_mixed,spine_mixed σ τ _ xs]
    | ty a xs => simp only [Args.mixed,spine,size_mixed σ τ a,spine_mixed σ τ _ xs]
  termination_by structural xs
end

private def fitsSize (d : Size) := decide (d.1 ≤ 32768 ∧ d.2 ≤ 256)

def inBounds (a : Ty) := fitsSize (dimensions a)
def fitsNat (body : Ty) (x : Ix) :=
  fitsSize (extent (Core.cons x.dimensions leaves) leaves body)
def fitsType (body arg : Ty) :=
  fitsSize (extent leaves (Core.cons (dimensions arg) leaves) body)

theorem inBounds_iff (a : Ty) : inBounds a = true ↔
    (dimensions a).1 ≤ 32768 ∧ (dimensions a).2 ≤ 256 := by
  simp [inBounds,fitsSize]

theorem fitsNat_iff (body : Ty) (x : Ix) : fitsNat body x = true ↔
    (dimensions (inst body x)).1 ≤ 32768 ∧ (dimensions (inst body x)).2 ≤ 256 := by
  have update : Ix.dimensions ∘ Core.cons x Ix.var = Core.cons x.dimensions leaves := by
    funext i; cases i <;> rfl
  rw [←inBounds_iff,inBounds,inst,map,dimensions,size_mixed,update]
  rfl

theorem fitsType_iff (body arg : Ty) : fitsType body arg = true ↔
    (dimensions (instTy body arg)).1 ≤ 32768 ∧ (dimensions (instTy body arg)).2 ≤ 256 := by
  have update : dimensions ∘ Core.cons arg Ty.tvar = Core.cons (dimensions arg) leaves := by
    funext i; cases i <;> rfl
  rw [←inBounds_iff,inBounds,instTy,dimensions,size_mixed,update]
  rfl

-- Equal size does not imply equal depth for an ordered family spine.
#guard dimensions (.family 0 (.ty (.neg (.base .nat)) (.nat (.lit 0) .nil))) == (5,4)
#guard dimensions (.family 0 (.nat (.lit 0) (.ty (.neg (.base .nat)) .nil))) == (5,3)

private def sumTree : Nat → Ix
  | 0 => .lit 0
  | n+1 => let x := sumTree n; .add x x

private def tower : Nat → Ty
  | 0 => .base .nat
  | n+1 => .neg (tower n)

-- Count both occurrences before folding arithmetic. At depth 13 a
-- complete binary tree has 16,383 nodes. Two copies and two operators fit.
private def twice := Ty.neg (.lt (.var 0) (.var 0))
#guard fitsNat twice (sumTree 13)
#guard !fitsNat (.neg twice) (sumTree 13)
#guard fitsType (.pi .one (.tvar 0)) (tower 254)
#guard !fitsType (.pi .one (.tvar 0)) (tower 255)
#guard inBounds (tower 255)
#guard !inBounds (tower 256)
#guard fitsType (.allTy (.tvar 0)) (tower 255)
#guard !fitsType (.allTy (.tvar 1)) (tower 255)

#print axioms size_mixed
#print axioms fitsNat_iff
#print axioms fitsType_iff
#print axioms inBounds_iff
end No.Index
