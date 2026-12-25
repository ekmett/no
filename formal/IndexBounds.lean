import Index

/- Measure the raw instance before constructing it. Each occurrence of
   a variable contributes the size and height of its entire argument.
   For a unary motive we summarize the dependence of these dimensions
   on the distinguished natural argument once, before visiting uses. -/
namespace No.Index

-- Fixed nodes and height exclude the parameter. Depth counts the
-- parameter itself, with zero reserved for an unused parameter.
private structure Size where
  nodes : Nat
  height : Nat
  copies : Nat
  depth : Nat

private def empty : Size := ⟨0,0,0,0⟩
private def leaf : Size := ⟨1,1,0,0⟩
private def slot : Size := ⟨0,0,1,1⟩
private def leaves : Nat → Size := fun _ => leaf
private def under (d : Nat) := if d = 0 then 0 else d+1
private def unarySize (x : Size) : Size :=
  ⟨x.nodes+1,x.height+1,x.copies,under x.depth⟩
private def binarySize (x y : Size) : Size :=
  ⟨x.nodes+y.nodes+1,max x.height y.height+1,x.copies+y.copies,under (max x.depth y.depth)⟩
private def refs : Nat → Size → Size := fun _ => unarySize

-- Each copy costs all of x. The deepest copy and the deepest fixed
-- branch compete for the height. A constant motive discards x.
private def fill (p x : Size) : Size :=
  ⟨p.nodes + p.copies*x.nodes,
   max p.height (if p.depth = 0 then 0 else p.depth-1+x.height),
   p.copies*x.copies,
   if p.depth = 0 ∨ x.depth = 0 then 0 else p.depth-1+x.depth⟩

private theorem fill_leaf (x) : fill leaf x = leaf := by simp [leaf,fill]
private theorem fill_empty (x) : fill empty x = empty := by simp [empty,fill]
private theorem fill_slot (x) : fill slot x = x := by
  cases x; simp [slot,fill]; omega
private theorem fill_unary (p x) : fill (unarySize p) x = unarySize (fill p x) := by
  simp only [fill,unarySize,under,Size.mk.injEq]
  grind
private theorem fill_binary (a b x) :
    fill (binarySize a b) x = binarySize (fill a x) (fill b x) := by
  simp only [fill,binarySize,under,Size.mk.injEq,Nat.add_mul]
  have both : max a.depth b.depth = 0 ↔ a.depth = 0 ∧ b.depth = 0 := by omega
  simp only [both]
  by_cases ha : a.depth = 0 <;> by_cases hb : b.depth = 0 <;> by_cases hx : x.depth = 0 <;>
    simp [ha,hb,hx] <;> omega

private def ixExtent (n : Nat → Size) : Ix → Size
  | .var i => n i
  | .lit _ => leaf
  | .add x y | .mul x y => binarySize (ixExtent n x) (ixExtent n y)

-- A family head has no row of its own. Every argument adds an
-- application to the preceding prefix, in source order.
mutual
  private def extent (n t : Nat → Size) (m : Nat → Size → Size) : Ty → Size
    | .base _ => leaf
    | .tvar i => t i
    | .motive i x => m i (ixExtent n x)
    | .family _ xs => spine n t m empty xs
    | .lt x y | .ne x y => binarySize (ixExtent n x) (ixExtent n y)
    | .pi _ b => unarySize (extent (Core.cons leaf n) t m b)
    | .allTy b => unarySize (extent n (Core.cons leaf t) m b)
    | .allMotive b => unarySize (extent n t (Core.cons unarySize m) b)
    | .arr _ a b | .both a b => binarySize (extent n t m a) (extent n t m b)
    | .neg a => unarySize (extent n t m a)
  private def spine (n t : Nat → Size) (m : Nat → Size → Size) (acc : Size) : Args → Size
    | .nil => acc
    | .nat x xs => spine n t m (binarySize acc (ixExtent n x)) xs
    | .ty a xs => spine n t m (binarySize acc (extent n t m a)) xs
end

private def shape := extent leaves leaves refs
private def ixShape := ixExtent leaves
private def template := extent (Core.cons slot leaves) leaves refs
private def Size.pair (d : Size) := (d.nodes,d.height)
def Ix.dimensions (x : Ix) : Nat × Nat := (ixShape x).pair
def dimensions (a : Ty) : Nat × Nat := (shape a).pair

private theorem leaf_lift : Core.cons leaf leaves = leaves := by
  funext i; cases i <;> rfl

private theorem ref_lift : Core.cons unarySize refs = refs := by
  funext i; cases i <;> rfl

-- Constructor equations for the raw sizes reconstructed by event rows.
-- An application adds a single binary node to the preceding prefix,
-- even when that prefix starts at the implicit family head.
namespace Dimensions

abbrev Dim := Nat × Nat
def next (x : Dim) : Dim := (x.1+1,x.2+1)
def join (x y : Dim) : Dim := (x.1+y.1+1, max x.2 y.2+1)

def revArgs : List (Ix ⊕ Ty) → Dim
  | [] => (0,0)
  | .inl x :: xs => join (revArgs xs) x.dimensions
  | .inr a :: xs => join (revArgs xs) (dimensions a)

private theorem args (rev : List (Ix ⊕ Ty)) (xs : Args) :
    spine leaves leaves refs empty (rev.foldl (fun t x => match x with
      | .inl i => Args.nat i t
      | .inr a => Args.ty a t) xs) =
    spine leaves leaves refs (rev.foldr (fun x t => match x with
      | .inl i => binarySize t (ixShape i)
      | .inr a => binarySize t (shape a)) empty) xs := by
  induction rev generalizing xs with
  | nil => rfl
  | cons x rev ih => cases x <;> simp [ih,spine,shape,ixShape]

theorem family (p : Nat) (rev : List (Ix ⊕ Ty)) :
    dimensions (.family p (rev.foldl (fun t x => match x with
      | .inl i => Args.nat i t
      | .inr a => Args.ty a t) .nil)) = revArgs rev := by
  simp only [dimensions,shape,extent,args,spine]
  induction rev with
  | nil => rfl
  | cons x rev ih =>
    cases x <;> simp only [revArgs,← ih,List.foldr_cons] <;> rfl

theorem base (b) : dimensions (.base b) = (1,1) := rfl
theorem tvar (i) : dimensions (.tvar i) = (1,1) := rfl
theorem pi (q b) : dimensions (.pi q b) = next (dimensions b) := by
  simp only [dimensions,shape,extent,leaf_lift]; rfl
theorem allTy (b) : dimensions (.allTy b) = next (dimensions b) := by
  simp only [dimensions,shape,extent,leaf_lift]; rfl
theorem allMotive (b) : dimensions (.allMotive b) = next (dimensions b) := by
  simp only [dimensions,shape,extent,ref_lift]; rfl
theorem motive (i x) : dimensions (.motive i x) = next x.dimensions := rfl
theorem both (a b) : dimensions (.both a b) = join (dimensions a) (dimensions b) := rfl
theorem arrow (q a b) : dimensions (.arr q a b) = join (dimensions a) (dimensions b) := rfl
theorem sum (a b) : dimensions (either a b) =
    next (join (next (dimensions a)) (next (dimensions b))) := rfl
theorem add (a b) : Ix.dimensions (.add a b) = join a.dimensions b.dimensions := rfl
theorem mul (a b) : Ix.dimensions (.mul a b) = join a.dimensions b.dimensions := rfl
theorem lit (i) : Ix.dimensions (.lit i) = (1,1) := rfl
theorem var (i) : Ix.dimensions (.var i) = (1,1) := rfl

end Dimensions

-- Under a natural binder the local slot is a leaf and existing indices
-- are shifted. This also works when the distinguished slot is deeper
-- than zero, as in a motive that contains its own natural products.
private theorem ix_ren {n n' : Nat → Size} {ν : Nat → Nat}
    (h : ∀ i, n (ν i) = n' i) (x : Ix) :
    ixExtent n (replace (Ix.var ∘ ν) x) = ixExtent n' x := by
  induction x <;> simp_all [replace,ixExtent]

mutual
  private theorem size_ren {n n' : Nat → Size} {ν : Nat → Nat}
      (h : ∀ i, n (ν i) = n' i) (τ κ a) :
      extent n leaves refs (renAll ν τ κ a) = extent n' leaves refs a := by
    cases a with
    | base | tvar => rfl
    | motive i x => exact congrArg unarySize (ix_ren h x)
    | family p xs => exact spine_ren h τ κ empty xs
    | lt | ne => simp only [renAll,extent,ix_ren h]
    | pi q b =>
      apply congrArg unarySize
      apply size_ren
      intro i
      cases i with
      | zero => rfl
      | succ i => exact h i
    | allTy b | allMotive b =>
      simp only [renAll,extent,leaf_lift,ref_lift,size_ren h _ _ b]
    | arr _ a b | both a b => simp only [renAll,extent,size_ren h τ κ a,size_ren h τ κ b]
    | neg a => exact congrArg unarySize (size_ren h τ κ a)
  termination_by structural a

  private theorem spine_ren {n n' : Nat → Size} {ν : Nat → Nat}
      (h : ∀ i, n (ν i) = n' i) (τ κ acc xs) :
      spine n leaves refs acc (Args.renAll ν τ κ xs) = spine n' leaves refs acc xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.renAll,spine,ix_ren h,spine_ren h τ κ _ xs]
    | ty a xs => simp only [Args.renAll,spine,size_ren h τ κ a,spine_ren h τ κ _ xs]
  termination_by structural xs
end

private theorem shape_ren (ν τ κ a) : shape (renAll ν τ κ a) = shape a :=
  size_ren (n:=leaves) (n':=leaves) (ν:=ν) (fun _ => rfl) τ κ a

-- Filling a precomputed summary commutes with every constructor. The
-- distinguished slot can occur in indices of a nested type argument.
private theorem fill_ix (n x y) :
    fill (ixExtent n y) x = ixExtent (fun i => fill (n i) x) y := by
  induction y <;> simp_all [ixExtent,fill_leaf,fill_binary]

mutual
  private theorem fill_extent (n x a) :
      fill (extent n leaves refs a) x = extent (fun i => fill (n i) x) leaves refs a := by
    cases a with
    | base | tvar => exact fill_leaf x
    | family p xs =>
      simp only [extent,fill_spine n x empty xs,fill_empty]
    | motive i y => simp only [extent,refs,fill_unary,fill_ix]
    | lt | ne => simp only [extent,fill_binary,fill_ix]
    | pi q b =>
      have update : (fun i => fill (Core.cons leaf n i) x) = Core.cons leaf (fun i => fill (n i) x) := by
        funext i
        cases i with
        | zero => exact fill_leaf x
        | succ => rfl
      simp only [extent,fill_unary,fill_extent _ x b,update]
    | allTy b | allMotive b | neg b =>
      simp only [extent,leaf_lift,ref_lift,fill_unary,fill_extent n x b]
    | arr _ a b | both a b =>
      simp only [extent,fill_binary,fill_extent n x a,fill_extent n x b]
  termination_by structural a

  private theorem fill_spine (n x acc xs) :
      fill (spine n leaves refs acc xs) x =
        spine (fun i => fill (n i) x) leaves refs (fill acc x) xs := by
    cases xs with
    | nil => rfl
    | nat y xs => simp only [spine,fill_spine n x _ xs,fill_binary,fill_ix]
    | ty a xs => simp only [spine,fill_spine n x _ xs,fill_binary,fill_extent n x a]
  termination_by structural xs
end

private theorem fill_template (p x) :
    fill (template p) x = extent (Core.cons x leaves) leaves refs p := by
  have update : (fun i => fill (Core.cons slot leaves i) x) = Core.cons x leaves := by
    funext i
    cases i with
    | zero => exact fill_slot x
    | succ => exact fill_leaf x
  rw [template,fill_extent,update]

private theorem ix_mixed (σ x) :
    ixExtent leaves (replace σ x) = ixExtent (ixShape ∘ σ) x := by
  induction x <;> simp_all [ixExtent,replace,ixShape]

private theorem size_lift (σ : Nat → Ix) :
    ixShape ∘ lift σ = Core.cons leaf (ixShape ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact ix_ren (n:=leaves) (n':=leaves) (ν:=Nat.succ) (fun _ => rfl) (σ i)

private theorem size_weaken (τ : Nat → Ty) :
    shape ∘ (weaken ∘ τ) = shape ∘ τ :=
  funext fun i => shape_ren Nat.succ id id (τ i)

private theorem size_weaken_motive (τ : Nat → Ty) :
    shape ∘ (weakenMotive ∘ τ) = shape ∘ τ :=
  funext fun i => shape_ren id id Nat.succ (τ i)

private theorem size_lift_ty (τ : Nat → Ty) :
    shape ∘ Core.cons (.tvar 0) (weakenTy ∘ τ) = Core.cons leaf (shape ∘ τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact shape_ren id Nat.succ id (τ i)

mutual
  private theorem size_mixed (σ τ a) :
      extent leaves leaves refs (mixed σ τ a) = extent (ixShape ∘ σ) (shape ∘ τ) refs a := by
    cases a with
    | base | tvar => rfl
    | motive i x => exact congrArg unarySize (ix_mixed σ x)
    | family p xs => exact spine_mixed σ τ empty xs
    | lt | ne => simp only [mixed,extent,ix_mixed]
    | pi _ b => simp only [mixed,extent,leaf_lift,size_mixed _ _ b,size_lift,size_weaken]
    | allTy b => simp only [mixed,extent,leaf_lift,size_mixed _ _ b,size_lift_ty]
    | allMotive b => simp only [mixed,extent,ref_lift,size_mixed _ _ b,size_weaken_motive]
    | arr _ a b | both a b => simp only [mixed,extent,size_mixed σ τ a,size_mixed σ τ b]
    | neg a => exact congrArg unarySize (size_mixed σ τ a)
  termination_by structural a

  private theorem spine_mixed (σ τ acc xs) :
      spine leaves leaves refs acc (Args.mixed σ τ xs) =
        spine (ixShape ∘ σ) (shape ∘ τ) refs acc xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.mixed,spine,ix_mixed,spine_mixed σ τ _ xs]
    | ty a xs => simp only [Args.mixed,spine,size_mixed σ τ a,spine_mixed σ τ _ xs]
  termination_by structural xs
end

private theorem size_inst (b x) :
    shape (inst b x) = extent (Core.cons (ixShape x) leaves) leaves refs b := by
  have update : ixShape ∘ Core.cons x Ix.var = Core.cons (ixShape x) leaves := by
    funext i; cases i <;> rfl
  rw [shape,inst,map,size_mixed,update]
  rfl

private def applied (π : Nat → Ty) (i : Nat) := fill (template (π i))

-- Crossing a natural binder shifts the free naturals of each motive
-- but leaves slot zero for its argument. Crossing a motive binder adds
-- one new neutral application before the lifted outer motives.
private theorem across_nat (π : Nat → Ty) : applied (liftFree ∘ π) = applied π := by
  funext i
  apply congrArg fill
  unfold template
  apply size_ren
  intro i
  cases i <;> rfl

private theorem across_type (π : Nat → Ty) : applied (weakenTy ∘ π) = applied π := by
  funext i
  apply congrArg fill
  unfold template
  apply size_ren
  intro i
  rfl

private theorem neutral (i) : fill (template (.motive i (.var 0))) = unarySize := by
  funext x
  change fill (unarySize slot) x = _
  rw [fill_unary,fill_slot]

private theorem across_motive (π : Nat → Ty) :
    applied (Core.cons (.motive 0 (.var 0)) (weakenMotive ∘ π)) =
      Core.cons unarySize (applied π) := by
  funext i
  cases i with
  | zero => exact neutral 0
  | succ i =>
    change fill (template (weakenMotive (π i))) = fill (template (π i))
    apply congrArg fill
    unfold template
    apply size_ren
    intro i
    rfl

mutual
  private theorem size_motives (π a) :
      extent leaves leaves refs (motives π a) = extent leaves leaves (applied π) a := by
    cases a with
    | base | tvar | lt | ne => rfl
    | motive i x => exact (size_inst (π i) x).trans (fill_template (π i) (ixShape x)).symm
    | family p xs => exact spine_motives π empty xs
    | pi _ b => simp only [motives,extent,leaf_lift,size_motives _ b,across_nat]
    | allTy b => simp only [motives,extent,leaf_lift,size_motives _ b,across_type]
    | allMotive b => simp only [motives,extent,ref_lift,size_motives _ b,across_motive]
    | arr _ a b | both a b => simp only [motives,extent,size_motives π a,size_motives π b]
    | neg a => exact congrArg unarySize (size_motives π a)
  termination_by structural a

  private theorem spine_motives (π acc xs) :
      spine leaves leaves refs acc (Args.motives π xs) =
        spine leaves leaves (applied π) acc xs := by
    cases xs with
    | nil => rfl
    | nat x xs => exact spine_motives π _ xs
    | ty a xs => simp only [Args.motives,spine,size_motives π a,spine_motives π _ xs]
  termination_by structural xs
end

private def fitsSize (d : Size) := decide (d.nodes ≤ 32768 ∧ d.height ≤ 256)

def inBounds (a : Ty) := fitsSize (shape a)
def fitsNat (body : Ty) (x : Ix) :=
  fitsSize (extent (Core.cons (ixShape x) leaves) leaves refs body)
def fitsType (body arg : Ty) :=
  fitsSize (extent leaves (Core.cons (shape arg) leaves) refs body)

def fitsMotive (body p : Ty) :=
  let use := fill (template p)
  fitsSize (extent leaves leaves (Core.cons use refs) body)

theorem inBounds_iff (a : Ty) : inBounds a = true ↔
    (dimensions a).1 ≤ 32768 ∧ (dimensions a).2 ≤ 256 := by
  simp [inBounds,fitsSize,dimensions,Size.pair]

theorem fitsNat_iff (body : Ty) (x : Ix) : fitsNat body x = true ↔
    (dimensions (inst body x)).1 ≤ 32768 ∧ (dimensions (inst body x)).2 ≤ 256 := by
  rw [←inBounds_iff,inBounds,size_inst]
  rfl

theorem fitsType_iff (body arg : Ty) : fitsType body arg = true ↔
    (dimensions (instTy body arg)).1 ≤ 32768 ∧ (dimensions (instTy body arg)).2 ≤ 256 := by
  have update : shape ∘ Core.cons arg Ty.tvar = Core.cons (shape arg) leaves := by
    funext i; cases i <;> rfl
  rw [←inBounds_iff,inBounds,shape,instTy,size_mixed,update]
  rfl

theorem fitsMotive_iff (body p : Ty) : fitsMotive body p = true ↔
    (dimensions (instMotive body p)).1 ≤ 32768 ∧ (dimensions (instMotive body p)).2 ≤ 256 := by
  have update : applied (Core.cons p (fun i => .motive i (.var 0))) =
      Core.cons (fill (template p)) refs := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact neutral i
  rw [←inBounds_iff,inBounds,shape,instMotive,size_motives,update]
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

-- Count copies of the distinguished slot before folding any sums.
-- A nested natural binder shadows slot zero. A nested motive binder
-- shadows motive zero, while a type binder leaves both sorts alone.
private def largeCall := Ty.motive 0 (sumTree 13)
#guard fitsMotive largeCall twice
#guard !fitsMotive (.neg largeCall) twice
#guard fitsMotive (.pi .one largeCall) (.pi .one twice)
#guard !fitsMotive (.pi .one largeCall) (.pi .one (weaken twice))
#guard !fitsMotive (.allTy largeCall) twice
#guard fitsMotive (.allMotive largeCall) (tower 255)
#guard !fitsMotive (.allMotive (.motive 1 (.lit 0))) (tower 255)
#guard fitsMotive (.allMotive (.motive 1 (.lit 0))) (tower 254)

-- Both inputs fit separately. Expanding this constant motive at 8,192
-- occurrences would create over 268 million syntax nodes.
private def calls : Nat → Ty
  | 0 => .motive 0 (.lit 0)
  | n+1 => let b := calls n; .both b b

#guard inBounds (calls 13)
#guard !fitsMotive (calls 13) (.lt (sumTree 13) (sumTree 13))

#print axioms size_mixed
#print axioms size_motives
#print axioms fitsNat_iff
#print axioms fitsType_iff
#print axioms fitsMotive_iff
#print axioms inBounds_iff
end No.Index
