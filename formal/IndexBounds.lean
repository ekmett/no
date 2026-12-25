import Index

/- Measure the raw instance before constructing it. Summarize a motive
   once by the multiplicity and deepest occurrence of each free natural
   index. Substitution then needs only this summary and its arguments. -/
namespace No.Index

private structure Size where
  nodes : Nat
  height : Nat

-- The same traversal computes ordinary dimensions and a template
-- for specializing a motive. An empty prefix has no row of its own.
class Dimensions.Measure (α : Type) where
  empty : α
  leaf : α
  unarySize : α → α
  binarySize : α → α → α

open Dimensions Dimensions.Measure

private instance : Measure Size where
  empty := ⟨0,0⟩
  leaf := ⟨1,1⟩
  unarySize x := ⟨x.nodes+1,x.height+1⟩
  binarySize x y := ⟨x.nodes+y.nodes+1,max x.height y.height+1⟩

-- A reference carries its de Bruijn slot, number of copies and
-- distance from the root to the deepest copy. Combining sibling
-- summaries leaves at most one entry per distinct slot.
private structure Use where
  index : Nat
  copies : Nat
  depth : Nat

private def tally (u : Use) : List Use → List Use
  | [] => [u]
  | v :: vs =>
    if u.index = v.index then
      ⟨u.index,u.copies + v.copies,max u.depth v.depth⟩ :: vs
    else v :: tally u vs

private def combine (us vs : List Use) := us.foldr tally vs
private def deeper (u : Use) : Use := {u with depth := u.depth+1}

private structure Template where
  fixed : Size
  uses : List Use

private def slot (i : Nat) : Template := ⟨empty,[⟨i,1,0⟩]⟩

private instance : Measure Template where
  empty := ⟨empty,[]⟩
  leaf := ⟨leaf,[]⟩
  unarySize x := ⟨unarySize x.fixed,x.uses.map deeper⟩
  binarySize x y := ⟨binarySize x.fixed y.fixed,(combine x.uses y.uses).map deeper⟩

private def costs (n : Nat → Size) : List Use → Size
  | [] => empty
  | u::us =>
    let rest := costs n us
    let arg := n u.index
    ⟨u.copies*arg.nodes + rest.nodes,max (u.depth+arg.height) rest.height⟩

private def fill (n : Nat → Size) (t : Template) : Size :=
  let c := costs n t.uses
  ⟨t.fixed.nodes+c.nodes,max t.fixed.height c.height⟩

private theorem add_use (n u us) :
    costs n (tally u us) = costs n (u :: us) := by
  induction us with
  | nil => rfl
  | cons v us ih =>
    by_cases same : u.index = v.index
    · rw [tally,if_pos same]
      simp only [costs,same,Size.mk.injEq,Nat.add_mul]
      omega
    · simp only [tally,if_neg same,costs,ih,Size.mk.injEq]
      omega

private theorem add_costs (n us vs) :
    costs n (combine us vs) =
      ⟨(costs n us).nodes + (costs n vs).nodes,max (costs n us).height (costs n vs).height⟩ := by
  induction us with
  | nil => simp [combine,costs,empty]
  | cons u us ih =>
    rw [show combine (u::us) vs = tally u (combine us vs) from rfl,add_use]
    simp only [costs,ih,Size.mk.injEq]
    omega

private theorem deeper_costs (n us) :
    (costs n (us.map deeper)).nodes = (costs n us).nodes ∧
    ∀ h, max (h+1) (costs n (us.map deeper)).height = max h (costs n us).height+1 := by
  induction us with
  | nil => simp [costs,empty]
  | cons u us ih =>
    simp only [List.map_cons,costs,deeper,ih.1]
    refine ⟨trivial,fun h => ?_⟩
    have := ih.2 h
    omega

private theorem fill_empty (n) : fill n empty = empty := rfl
private theorem fill_leaf (n) : fill n leaf = leaf := rfl
private theorem fill_slot (n i) : fill n (slot i) = n i := by
  simp [fill,slot,empty,costs]

private theorem fill_unary (n x) : fill n (unarySize x) = unarySize (fill n x) := by
  simp only [fill,unarySize,Size.mk.injEq,(deeper_costs n x.uses).1,(deeper_costs n x.uses).2,and_true]
  omega

private theorem fill_binary (n x y) :
    fill n (binarySize x y) = binarySize (fill n x) (fill n y) := by
  have h := deeper_costs n (combine x.uses y.uses)
  simp only [fill,binarySize,Size.mk.injEq,h.1,h.2,add_costs]
  omega

variable {α : Type} [Measure α]
private def leaves : Nat → α := fun _ => leaf

private def call (xs : List α) : α :=
  if xs.isEmpty then leaf else xs.foldl binarySize empty
private def refs : Nat → List α → α := fun _ => call


private def ixExtent (n : Nat → α) : Ix → α
  | .var i => n i
  | .lit _ => leaf
  | .add x y | .mul x y => binarySize (ixExtent n x) (ixExtent n y)

-- A family head has no row of its own. Every argument adds an
-- application to the preceding prefix, in source order.
mutual
  private def extent (n t : Nat → α) (m : Nat → List α → α) : Ty → α
    | .base _ => leaf
    | .tvar i => t i
    | .motive i xs => m i (xs.map (ixExtent n))
    | .family _ xs => spine n t m empty xs
    | .lt x y | .ne x y => binarySize (ixExtent n x) (ixExtent n y)
    | .pi _ b => unarySize (extent (Core.cons leaf n) t m b)
    | .allTy b => unarySize (extent n (Core.cons leaf t) m b)
    | .allMotive _ b => unarySize (extent n t (Core.cons call m) b)
    | .arr _ a b | .both a b => binarySize (extent n t m a) (extent n t m b)
    | .neg a => unarySize (extent n t m a)
  private def spine (n t : Nat → α) (m : Nat → List α → α) (acc : α) : Args → α
    | .nil => acc
    | .nat x xs => spine n t m (binarySize acc (ixExtent n x)) xs
    | .ty a xs => spine n t m (binarySize acc (extent n t m a)) xs
end

private def shape : Ty → Size := extent leaves leaves refs
private def ixShape : Ix → Size := ixExtent leaves
private def template : Ty → Template := extent slot leaves refs
private def Size.pair (d : Size) := (d.nodes,d.height)
def Ix.dimensions (x : Ix) : Nat × Nat := (ixShape x).pair
def dimensions (a : Ty) : Nat × Nat := (shape a).pair

private theorem leaf_lift : Core.cons leaf (leaves : Nat → α) = leaves := by
  funext i; cases i <;> rfl

private theorem ref_lift : Core.cons call (refs : Nat → List α → α) = refs := by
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
    spine leaves leaves refs (empty : Size) (rev.foldl (fun t x => match x with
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
theorem allMotive (arity b) : dimensions (.allMotive arity b) = next (dimensions b) := by
  simp only [dimensions,shape,extent,ref_lift]; rfl
def mref (xs : List Ix) : Dim := (call (xs.map ixShape)).pair
theorem motive (i xs) : dimensions (.motive i xs) = mref xs := rfl
theorem mref_nil : mref [] = (1,1) := rfl
theorem mref_snoc (xs : List Ix) (x : Ix) :
    mref (xs ++ [x]) = join (if xs.isEmpty then (0,0) else mref xs) x.dimensions := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    simp only [mref,call,List.map_append,List.map_cons,List.foldl_append,
      List.isEmpty_cons,Bool.false_eq_true,if_false]
    rfl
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
    | motive i x =>
      simp only [extent,renAll,refs,List.map_map]
      congr 1
      exact List.map_congr_left fun _ _ => ix_ren h _
    | family p xs => exact spine_ren h τ κ empty xs
    | lt | ne => simp only [renAll,extent,ix_ren h]
    | pi q b =>
      apply congrArg unarySize
      apply size_ren
      intro i
      cases i with
      | zero => rfl
      | succ i => exact h i
    | allTy b | allMotive _ b =>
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
-- formal parameters can occur in indices of a nested type argument.
private theorem fill_ix (n x y) :
    fill x (ixExtent n y) = ixExtent (fun i => fill x (n i)) y := by
  induction y <;> simp_all [ixExtent,fill_leaf,fill_binary]

private theorem fill_call (n) (xs : List Template) :
    fill n (call xs) = call (xs.map (fill n)) := by
  have fold (ts : List Template) (acc : Template) :
      fill n (ts.foldl binarySize acc) = (ts.map (fill n)).foldl binarySize (fill n acc) := by
    induction ts generalizing acc with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons,List.foldl_cons,ih,fill_binary]
  cases xs with
  | nil => exact fill_leaf n
  | cons t ts => simp only [call,List.map_cons,List.isEmpty_cons,Bool.false_eq_true,if_false,
      fold,fill_empty]

mutual
  private theorem fill_extent (n x a) :
      fill x (extent n leaves refs a) = extent (fun i => fill x (n i)) leaves refs a := by
    cases a with
    | base | tvar => exact fill_leaf x
    | family p xs =>
      simp only [extent,fill_spine n x empty xs,fill_empty]
    | motive i y =>
      simp only [extent,refs,fill_call,List.map_map]
      congr 1
      exact List.map_congr_left fun _ _ => fill_ix _ _ _
    | lt | ne => simp only [extent,fill_binary,fill_ix]
    | pi q b =>
      have update : (fun i => fill x (Core.cons leaf n i)) = Core.cons leaf (fun i => fill x (n i)) := by
        funext i
        cases i with
        | zero => exact fill_leaf x
        | succ => rfl
      simp only [extent,fill_unary,fill_extent _ x b,update]
    | allTy b | allMotive _ b | neg b =>
      simp only [extent,leaf_lift,ref_lift,fill_unary,fill_extent n x b]
    | arr _ a b | both a b =>
      simp only [extent,fill_binary,fill_extent n x a,fill_extent n x b]
  termination_by structural a

  private theorem fill_spine (n x acc xs) :
      fill x (spine n leaves refs acc xs) =
        spine (fun i => fill x (n i)) leaves refs (fill x acc) xs := by
    cases xs with
    | nil => rfl
    | nat y xs => simp only [spine,fill_spine n x _ xs,fill_binary,fill_ix]
    | ty a xs => simp only [spine,fill_spine n x _ xs,fill_binary,fill_extent n x a]
  termination_by structural xs
end

private theorem fill_template (p : Ty) (n : Nat → Size) :
    fill n (template p) = extent n leaves refs p := by
  have eq : (fun i => fill n (slot i)) = n := funext (fill_slot n)
  rw [template,fill_extent,eq]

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
    | motive i x =>
      simp only [extent,mixed,refs,List.map_map]
      congr 1
      exact List.map_congr_left fun _ _ => ix_mixed _ _
    | family p xs => exact spine_mixed σ τ empty xs
    | lt | ne => simp only [mixed,extent,ix_mixed]
    | pi _ b => simp only [mixed,extent,leaf_lift,size_mixed _ _ b,size_lift,size_weaken]
    | allTy b => simp only [mixed,extent,leaf_lift,size_mixed _ _ b,size_lift_ty]
    | allMotive _ b => simp only [mixed,extent,ref_lift,size_mixed _ _ b,size_weaken_motive]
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

private theorem size_instMany (b : Ty) (xs : List Ix) :
    shape (instMany b xs) = extent (extend (xs.map ixShape) leaves) leaves refs b := by
  rw [shape,instMany,map,size_mixed,extend_map]
  rfl

-- The replacement can depend on the arity at each occurrence. The
-- neutral replacement sends the formal telescope back to the same call.
private def applied (π : Nat → Nat → Ty) (i : Nat) (xs : List Size) :=
  extent (extend xs leaves) leaves refs (π i xs.length)

private theorem across_nat (π : Nat → Nat → Ty) :
    applied (fun i n => liftFree n (π i n)) = applied π := by
  funext i xs
  apply size_ren
  intro j
  exact congrFun (extend_lift xs leaves Nat.succ) j

private theorem across_type (π : Nat → Nat → Ty) :
    applied (fun i n => weakenTy (π i n)) = applied π := by
  funext i xs
  apply size_ren
  intro j
  rfl

private theorem neutral (i) : applied motiveId i = call := by
  funext xs
  simp only [applied,motiveId,extent,refs,boundIndices,List.map_map]
  exact congrArg call (extend_formals xs leaves)

private theorem across_motive (π : Nat → Nat → Ty) :
    applied (Core.cons (motiveId 0) (fun i n => weakenMotive (π i n))) =
      Core.cons call (applied π) := by
  funext i
  cases i with
  | zero => exact neutral 0
  | succ i =>
    funext xs
    change extent _ _ _ (weakenMotive (π i xs.length)) = _
    apply size_ren
    intro j
    rfl

mutual
  private theorem size_motives (π a) :
      (extent leaves leaves refs (motives π a) : Size) = extent leaves leaves (applied π) a := by
    cases a with
    | base | tvar | lt | ne => rfl
    | motive i xs =>
      simp only [motives,extent,applied,List.length_map]
      exact size_instMany (π i xs.length) xs
    | family p xs => exact spine_motives π empty xs
    | pi _ b => simp only [motives,extent,leaf_lift,size_motives _ b,across_nat]
    | allTy b => simp only [motives,extent,leaf_lift,size_motives _ b,across_type]
    | allMotive _ b => simp only [motives,extent,ref_lift,size_motives _ b,across_motive]
    | arr _ a b | both a b => simp only [motives,extent,size_motives π a,size_motives π b]
    | neg a => exact congrArg unarySize (size_motives π a)
  termination_by structural a

  private theorem spine_motives (π acc xs) :
      (spine leaves leaves refs acc (Args.motives π xs) : Size) =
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
  let summary := template p
  fitsSize (extent leaves leaves (Core.cons (fun xs => fill (extend xs leaves) summary) refs) body)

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
  have update : applied (Core.cons (fun _ => p) motiveId) =
      Core.cons (fun xs => fill (extend xs leaves) (template p)) refs := by
    funext i
    cases i with
    | zero => exact funext fun xs => (fill_template p (extend xs leaves)).symm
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
private def largeCall := Ty.motive 0 [sumTree 13]
#guard fitsMotive largeCall twice
#guard !fitsMotive (.neg largeCall) twice
#guard fitsMotive (.pi .one largeCall) (.pi .one twice)
#guard !fitsMotive (.pi .one largeCall) (.pi .one (weaken twice))
#guard !fitsMotive (.allTy largeCall) twice
#guard fitsMotive (.allMotive 1 largeCall) (tower 255)
#guard !fitsMotive (.allMotive 1 (.motive 1 [.lit 0])) (tower 255)
#guard fitsMotive (.allMotive 1 (.motive 1 [.lit 0])) (tower 254)

-- A nullary reference is a head. Longer spines build applications
-- from left to right, so swapping unequal arguments can change depth.
#guard dimensions (.motive 0 []) == (1,1)
#guard dimensions (.motive 0 [sumTree 2,.lit 0]) == (10,5)
#guard dimensions (.motive 0 [.lit 0,sumTree 2]) == (10,4)

-- The final argument fills slot zero. Duplicating the first argument
-- instead reaches exactly 32,768 nodes. A further node exceeds the cap.
private def twoArgs := Ty.motive 0 [sumTree 13,.lit 0]
#guard fitsMotive (.neg twoArgs) twice
#guard fitsMotive twoArgs (weaken twice)
#guard !fitsMotive (.neg twoArgs) (weaken twice)

-- Only one slot occurs in the deeper branch. Switching the tall
-- argument between slots changes the instance height from 256 to 257.
private def tall := (List.range 253).foldl (fun t _ => Ix.add t (.lit 0)) (Ix.lit 0)
private def uneven := Ty.neg (.lt (.var 0) (.add (.var 1) (.lit 0)))
#guard fitsMotive (.motive 0 [.lit 0,tall]) uneven
#guard !fitsMotive (.motive 0 [tall,.lit 0]) uneven

-- Both inputs fit separately. Expanding this constant motive at 8,192
-- occurrences would create over 268 million syntax nodes.
private def calls : Nat → Ty
  | 0 => .motive 0 [.lit 0]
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
