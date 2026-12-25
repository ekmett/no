import IndexEvents
import IndexApply

/- Keep the information about a result independent of erased actuals.
   Inside a type or motive quantifier, only occurrences that depend on
   its formal receive the unknown shape. -/
namespace No.EventText.MixedReduct
open Index IndexEvents

inductive Shape where
  | unknown
  | nat
  | object
  | fn (out : Shape)
  | both (left right : Shape)
  deriving DecidableEq

inductive Shape.Approximates : Shape → Shape → Prop
  | unknown : Approximates .unknown t
  | object : Approximates .object .object
  | nat : Approximates .nat .nat
  | fn : Approximates x y → Approximates (.fn x) (.fn y)
  | both : Approximates a x → Approximates b y → Approximates (.both a b) (.both x y)

theorem Shape.exact_shape (x : Shape) : x.Approximates x := by
  induction x with
  | unknown => exact .unknown
  | nat => exact .nat
  | object => exact .object
  | fn _ ih => exact .fn ih
  | both _ _ l r => exact .both l r

theorem Shape.Approximates.trans {x y z : Shape}
    (first : x.Approximates y) (last : y.Approximates z) : x.Approximates z := by
  induction first generalizing z with
  | unknown => exact .unknown
  | object | nat => exact last
  | fn _ ih => cases last with | fn r => exact .fn (ih r)
  | both _ _ ih ik => cases last with | both l r => exact .both (ih l) (ik r)

namespace Shape

def result : Shape → Shape
  | .fn t => t
  | _ => .unknown

def arm (side : Bool) : Shape → Shape
  | .both l r => if side then l else r
  | _ => .unknown

def knownObject : Shape → Bool
  | .object | .fn _ | .both .. => true
  | _ => false

theorem result_ok {x y : Shape} (h : x.Approximates (.fn y)) :
    x.result.Approximates y := by
  cases h with
  | fn body => exact body
  | _ => exact .unknown

theorem arm_ok {x a b : Shape} (h : x.Approximates (.both a b)) (side) :
    (x.arm side).Approximates (if side then a else b) := by
  cases h with
  | both left right => cases side <;> assumption
  | _ => exact .unknown

theorem excludes_nat {x y : Shape} (h : x.Approximates y) (yes : x.knownObject) : y ≠ .nat := by
  cases h <;> simp_all [knownObject]

-- Both branches check at the same result. Combine the information
-- each retains, including complementary projections of a product.
def merge : Shape → Shape → Shape
  | .unknown,t | t,.unknown => t
  | .object,.object => .object
  | .nat,.nat => .nat
  | .fn t,.fn u => .fn (merge t u)
  | .both t u,.both v w => .both (merge t v) (merge u w)
  | _,_ => .unknown

theorem merge_comm (s t : Shape) : merge s t = merge t s := by
  induction s generalizing t <;> cases t <;> simp_all [merge]

theorem merge_ok {s t r : Shape} (left : s.Approximates r)
    (right : t.Approximates r) : (merge s t).Approximates r := by
  induction left generalizing t with
  | unknown => cases t <;> exact right
  | object => cases right <;> exact .object
  | nat => cases right <;> exact .nat
  | fn h ih =>
    cases right with
    | unknown => exact .fn h
    | fn r => exact .fn (ih r)
  | both l r ih ik =>
    cases right with
    | unknown => exact .both l r
    | both a b => exact .both (ih a) (ik b)

end Shape

-- A free variable is a fixed abstract type in the current scope.
-- Variables bound inside the type being projected are placeholders
-- whose shapes can change when their arguments are supplied.
def shapeAt (u m : Nat) : Ty → Shape
  | .base .nat => .nat
  | .tvar i => if i < u then .unknown else .object
  | .motive i _ => if i < m then .unknown else .object
  | .arr _ _ b | .pi _ b => .fn (shapeAt u m b)
  | .allTy b => .fn (shapeAt (u+1) m b)
  | .allMotive _ b => .fn (shapeAt u (m+1) b)
  | .both a b => .both (shapeAt u m a) (shapeAt u m b)
  | _ => .object

def shape := shapeAt 0 0

structure Layout where
  roles : Roles
  slots : List Shape

def layout (objects : List Ty) : Layout := ⟨[],objects.map shape⟩

private def Fixes (n : Nat) (f : Nat → Nat) := ∀ i, f i < n ↔ i < n

private theorem Fixes.push {n f} (h : Fixes n f) : Fixes (n+1) (Core.liftIndex f) := by
  rintro (_|i)
  · simp [Core.liftIndex]
  · simpa [Core.liftIndex] using h i

private theorem shape_rename {u m τ κ} (types : Fixes u τ) (motives : Fixes m κ)
    (ν : Nat → Nat) (a : Ty) : shapeAt u m (renAll ν τ κ a) = shapeAt u m a := by
  cases a with
  | tvar i => simp [renAll,shapeAt,types i]
  | motive i xs => simp [renAll,shapeAt,motives i]
  | arr _ _ b => exact congrArg Shape.fn (shape_rename types motives ν b)
  | pi _ b => exact congrArg Shape.fn (shape_rename types motives (Core.liftIndex ν) b)
  | allTy b => exact congrArg Shape.fn (shape_rename types.push motives ν b)
  | allMotive _ b => exact congrArg Shape.fn (shape_rename types motives.push ν b)
  | both a b =>
    simp only [renAll,shapeAt,shape_rename types motives ν a,shape_rename types motives ν b]
  | _ => rfl
termination_by structural a

theorem shape_ren (ν τ κ : Nat → Nat) (a : Ty) :
    shape (renAll ν τ κ a) = shape a :=
  shape_rename (by intro i; simp) (by intro i; simp) ν a

private theorem arrow_shape (u m q a b) : shapeAt u m (arrow q a b) = .fn (shapeAt u m b) := by
  unfold arrow
  split
  · exact congrArg Shape.fn (shape_rename (τ:=id) (κ:=id) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) Nat.succ b)
  · rfl

theorem shape_arrow (q a b) : shape (arrow q a b) = .fn (shape b) := arrow_shape 0 0 q a b

private theorem shape_norm (u m) (a : Ty) : shapeAt u m (normal a) = shapeAt u m a := by
  cases a with
  | arr _ _ b => rw [normal,arrow_shape,shape_norm u m b]; rfl
  | pi _ b => exact congrArg Shape.fn (shape_norm u m b)
  | allTy b => exact congrArg Shape.fn (shape_norm (u+1) m b)
  | allMotive _ b => exact congrArg Shape.fn (shape_norm u (m+1) b)
  | both a b => simp only [normal,shapeAt,shape_norm u m a,shape_norm u m b]
  | _ => rfl
termination_by structural a

theorem shape_normal (a : Ty) : shape (normal a) = shape a := shape_norm 0 0 a

private theorem shape_map (u m) (σ : Nat → Ix) (a : Ty) :
    shapeAt u m (Index.map σ a) = shapeAt u m a := by
  cases a with
  | arr _ _ b => exact congrArg Shape.fn (shape_map u m σ b)
  | pi _ b => exact congrArg Shape.fn (shape_map u m (Index.lift σ) b)
  | allTy b =>
    rw [Index.map,mixed,type_identity]
    exact congrArg Shape.fn (shape_map (u+1) m σ b)
  | allMotive _ b => exact congrArg Shape.fn (shape_map u (m+1) σ b)
  | both a b =>
    have left := shape_map u m σ a
    have right := shape_map u m σ b
    simp only [Index.map,mixed,shapeAt] at left right ⊢
    rw [left,right]
  | _ => rfl
termination_by structural a

theorem shape_inst (b x) : shape (inst b x) = shape b :=
  shape_map 0 0 (Core.cons x Ix.var) b

-- Crossing a binder shifts exactly the variables free in the original
-- type. Their heads are still variables of the same kind.
private theorem afterType {u : Nat} {τ : Nat → Ty} (m : Nat) (σ : Nat → Ix)
    (outside : ∀ j, τ (j+u+1) = .tvar (j+u)) (a : Ty) :
    (shapeAt (u+1) m a).Approximates (shapeAt u m (mixed σ τ a)) := by
  cases a with
  | tvar i =>
    rw [shapeAt,mixed]
    split
    · exact .unknown
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+u+1 := ⟨i-u-1,by omega⟩
      rw [outside,shapeAt,if_neg (by omega)]
      exact .object
  | arr _ _ b => exact .fn (afterType m σ outside b)
  | pi _ b =>
    exact .fn (afterType m (Index.lift σ) (τ:=weaken ∘ τ)
      (fun j => by rw [Function.comp_apply,outside]; rfl) b)
  | allTy b =>
    apply Shape.Approximates.fn
    apply afterType (u:=u+1) m σ (τ:=Core.cons (.tvar 0) (weakenTy ∘ τ)) _ b
    intro j
    rw [← Nat.add_assoc,Core.cons,Function.comp_apply,outside,Nat.add_assoc]
    rfl
  | allMotive _ b =>
    exact .fn (afterType (m+1) σ (τ:=weakenMotive ∘ τ)
      (fun j => by rw [Function.comp_apply,outside]; rfl) b)
  | both a b => exact .both (afterType m σ outside a) (afterType m σ outside b)
  | base t => cases t <;> exact Shape.exact_shape _
  | _ => exact Shape.exact_shape _
termination_by structural a

theorem shape_type (b x) : (shapeAt 1 0 b).Approximates (shape (instTy b x)) :=
  afterType (u:=0) 0 Ix.var (τ:=Core.cons x Ty.tvar) (fun _ => rfl) b

private theorem afterMotive {m : Nat} {π : MotiveSub} (u : Nat)
    (outside : ∀ j k, ∃ xs, π (j+m+1) k = .motive (j+m) xs) (a : Ty) :
    (shapeAt u (m+1) a).Approximates (shapeAt u m (motives π a)) := by
  cases a with
  | motive i xs =>
    rw [shapeAt,motives]
    split
    · exact .unknown
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+m+1 := ⟨i-m-1,by omega⟩
      obtain ⟨_,hit⟩ := outside j xs.length
      rw [hit,instMany,Index.map,mixed,shapeAt,if_neg (by omega)]
      exact .object
  | arr _ _ b => exact .fn (afterMotive u outside b)
  | pi _ b =>
    apply Shape.Approximates.fn
    apply afterMotive u (m:=m) (π:=fun i k => liftFree k (π i k)) _ b
    intro j k
    obtain ⟨_,hit⟩ := outside j k
    dsimp only
    rw [hit]
    exact ⟨_,rfl⟩
  | allTy b =>
    apply Shape.Approximates.fn
    apply afterMotive (u+1) (m:=m) (π:=fun i k => weakenTy (π i k)) _ b
    intro j k
    obtain ⟨_,hit⟩ := outside j k
    dsimp only
    rw [hit]
    exact ⟨_,rfl⟩
  | allMotive _ b =>
    apply Shape.Approximates.fn
    apply afterMotive u (m:=m+1) (π:=Core.cons (motiveId 0) (fun i k => weakenMotive (π i k))) _ b
    intro j k
    obtain ⟨_,hit⟩ := outside j k
    rw [← Nat.add_assoc,Core.cons,hit,Nat.add_assoc]
    exact ⟨_,rfl⟩
  | both a b => exact .both (afterMotive u outside a) (afterMotive u outside b)
  | base t => cases t <;> exact Shape.exact_shape _
  | _ => exact Shape.exact_shape _
termination_by structural a

theorem shape_motive (b p) : (shapeAt 0 1 b).Approximates (shape (instMotive b p)) :=
  afterMotive (m:=0) 0 (π:=Core.cons (fun _ => p) motiveId) (fun _ _ => ⟨_,rfl⟩) b

#print axioms Shape.merge_comm
#print axioms Shape.Approximates.trans
#print axioms shape_ren
#print axioms shape_normal
#print axioms shape_inst
#print axioms shape_type
#print axioms shape_motive

end No.EventText.MixedReduct
