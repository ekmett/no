import IndexEvents

/- Retain the shape of the result through ordinary applications and
   projections. A natural binder and an object binder can have the
   same result shape while occupying different lexical slots. -/
namespace No.EventText.MixedReduct
open Index IndexEvents

inductive Shape where
  | unknown
  | nat
  | object
  | fn (out : Shape)
  | both (left right : Shape)
  deriving DecidableEq

def shape : Ty → Shape
  | .base .nat => .nat
  | .arr _ _ b | .pi _ b => .fn (shape b)
  | .both a b => .both (shape a) (shape b)
  | _ => .object

structure Layout where
  roles : Roles
  slots : List Shape

def layout (objects : List Ty) : Layout := ⟨[],objects.map shape⟩

theorem shape_ren (ν τ κ : Nat → Nat) (a : Ty) :
    shape (renAll ν τ κ a) = shape a := by
  cases a with
  | arr _ _ b => exact congrArg Shape.fn (shape_ren ν τ κ b)
  | pi _ b => exact congrArg Shape.fn (shape_ren (Core.liftIndex ν) τ κ b)
  | both a b => simp only [renAll,shape,shape_ren ν τ κ a,shape_ren ν τ κ b]
  | _ => rfl
termination_by structural a

theorem shape_arrow (q a b) : shape (arrow q a b) = .fn (shape b) := by
  unfold arrow
  split
  · exact congrArg Shape.fn (shape_ren Nat.succ id id b)
  · rfl

theorem shape_normal (a : Ty) : shape (normal a) = shape a := by
  cases a with
  | arr _ _ b => rw [normal,shape_arrow,shape_normal b]; rfl
  | pi _ b => exact congrArg Shape.fn (shape_normal b)
  | both a b => simp only [normal,shape,shape_normal a,shape_normal b]
  | _ => rfl
termination_by structural a

-- Only natural substitution has this property in general. A type
-- variable could itself be instantiated at a function or a pair.
private theorem shape_map (σ : Nat → Ix) (a : Ty) :
    shape (Index.map σ a) = shape a := by
  cases a with
  | arr _ _ b => exact congrArg Shape.fn (shape_map σ b)
  | pi _ b => exact congrArg Shape.fn (shape_map (Index.lift σ) b)
  | both a b =>
    have left := shape_map σ a
    have right := shape_map σ b
    simp only [Index.map,mixed,shape] at left right ⊢
    rw [left,right]
  | _ => rfl
termination_by structural a

theorem shape_inst (b x) : shape (inst b x) = shape b :=
  shape_map (Core.cons x Ix.var) b

#print axioms shape_ren
#print axioms shape_arrow
#print axioms shape_normal
#print axioms shape_inst

end No.EventText.MixedReduct
