import IndexEvents
import IndexApply
import ParameterLaws

/- Keep the result of each function and the two arms of a product.
   A type or motive quantified inside that result remains symbolic
   until the observer encounters its actual argument. -/
namespace No.EventText.MixedReduct
open Index IndexEvents

inductive Shape where
  | unknown
  | nat
  | object
  | fn (out : Shape)
  | param (i : Nat)
  | all (out : Shape)
  | both (left right : Shape)
  deriving DecidableEq

inductive Shape.Approximates : Shape → Shape → Prop
  | unknown : Approximates .unknown t
  | object : Approximates .object .object
  | nat : Approximates .nat .nat
  | fn : Approximates x y → Approximates (.fn x) (.fn y)
  | param : Approximates (.param i) (.param i)
  | all : Approximates x y → Approximates (.all x) (.all y)
  | abstract : Approximates (.fn .unknown) (.all y)
  | both : Approximates a x → Approximates b y → Approximates (.both a b) (.both x y)


theorem Shape.exact_shape (x : Shape) : x.Approximates x := by
  induction x with
  | unknown => exact .unknown
  | object => exact .object
  | nat => exact .nat
  | fn _ ih => exact .fn ih
  | param => exact .param
  | all _ ih => exact .all ih
  | both _ _ l r => exact .both l r

namespace Shape

def shift : Shape → Shape
  | .param i => .param (i+1)
  | t => t

end Shape

-- Count the binders in the same order as the raw type. Type variables
-- and motives have distinct ranks even when their binder syntax is
-- identical. A surviving occurrence names the same lexical position.
def slot (k : ErasedKind) : List ErasedKind → Nat → Shape
  | [],_ => .object
  | j::scope,i =>
    if j = k then Core.cons (.param 0) (Shape.shift ∘ slot k scope) i
    else (slot k scope i).shift

def shapeAt (scope : List ErasedKind) : Ty → Shape
  | .base .nat => .nat
  | .tvar i => slot .typeVar scope i
  | .motive i _ => slot .motive scope i
  | .arr _ _ b | .pi _ b => .fn (shapeAt scope b)
  | .allTy b => .all (shapeAt (.typeVar::scope) b)
  | .allMotive _ b => .all (shapeAt (.motive::scope) b)
  | .both a b => .both (shapeAt scope a) (shapeAt scope b)
  | _ => .object

def shape := shapeAt []

structure Layout where
  roles : Roles
  slots : List Shape

def layout (objects : List Ty) : Layout := ⟨[],objects.map shape⟩
theorem Shape.Approximates.trans {x y z : Shape}
    (first : x.Approximates y) (last : y.Approximates z) : x.Approximates z := by
  induction first generalizing z with
  | unknown => exact .unknown
  | object | nat | param => exact last
  | fn l ih =>
    cases last with
    | fn r => exact .fn (ih r)
    | abstract => cases l; exact .abstract
  | all _ ih => cases last with | all r => exact .all (ih r)
  | abstract => cases last; exact .abstract
  | both _ _ ih ik => cases last with | both l r => exact .both (ih l) (ik r)

namespace Shape

def result : Shape → Shape
  | .fn t => t
  | _ => .unknown

def arm (side : Bool) : Shape → Shape
  | .both l r => if side then l else r
  | _ => .unknown

def knownObject : Shape → Bool
  | .object | .fn _ | .all .. | .both .. => true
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

-- Every application discharges the outermost formal of its own
-- sort. Variables above it are already fixed by the caller. The
-- replacement shape is closed at this level.
def fill (x : Shape) (d : Nat) : Shape → Shape
  | .param i => if i = d then x else .param i
  | .fn b => .fn (fill x d b)
  | .all b => .all (fill x (d+1) b)
  | .both l r => .both (fill x d l) (fill x d r)
  | t => t

theorem fill_ok {x y s t : Shape} (arg : x.Approximates y) (h : s.Approximates t)
    (d : Nat) : (fill x d s).Approximates (fill y d t) := by
  induction h generalizing d with
  | unknown => exact .unknown
  | object => exact .object
  | nat => exact .nat
  | param => simp only [fill]; split; exact arg; exact .param
  | abstract => exact .abstract
  | fn _ ih => exact .fn (ih d)
  | all _ ih => exact .all (ih _)
  | both _ _ l r => exact .both (l _) (r _)

def supply (head arg : Shape) :=
  match head with
  | .all t => fill arg 0 t
  | _ => head.result

theorem supply_fn {x y : Shape} (h : x.Approximates (.fn y)) (arg : Shape) :
    (x.supply arg).Approximates y := by
  cases h with
  | fn body => exact body
  | _ => exact .unknown

theorem supply_all {x y a b : Shape} (h : x.Approximates (.all y))
    (arg : a.Approximates b) : (x.supply a).Approximates (fill b 0 y) := by
  cases h with
  | all body => exact fill_ok arg body _
  | _ => exact .unknown

-- Both branches check at the same result. Combine the information
-- each retains, including complementary projections of a product.
def merge : Shape → Shape → Shape
  | .unknown,t | t,.unknown => t
  | .object,.object => .object
  | .nat,.nat => .nat
  | .fn t,.fn u => .fn (merge t u)
  | .all t,.all u => .all (merge t u)
  | .all t,.fn _ | .fn _,.all t => .all t
  | .param i,.param j => if i = j then .param i else .unknown
  | .both t u,.both v w => .both (merge t v) (merge u w)
  | _,_ => .unknown

theorem merge_comm (s t : Shape) : merge s t = merge t s := by
  induction s generalizing t <;> cases t <;> simp_all [merge]
  all_goals split
  all_goals subst_vars; simp_all
  rename_i h; exact fun a => h a.symm

theorem merge_ok {s t r : Shape} (left : s.Approximates r)
    (right : t.Approximates r) : (merge s t).Approximates r := by
  induction left generalizing t with
  | unknown => cases t <;> exact right
  | object => cases right <;> exact .object
  | nat => cases right <;> exact .nat
  | param => cases right <;> simp [merge] <;> exact .param
  | fn h ih =>
    cases right with
    | unknown => exact .fn h
    | fn r => exact .fn (ih r)
  | all h ih =>
    cases right with
    | all r => exact .all (ih r)
    | _ => exact .all h
  | abstract =>
    cases right with
    | all r => exact .all r
    | _ => exact .abstract
  | both l r ih ik =>
    cases right with
    | unknown => exact .both l r
    | both a b => exact .both (ih a) (ik b)

end Shape


-- A renaming need only preserve the position each slot denotes.
private def Aligns (k : ErasedKind) (left right : List ErasedKind) (f : Nat → Nat) :=
  ∀ i, slot k right (f i) = slot k left i

private theorem Aligns.push {k l r f} (h : Aligns k l r f) :
    Aligns k (k::l) (k::r) (Core.liftIndex f) := by
  rintro (_|i) <;> simp [slot,Core.liftIndex,Core.cons]
  exact congrArg Shape.shift (h i)

private theorem Aligns.other {k l r f j} (h : Aligns k l r f) (ne : j ≠ k) :
    Aligns k (j::l) (j::r) f := by
  intro i
  simp [slot,ne]
  exact congrArg Shape.shift (h i)

private theorem shape_rename {l r τ κ} (types : Aligns .typeVar l r τ)
    (motives : Aligns .motive l r κ) (ν : Nat → Nat) (a : Ty) :
    shapeAt r (renAll ν τ κ a) = shapeAt l a := by
  cases a with
  | tvar i => exact types i
  | motive i xs => exact motives i
  | arr _ _ b => exact congrArg Shape.fn (shape_rename types motives ν b)
  | pi _ b => exact congrArg Shape.fn (shape_rename types motives (Core.liftIndex ν) b)
  | allTy b => exact congrArg Shape.all (shape_rename types.push (motives.other (by decide)) ν b)
  | allMotive _ b => exact congrArg Shape.all (shape_rename (types.other (by decide)) motives.push ν b)
  | both a b =>
    simp only [renAll,shapeAt,shape_rename types motives ν a,shape_rename types motives ν b]
  | base a => cases a <;> rfl
  | _ => rfl
termination_by structural a

theorem shape_ren (ν τ κ : Nat → Nat) (a : Ty) :
    shape (renAll ν τ κ a) = shape a :=
  shape_rename (l:=[]) (r:=[]) (τ:=τ) (κ:=κ) (fun _ => rfl) (fun _ => rfl) ν a

theorem shape_rename_index (scope : List ErasedKind) (ν : Nat → Nat) (a : Ty) :
    shapeAt scope (renAll ν id id a) = shapeAt scope a :=
  shape_rename (τ:=id) (κ:=id) (fun _ => rfl) (fun _ => rfl) ν a

private theorem arrow_shape (scope q a b) :
    shapeAt scope (arrow q a b) = .fn (shapeAt scope b) := by
  unfold arrow
  split
  · exact congrArg Shape.fn (shape_rename_index scope Nat.succ b)
  · rfl

theorem shape_arrow (q a b) : shape (arrow q a b) = .fn (shape b) := arrow_shape [] q a b
private theorem shape_norm (scope) (a : Ty) : shapeAt scope (normal a) = shapeAt scope a := by
  cases a with
  | arr _ _ b => rw [normal,arrow_shape,shape_norm scope b]; rfl
  | pi _ b => exact congrArg Shape.fn (shape_norm scope b)
  | allTy b => exact congrArg Shape.all (shape_norm (.typeVar::scope) b)
  | allMotive _ b => exact congrArg Shape.all (shape_norm (.motive::scope) b)
  | both a b => simp only [normal,shapeAt,shape_norm scope a,shape_norm scope b]
  | _ => rfl
termination_by structural a

theorem shape_normal (a : Ty) : shape (normal a) = shape a := shape_norm [] a

theorem shape_map (scope) (σ : Nat → Ix) (a : Ty) :
    shapeAt scope (Index.map σ a) = shapeAt scope a := by
  cases a with
  | arr _ _ b => exact congrArg Shape.fn (shape_map scope σ b)
  | pi _ b => exact congrArg Shape.fn (shape_map scope (Index.lift σ) b)
  | allTy b =>
    rw [Index.map,mixed,type_identity]
    exact congrArg Shape.all (shape_map (.typeVar::scope) σ b)
  | allMotive _ b => exact congrArg Shape.all (shape_map (.motive::scope) σ b)
  | both a b =>
    have left := shape_map scope σ a
    have right := shape_map scope σ b
    simp only [Index.map,mixed,shapeAt] at left right ⊢
    rw [left,right]
  | _ => rfl
termination_by structural a

theorem shape_inst (b x) : shape (inst b x) = shape b :=
  shape_map [] (Core.cons x Ix.var) b


private theorem slot_outside (k : ErasedKind) {scope : List ErasedKind} {i : Nat}
    (h : scope.count k ≤ i) : slot k scope i = .object := by
  induction scope generalizing i with
  | nil => rfl
  | cons j scope ih =>
    by_cases same : j = k
    · subst j
      cases i <;> simp [slot,Core.cons] at h ⊢
      rw [ih h]; rfl
    · simp [slot,same] at h ⊢
      rw [ih h]; rfl

private theorem slot_inside (k : ErasedKind) {scope : List ErasedKind} {i : Nat}
    (h : i < scope.count k) : ∃ n < scope.length, ∀ tail, slot k (scope ++ tail) i = .param n := by
  induction scope generalizing i with
  | nil => simp at h
  | cons j scope ih =>
    by_cases same : j = k
    · subst j
      cases i with
      | zero => exact ⟨0,by simp,fun _ => by simp [slot,Core.cons]⟩
      | succ i =>
        obtain ⟨n,bnd,hit⟩ := ih (i:=i) (by simpa using h)
        exact ⟨n+1,by simpa using bnd,fun tail => by simp [slot,Core.cons,hit,Shape.shift]⟩
    · obtain ⟨n,bnd,hit⟩ := ih (i:=i) (by simpa [List.count_cons,same] using h)
      exact ⟨n+1,by simpa using bnd,fun tail => by simp [slot,same,hit,Shape.shift]⟩

private theorem slot_last (k : ErasedKind) (scope : List ErasedKind) :
    slot k (scope ++ [k]) (scope.count k) = .param scope.length := by
  induction scope with
  | nil => simp [slot,Core.cons]
  | cons j scope ih =>
    by_cases same : j = k
    · subst j; simp [slot,Core.cons,ih,Shape.shift]
    · simp [slot,same,ih,Shape.shift]

-- The free slots beyond the declaration remain free. A nested binder
-- stays at its lexical position. Only the final slot receives a value.
-- The width of a motive determines which natural indices are protected.
private structure AtSlot (s : TypeSubst) (scope : List ErasedKind) (a : Ty) : Prop where
  rank : s.slot = scope.count s.sort
  lifted : ∀ w, ∃ ν, s.family w = renAll ν (· + scope.count .typeVar) (· + scope.count .motive) a

variable {s : TypeSubst} {scope : List ErasedKind} {a : Ty}

private theorem AtSlot.index (p : AtSlot s scope a) : AtSlot (s.under .index) scope a := by
  constructor
  · have h : s.sort.kind ≠ .index := by cases s.sort <;> decide
    simp [TypeSubst.under,Ne.symm h,p.rank]
  · intro w
    obtain ⟨ν,eq⟩ := p.lifted w
    refine ⟨liftMany w Nat.succ ∘ ν,?_⟩
    simp only [TypeSubst.under,Renaming.ty,eq,renAll_comp]
    rfl

private theorem AtSlot.next (p : AtSlot s scope a) (k : ErasedKind) :
    AtSlot (s.under k.kind) (k::scope) a := by
  constructor
  · cases sort : s.sort <;> cases k <;> simp [TypeSubst.under,p.rank,sort,ErasedKind.kind]
  · intro w
    obtain ⟨ν,eq⟩ := p.lifted w
    refine ⟨ν,?_⟩
    cases k <;> simp [TypeSubst.under,TypeSubst.protect,Renaming.ty,Renaming.insert,
      eq,renAll_comp,ErasedKind.kind,liftMany_id] <;> rfl

private theorem AtSlot.actual (p : AtSlot s scope a) (w : Nat) :
    shapeAt scope (s.family w) = shape a := by
  obtain ⟨ν,eq⟩ := p.lifted w
  rw [eq]
  exact shape_rename (l:=[]) (r:=scope) (τ:=(· + scope.count .typeVar)) (κ:=(· + scope.count .motive))
    (fun _ => slot_outside _ (by dsimp; omega)) (fun _ => slot_outside _ (by dsimp; omega)) ν a

private theorem AtSlot.lookup (p : AtSlot s scope a) (k : ErasedKind) (i w : Nat) :
    (match s.slotAt k i with
     | none => shapeAt scope (s.family w)
     | some j => slot k scope j) =
      Shape.fill (shape a) scope.length (slot k (scope ++ [s.sort]) i) := by
  by_cases before : i < scope.count k
  · obtain ⟨n,bnd,hit⟩ := slot_inside k before
    have name : s.slotAt k i = some i := by
      by_cases same : s.sort = k <;>
        simp [TypeSubst.slotAt,p.rank,same,Nat.ne_of_lt before,before]
    have here := hit []
    rw [List.append_nil] at here
    simp only [name,here,hit,Shape.fill,if_neg (Nat.ne_of_lt bnd)]
  by_cases same : s.sort = k
  · subst k
    by_cases equal : i = scope.count s.sort
    · subst i
      simp only [slot_last,Shape.fill,TypeSubst.slotAt,p.rank,if_true,p.actual]
    · have after : (scope ++ [s.sort]).count s.sort ≤ i := by simp; omega
      simp only [slot_outside _ after,TypeSubst.slotAt,if_true,p.rank,if_neg equal,if_neg before]
      rw [slot_outside _ (by omega)]
      rfl
  · have after : (scope ++ [s.sort]).count k ≤ i := by simp [same]; omega
    simp only [slot_outside _ after,TypeSubst.slotAt,if_neg same]
    rw [slot_outside _ (by omega)]
    rfl

private theorem AtSlot.fill {s scope a} (p : AtSlot s scope a) (b : Ty) :
    shapeAt scope (s.act b) =
      Shape.fill (shape a) scope.length (shapeAt (scope ++ [s.sort]) b) := by
  cases b with
  | tvar i =>
    have hit := p.lookup .typeVar i 0
    rw [TypeSubst.act,TypeSubst.typeMap]
    cases pos : s.slotAt .typeVar i <;> rw [pos] at hit <;> exact hit
  | motive i xs =>
    have hit := p.lookup .motive i xs.length
    rw [TypeSubst.act]
    cases pos : s.slotAt .motive i <;> rw [pos] at hit
    · simp only [instMany,shape_map]
      exact hit
    · exact hit
  | arr _ _ b => exact congrArg Shape.fn (AtSlot.fill p b)
  | pi _ b => exact congrArg Shape.fn (AtSlot.fill p.index b)
  | allTy b => exact congrArg Shape.all (AtSlot.fill (p.next .typeVar) b)
  | allMotive _ b => exact congrArg Shape.all (AtSlot.fill (p.next .motive) b)
  | both l r =>
    simp only [TypeSubst.act,shapeAt,Shape.fill,AtSlot.fill p l,AtSlot.fill p r]
  | base t => cases t <;> rfl
  | _ => rfl
termination_by structural b

theorem shape_fill (k : ErasedKind) (a b : Ty) :
    shape ((TypeSubst.bind k 0 a).act b) = Shape.fill (shape a) 0 (shapeAt [k] b) := by
  have atZero : AtSlot (TypeSubst.bind k 0 a) [] a := by
    refine ⟨rfl,fun w => ⟨(· + w),?_⟩⟩
    exact TypeSubst.atWidth_zero a w
  exact atZero.fill b

theorem shape_type (b x) :
    shape (instTy b x) = Shape.fill (shape x) 0 (shapeAt [.typeVar] b) := by
  rw [← TypeSubst.type_zero,shape_fill]

-- Natural arguments affect the instantiated family, but they cannot
-- change its shape. Use the actual constant family in instMotive.
theorem shape_family (b p) :
    shape (instMotive b p) = Shape.fill (shape p) 0 (shapeAt [.motive] b) := by
  let s : TypeSubst := ⟨.motive,0,fun _ => p⟩
  have atZero : AtSlot s [] p := ⟨rfl,fun _ => ⟨id,(renAll_id p).symm⟩⟩
  have actual := atZero.fill b
  rw [show s.act b = instMotive b p from TypeSubst.motive_subst _ _] at actual
  exact actual

#print axioms Shape.merge_comm
#print axioms Shape.Approximates.trans
#print axioms shape_ren
#print axioms shape_normal
#print axioms shape_inst
#print axioms shape_type
#print axioms shape_family
end No.EventText.MixedReduct
