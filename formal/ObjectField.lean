import MethodShape
import MixedContext

/- Classify a handler operand in the caller's lexical and global
   environment. Keep precisely the information about its type that
   survives renaming, conversion and arithmetic instantiation. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)

-- The object answer means any non-natural type. A known function or
-- product contains more information. The unknown answer proves nothing.
inductive Shape.Approximates : Shape → Shape → Prop
  | unknown : Approximates .unknown t
  | object : t ≠ .nat → Approximates .object t
  | nat : Approximates .nat .nat
  | fn : Approximates x y → Approximates (.fn x) (.fn y)
  | both : Approximates a x → Approximates b y → Approximates (.both a b) (.both x y)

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

private theorem exact_shape (x : Shape) : x.Approximates x := by
  induction x with
  | unknown => exact .unknown
  | nat => exact .nat
  | object => exact .object (by decide)
  | fn _ ih => exact .fn ih
  | both _ _ l r => exact .both l r

private theorem result_ok {x y : Shape} (h : x.Approximates (.fn y)) :
    x.result.Approximates y := by
  cases h with
  | fn body => exact body
  | _ => exact .unknown

private theorem erased {x : Shape} (h : x.Approximates .object) (y) :
    x.result.Approximates y := by
  cases h <;> exact .unknown

private theorem arm_ok {x a b : Shape} (h : x.Approximates (.both a b)) (side) :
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
  | .object,t | t,.object => t
  | .nat,.nat => .nat
  | .fn t,.fn u => .fn (merge t u)
  | .both t u,.both v w => .both (merge t v) (merge u w)
  | _,_ => .unknown

theorem merge_comm (s t : Shape) : merge s t = merge t s := by
  induction s generalizing t <;> cases t <;> simp_all [merge]

private theorem merge_ok {s t r : Shape} (left : s.Approximates r)
    (right : t.Approximates r) : (merge s t).Approximates r := by
  induction left generalizing t with
  | unknown => cases t <;> exact right
  | object valid =>
    cases right with
    | unknown => exact .object valid
    | object proper => exact .object proper
    | nat => exact .nat
    | fn h => exact .fn h
    | both l r => exact .both l r
  | nat =>
    cases right with
    | unknown | object | nat => exact .nat
  | fn h ih =>
    cases right with
    | unknown | object => exact .fn h
    | fn r => exact .fn (ih r)
  | both l r ih ik =>
    cases right with
    | unknown | object => exact .both l r
    | both a b => exact .both (ih a) (ik b)

end Shape

def inferShape (env : Layout) : Raw → Shape
  | .var i =>
    if env.roles[i]? = some .proof
    then env.slots[(env.roles.take i).count .proof]?.getD .unknown
    else .unknown
  | .atom n =>
    if n % 3 = 2 then env.slots[env.roles.count .proof + n/3]?.getD .unknown else .unknown
  | .app f _ => (inferShape env f).result
  | .pair a b => .both (inferShape env a) (inferShape env b)
  | .proj side t => (inferShape env t).arm side
  | .cases _ l r => Shape.merge (inferShape env l).result (inferShape env r).result
  | .lam _ | .inj .. => .object
  | _ => .unknown

private theorem shape_index {ks x v} (slots : List Shape) (read : readIx ks x = some v) :
    inferShape ⟨ks,slots⟩ (indexRaw x) = .unknown := by
  cases x with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    simp [indexRaw,inferShape,read.1]
  | _ => rfl

theorem View.shape_ok {ks t e Γ a} (view : View ks t e) (ok : Index.check Γ a e) :
    (inferShape ⟨ks,Γ.map shape⟩ t).Approximates (shape a) := by
  induction view generalizing Γ a with
  | localVar hit =>
    simp [Index.check] at ok
    simp [inferShape,hit,ok]
    exact Shape.exact_shape _
  | @global _ i =>
    simp [Index.check] at ok
    have tag : objectKey i % 3 = 2 := by unfold objectKey; omega
    have key : objectKey i / 3 = i := by unfold objectKey; omega
    simp [inferShape,tag,key,ok]
    exact Shape.exact_shape _
  | natural read =>
    rw [shape_index _ read]
    exact .unknown
  | lam | intro | introTy | introMotive =>
    cases a <;> simp [Index.check] at ok
    all_goals exact .object (by simp [shape])
  | app _ _ fn _ =>
    simp only [Index.check,Bool.and_eq_true] at ok
    have f := fn ok.1
    rw [shape_arrow] at f
    exact Shape.result_ok f
  | atNat _ _ _ fn =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,c⟩ := ok
    rw [shape_normal,shape_inst]
    exact Shape.result_ok (fn c)
  | atTy _ fn =>
    simp only [Index.check,Bool.and_eq_true] at ok
    exact Shape.erased (fn ok.2) _
  | atMotive _ fn =>
    simp only [Index.check,Bool.and_eq_true] at ok
    exact Shape.erased (fn ok.2) _
  | pair _ _ left right =>
    cases a <;> simp [Index.check] at ok
    exact .both (left ok.1) (right ok.2)
  | fst _ pair =>
    rw [Index.check] at ok
    exact Shape.arm_ok (pair ok) true
  | snd _ pair =>
    rw [Index.check] at ok
    exact Shape.arm_ok (pair ok) false
  | inl | inr =>
    simp only [Index.check] at ok
    split at ok <;> try contradiction
    exact .object (by simp [shape])
  | cases _ _ _ _ left right =>
    simp only [Index.check,Bool.and_eq_true] at ok
    have l := left ok.1.2
    have r := right ok.2
    rw [shape_arrow] at l r
    exact Shape.merge_ok (Shape.result_ok l) (Shape.result_ok r)
  | convert _ ih =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [← shape_normal,← ok.1,shape_normal]
    exact ih ok.2

#print axioms Shape.merge_comm
#print axioms View.shape_ok

-- A type can begin with a type variable or a motive. A lambda
-- spelling an erased motive introduces only natural or proof binders.
-- Neither kind can head a type application in the same telescope.
private def typeSlots (ks : Roles) :=
  ks.map fun k => decide (k = .typeVar ∨ k = .motive)

private def typeHead (slots : List Bool) : Raw → Bool
  | .var i => slots[i]?.getD false
  | .atom n => n % 3 != 2
  | .app f _ => typeHead slots f
  | .lam b => typeHead (false :: slots) b
  | .nat | .pi .. | .both .. | .neg .. => true
  | _ => false

private theorem through_apps (slots : List Bool) (f xs) :
    typeHead slots (Eliminators.apps f xs) = typeHead slots f := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih (.app f a)

private theorem resolved {ks f args a} (ok : resolve ks f args = some a) :
    typeHead (typeSlots ks) f.dataRaw := by
  induction f generalizing args a with
  | atom i =>
    cases i
    · rfl
    · simp [typeHead,Form.dataRaw]
  | head =>
    simp [typeHead,Form.dataRaw]
  | bound i =>
    cases args <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    simp [typeSlots,typeHead,Form.dataRaw,ok.1]
  | motive i xs =>
    cases args <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    simp [typeSlots,typeHead,Form.dataRaw,through_apps,ok.1]
  | tyArg _ _ ih _ | natArg _ _ ih =>
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp ok
    exact ih hit
  | _ => rfl

private theorem type_head_exp {h dag g n i x ks a}
    (graph : readGraph h dag = some g) (exp : g.expand n i = some x)
    (ty : typeArg g ks i = some a) : typeHead (typeSlots ks) x := by
  obtain ⟨f,shape,read⟩ := Option.bind_eq_some_iff.mp ty
  simp [readTy,guard,Option.bind_eq_some_iff] at read
  rw [Graph.expand_type graph shape exp]
  exact resolved read.2.1

private theorem typeHead_close (n slots t) :
    typeHead slots (closeLams n t) = typeHead (List.replicate n false ++ slots) t := by
  induction n generalizing slots with
  | zero => rfl
  | succ n ih => rw [closeLams,typeHead,ih,List.replicate_succ',List.append_assoc]; rfl

private theorem motive_head_exp {h dag g n i x ks j k p}
    (graph : readGraph h dag = some g) (exp : g.expand n i = some x)
    (ty : motiveArg g ks j i k = some p) : typeHead (typeSlots ks) x := by
  obtain ⟨_,lams,body⟩ := motiveArg_iff.mp ty
  obtain ⟨_,_,expr,rfl⟩ := Graph.expand_peel lams exp
  have head := type_head_exp graph expr body
  rw [typeHead_close]
  cases dep : g.dependent j <;> simpa [typeSlots,dep,List.map_replicate,List.replicate_succ] using head

private theorem natural_head {ks x v} (read : readIx ks x = some v) :
    typeHead (typeSlots ks) (indexRaw x) = false := by
  cases x with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    simp [typeHead,typeSlots,indexRaw,read.1]
  | _ => rfl

theorem not_type {h dag g n i ks x v a} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : readIx ks x = some v)
    (ty : typeArg g ks i = some a) : False := by
  have incompatible := type_head_exp graph exp ty
  rw [natural_head read] at incompatible
  contradiction

theorem not_motive {h dag g n i ks x v j k p} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : readIx ks x = some v)
    (ty : motiveArg g ks j i k = some p) : False := by
  have incompatible := motive_head_exp graph exp ty
  rw [natural_head read] at incompatible
  contradiction

-- Shape and role supply different information. An erased motive can
-- look like a function, and an ordinary application may return nat.
-- Only their conjunction justifies object substitution.
def eligible (env : Layout) (x : Raw) : Bool :=
  !typeHead (typeSlots env.roles) x && (inferShape env x).knownObject

structure ObjectRole (env : Layout) (x : Raw) : Prop where
  proper : ∀ {objects : List Ty} {u}, objects.map shape = env.slots → View env.roles x u →
    Index.check objects (.base .nat) u → False
  index : ∀ {v u}, x = indexRaw v → readIx env.roles v = some u → False
  type : ∀ {h dag g n i a}, readGraph h dag = some g → g.expand n i = some x →
    typeArg g env.roles i = some a → False
  motive : ∀ {h dag g n i j k p}, readGraph h dag = some g → g.expand n i = some x →
    motiveArg g env.roles j i k = some p → False

theorem object_role {env x} (yes : eligible env x) : ObjectRole env x := by
  obtain ⟨roles,slots⟩ := env
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true'] at yes
  constructor
  · rintro Γ u rfl view ok
    exact Shape.excludes_nat (view.shape_ok ok) yes.2 rfl
  · rintro _ _ rfl read
    rw [shape_index _ read] at yes
    exact Bool.noConfusion yes.2
  · intro _ _ _ _ _ _ graph exp ty
    exact Bool.noConfusion ((type_head_exp graph exp ty).symm.trans yes.1)
  · intro _ _ _ _ _ _ _ _ graph exp ty
    exact Bool.noConfusion ((motive_head_exp graph exp ty).symm.trans yes.1)

theorem normal_nat {a : Ty} (eq : normal a = .base .nat) : a = .base .nat := by
  cases a with
  | arr => simp [normal,arrow] at eq; split at eq <;> contradiction
  | base => exact eq
  | _ => contradiction

theorem ObjectRole.application {h dag g env f x e a} {objects : List Ty} (graph : readGraph h dag = some g)
    (clean : objects.map shape = env.slots) (yes : ObjectRole env x) (hot : ¬ MethodStep.inert false f)
    (rep : Evidence g env.roles (.app f x) e) (ok : Index.check objects a e) :
    ∃ q d p u, e = .app q d p u ∧ d ≠ .base .nat ∧ Evidence g env.roles f p ∧ Evidence g env.roles x u := by
  cases rep.expose graph (fun h => hot h.1) with
  | app fn arg =>
    refine ⟨_,_,_,_,rfl,?_,fn,arg⟩
    rintro rfl
    exact yes.proper clean (arg.view graph) (Bool.and_eq_true_iff.mp ok).2
  | derived _ read => exact (yes.index rfl read).elim
  | atNat _ exp idx =>
    obtain ⟨_,rfl,read⟩ := argument_read graph exp idx
    exact (yes.index rfl read).elim
  | atTy _ exp ty => exact (yes.type graph exp ty).elim
  | atMotive _ _ exp motive => exact (yes.motive graph exp motive).elim

#print axioms not_type
#print axioms not_motive
#print axioms object_role
#print axioms ObjectRole.application
end No.EventText.MixedReduct
