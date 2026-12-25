import ShapeArgument
import MixedContext

/- Classify a handler operand in the caller's lexical and global
   environment. When a result depends on an erased argument, use its
   checked raw payload at the original application. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)

def shapeFrom (payload : Raw → Shape) (env : Layout) : Raw → Shape
  | .var i =>
    if env.roles[i]? = some .proof
    then env.slots[(env.roles.take i).count .proof]?.getD .unknown
    else .unknown
  | .atom n =>
    if n % 3 = 2 then env.slots[env.roles.count .proof + n/3]?.getD .unknown else .unknown
  | .app f x => (shapeFrom payload env f).supply (payload x)
  | .pair a b => .both (shapeFrom payload env a) (shapeFrom payload env b)
  | .proj side t => (shapeFrom payload env t).arm side
  | .cases _ l r => Shape.merge (shapeFrom payload env l).result (shapeFrom payload env r).result
  | .lam _ => .fn .unknown
  | .inj .. => .object
  | _ => .unknown

def inferShape := shapeFrom argumentShape

-- A derived term may no longer have graph addresses for its erased
-- arguments. Keep exactly the components independent of their shapes.
def stableShape := shapeFrom fun _ => .unknown

private theorem shape_index {payload ks x v} (slots : List Shape) (read : readIx ks x = some v) :
    shapeFrom payload ⟨ks,slots⟩ (indexRaw x) = .unknown := by
  cases x with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    simp [indexRaw,shapeFrom,read.1]
  | _ => rfl

theorem Readback.shape_ok {checked ks t e Γ a} (payload : Raw → Shape)
    (typeOK : ∀ {ks x t}, TypePayload checked ks x t → (payload x).Approximates (shape t))
    (motiveOK : ∀ {ks x k p}, MotivePayload checked ks x k p → (payload x).Approximates (shape p))
    (view : Readback checked ks t e) (ok : Index.check Γ a e) :
    (shapeFrom payload ⟨ks,Γ.map shape⟩ t).Approximates (shape a) := by
  induction view generalizing Γ a with
  | localVar hit =>
    simp [Index.check] at ok
    simp [shapeFrom,hit,ok]
    exact Shape.exact_shape _
  | @global _ i =>
    simp [Index.check] at ok
    have tag : objectKey i % 3 = 2 := by unfold objectKey; omega
    have key : objectKey i / 3 = i := by unfold objectKey; omega
    simp [shapeFrom,tag,key,ok]
    exact Shape.exact_shape _
  | natural read =>
    rw [shape_index _ read]
    exact .unknown
  | lam | intro | introTy | introMotive =>
    cases a <;> simp [Index.check] at ok
    all_goals first | exact .fn .unknown | exact .abstract
  | app _ _ fn _ =>
    simp only [Index.check,Bool.and_eq_true] at ok
    have f := fn ok.1
    rw [shape_arrow] at f
    exact Shape.supply_fn f _
  | atNat _ _ _ fn =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,c⟩ := ok
    rw [shape_normal,shape_inst]
    exact Shape.supply_fn (fn c) _
  | atTy _ payload fn =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,shape_normal,shape_type,shapeFrom]
    exact Shape.supply_all (fn ok.2) (typeOK payload)
  | atMotive _ payload fn =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1.1,shape_normal,shape_family,shapeFrom]
    exact Shape.supply_all (fn ok.2) (motiveOK payload)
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
    exact .object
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

theorem CheckedView.shape_ok {h dag g ks t e Γ a} (graph : readGraph h dag = some g)
    (view : CheckedView g ks t e) (ok : Index.check Γ a e) :
    (inferShape ⟨ks,Γ.map shape⟩ t).Approximates (shape a) := by
  refine Readback.shape_ok argumentShape ?_ ?_ view ok
  · rintro _ _ _ ⟨_,_,exp,arg⟩
    rw [type_argument_shape graph exp arg]
    exact Shape.exact_shape _
  · rintro _ _ _ _ ⟨_,_,_,exp,arg⟩
    rw [motive_argument_shape graph exp arg]
    exact Shape.exact_shape _

theorem View.stable {ks t e Γ a} (view : View ks t e) (ok : Index.check Γ a e) :
    (stableShape ⟨ks,Γ.map shape⟩ t).Approximates (shape a) :=
  Readback.shape_ok _ (fun _ => .unknown) (fun _ => .unknown) view ok

#print axioms View.stable
#print axioms CheckedView.shape_ok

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

private theorem read_head {ks f a} (read : readTy ks f = some a) :
    typeHead (typeSlots ks) f.dataRaw := by
  simp [readTy,guard,Option.bind_eq_some_iff] at read
  exact resolved read.2.1

private theorem type_head_exp {h dag g n i x ks a}
    (graph : readGraph h dag = some g) (exp : g.expand n i = some x)
    (ty : typeArg g ks i = some a) : typeHead (typeSlots ks) x := by
  obtain ⟨f,shape,read⟩ := Option.bind_eq_some_iff.mp ty
  rw [Graph.expand_type graph shape exp]
  exact read_head read

private theorem typeHead_close (n slots t) :
    typeHead slots (closeLams n t) = typeHead (List.replicate n false ++ slots) t := by
  induction n generalizing slots with
  | zero => rfl
  | succ n ih => rw [closeLams,typeHead,ih,List.replicate_succ',List.append_assoc]; rfl

-- Generated eliminators add a final erased subject to the motive.
-- This affects the raw cutoff but consumes no natural argument.
def motiveRoles (dependent : Bool) (width : Nat) : Roles :=
  (if dependent then [.proof] else []) ++ List.replicate width .index

theorem motive_payload {h dag g n i x ks j width p}
    (graph : readGraph h dag = some g) (exp : g.expand n i = some x)
    (arg : motiveArg g ks j i width = some p) :
    ∃ body t, peelLams g (width + if g.dependent j then 1 else 0) i = some body ∧
      g.typeForm body = some t ∧
      x = closeLams (width + if g.dependent j then 1 else 0) t.dataRaw ∧
      readTy (motiveRoles (g.dependent j) width ++ ks) t = some p := by
  obtain ⟨body,lams,ty⟩ := motiveArg_iff.mp arg
  obtain ⟨t,hit,read⟩ := Option.bind_eq_some_iff.mp ty
  obtain ⟨_,_,expr,rfl⟩ := Graph.expand_peel lams exp
  rw [Graph.expand_type graph hit expr]
  have count : (if g.dependent j then width+1 else width) =
      width + if g.dependent j then 1 else 0 := by cases g.dependent j <;> rfl
  rw [count] at lams ⊢
  exact ⟨body,t,lams,hit,rfl,read⟩

private theorem motive_head_exp {h dag g n i x ks j k p}
    (graph : readGraph h dag = some g) (exp : g.expand n i = some x)
    (ty : motiveArg g ks j i k = some p) : typeHead (typeSlots ks) x := by
  obtain ⟨_,_,_,_,rfl,read⟩ := motive_payload graph exp ty
  have head := read_head read
  rw [typeHead_close]
  cases dep : g.dependent j <;>
    simpa [motiveRoles,typeSlots,dep,List.map_replicate,List.replicate_succ] using head

#print axioms motive_payload

private theorem natural_head {ks x v} (read : readIx ks x = some v) :
    typeHead (typeSlots ks) (indexRaw x) = false := by
  cases x with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    simp [typeHead,typeSlots,indexRaw,read.1]
  | _ => rfl

-- A motive may have explicit lambdas for natural arguments and a
-- final projected subject. Neither kind binds a type variable here.
def erasedField (ks : Roles) (x : Raw) := typeHead (typeSlots ks) x

theorem erased_not_index {ks x i} (yes : erasedField ks (indexRaw x)) (read : readIx ks x = some i) :
    False := Bool.noConfusion (yes.symm.trans (natural_head read))

theorem not_type {h dag g n i ks x v a} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : readIx ks x = some v)
    (ty : typeArg g ks i = some a) : False :=
  erased_not_index (type_head_exp graph exp ty) read

theorem not_motive {h dag g n i ks x v j k p} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : readIx ks x = some v)
    (ty : motiveArg g ks j i k = some p) : False :=
  erased_not_index (motive_head_exp graph exp ty) read

private def Masks (ks : Roles) (slots : List Bool) :=
  ∀ (i : Nat) (k : Kind), ks[i]? = some k → k = .index ∨ k = .proof → slots[i]?.getD false = false

private theorem Masks.enter {ks slots} (h : Masks ks slots) (role : Kind) :
    Masks (role::ks) (false::slots) := by
  rintro (_|i) k hit live
  · rfl
  · exact h i k hit live

private theorem View.term_head {ks x e} (view : View ks x e)
    {slots} (mask : Masks ks slots) : typeHead slots x = false := by
  induction view generalizing slots with
  | localVar hit => exact mask _ _ hit (.inr rfl)
  | global => simp [typeHead,objectKey]
  | @natural _ t _ read =>
    cases t with
    | var i =>
      simp [readIx,guard,Option.bind_eq_some_iff] at read
      exact mask _ _ read.1 (.inl rfl)
    | _ => rfl
  | lam _ ih | intro _ ih | introTy _ ih | introMotive _ ih => exact ih (mask.enter _)
  | app _ _ ih _ | atNat _ _ _ ih | atTy _ _ ih | atMotive _ _ ih | convert _ ih => exact ih mask
  | _ => rfl

theorem erased_not_term {ks x e} (yes : erasedField ks x) (view : View ks x e) : False := by
  have mask : Masks ks (typeSlots ks) := by
    rintro i k hit (rfl|rfl) <;> simp [typeSlots,hit]
  exact Bool.noConfusion (yes.symm.trans (view.term_head mask))

#print axioms erased_not_term
#print axioms erased_not_index

-- Shape and role supply different information. An erased motive can
-- look like a function, and an ordinary application may return nat.
-- Only their conjunction justifies object substitution.
def eligible (env : Layout) (x : Raw) : Bool :=
  !erasedField env.roles x && (inferShape env x).knownObject

structure ObjectRole (env : Layout) (x : Raw) : Prop where
  proper : ∀ {h dag g} {objects : List Ty} {u}, readGraph h dag = some g →
    objects.map shape = env.slots → CheckedView g env.roles x u →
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
  · rintro header dag graph Γ u read rfl view ok
    exact Shape.excludes_nat (CheckedView.shape_ok read view ok) yes.2 rfl
  · rintro _ _ rfl read
    unfold inferShape at yes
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
    exact yes.proper graph clean (arg.checkedView graph) (Bool.and_eq_true_iff.mp ok).2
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
