import ShapeArgument
import MixedContext

/- An application operand can be an erased type or motive. Its function,
   and the other constructors below, expose actual term occurrences. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)

def usesOperand (i : Nat) : Raw → Bool
  | .var j => i == j
  | .lam x => usesOperand (i+1) x
  | .app f _ | .proj _ f | .inj _ f => usesOperand i f
  | .pair l r => usesOperand i l || usesOperand i r
  | .cases x l r => usesOperand i x || usesOperand i l || usesOperand i r
  | _ => false

theorem Readback.term_occurrence {checked ks x p}
    (v : Readback checked ks x p) {i} (h : usesOperand i x) :
    ks[i]? = some .proof ∨ ks[i]? = some .index := by
  induction v generalizing i
  case natural =>
    rename_i raw _ read
    cases raw <;> simp [indexRaw,usesOperand] at h
    subst i
    simp [readIx,guard,Option.bind_eq_some_iff] at read
    exact .inr read.1
  case localVar slot =>
    rw [usesOperand,beq_iff_eq] at h
    exact .inl (h.symm ▸ slot)
  case global => contradiction
  case lam _ ih | intro _ ih | introTy _ ih | introMotive _ ih => exact ih (i:=i+1) h
  case pair _ _ l r => exact (Bool.or_eq_true_iff.mp h).elim l r
  case cases _ _ _ subject l r =>
    exact (Bool.or_eq_true_iff.mp h).elim (fun e => (Bool.or_eq_true_iff.mp e).elim subject l) r
  all_goals apply_assumption; exact h

-- The annotation of a converted lambda may differ from the syntax of
-- its source type. The two erased universal heads are still excluded.
theorem Readback.term_lambda {checked ks b p Γ a}
    (v : Readback checked ks (.lam b) p) (ok : Index.check Γ a p)
    (h : usesOperand 0 b) :
    (∀ x, normal a ≠ .allTy x) ∧ (∀ k x, normal a ≠ .allMotive k x) := by
  generalize raw : Raw.lam b = term at v
  induction v generalizing a
  case natural => rename_i _ x _ _; cases x <;> cases raw
  case convert _ ih =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [← ok.1]
    exact ih ok.2 raw
  all_goals cases raw
  case introTy src _ | introMotive src _ =>
    have seen := src.term_occurrence h
    simp at seen
  all_goals cases a <;> simp [Index.check] at ok
  all_goals simp [normal,arrow] <;> split <;> simp

#print axioms Readback.term_occurrence
#print axioms Readback.term_lambda
end No.EventText.MixedReduct

/- Classify a handler operand in the caller's lexical and global
   environment. When a result depends on an erased argument, use its
   checked raw payload at the original application. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)

def Layout.enterObject (env : Layout) (s : Shape) : Layout :=
  ⟨.proof::env.roles,s::env.slots⟩

-- A visible lexical use lets us rule out an erased payload. The
-- argument's known object shape then excludes a natural binder.
-- The body is inspected under a slot, with no term substitution.
def shapeFrom (payload : Raw → Shape) : Layout → Raw → Shape
  | env,.var i =>
    if env.roles[i]? = some .proof
    then env.slots[(env.roles.take i).count .proof]?.getD .unknown
    else .unknown
  | env,.atom n =>
    if n % 3 = 2 then env.slots[env.roles.count .proof + n/3]?.getD .unknown else .unknown
  | env,.app (.lam b) x =>
    let arg := shapeFrom payload env x
    if usesOperand 0 b && arg.knownObject then shapeFrom payload (env.enterObject arg) b
    else .unknown
  | env,.app f x => (shapeFrom payload env f).supply (payload x)
  | env,.pair a b => .both (shapeFrom payload env a) (shapeFrom payload env b)
  | env,.proj side t => (shapeFrom payload env t).arm side
  | env,.cases _ l r => Shape.merge (shapeFrom payload env l).result (shapeFrom payload env r).result
  | _,.lam _ => .fn .unknown
  | _,.inj .. => .object
  | _,_ => .unknown
termination_by structural _ t => t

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

private def Estimates (slots : List Shape) (Γ : List Ty) :=
  ∀ (i : Nat) a, Γ[i]? = some a → (slots[i]?.getD .unknown).Approximates (shape a)

private theorem Estimates.enter {slots Γ x a} (h : Estimates slots Γ)
    (ok : Shape.Approximates x (shape a)) : Estimates (x::slots) (a::Γ) := by
  rintro (_|i) b hit
  · obtain rfl := Option.some.inj hit; exact ok
  · exact h i b hit

-- A checked ordinary lambda also describes what its body will
-- return for any approximation of its normalized domain. This
-- includes a captured lexical slot under a checked conversion.
private structure Estimate (payload : Raw → Shape) (env : Layout) (t : Raw) (a : Ty) : Prop where
  shapeOk : (shapeFrom payload env t).Approximates (shape a)
  applied : ∀ {b q d c s}, t = .lam b → normal a = .arr q d c →
    Shape.Approximates s (shape d) →
    (shapeFrom payload (env.enterObject s) b).Approximates (shape c)

private theorem ordinary {payload env t a} (ok : (shapeFrom payload env t).Approximates (shape a))
    (plain : ∀ b, t ≠ .lam b) : Estimate payload env t a :=
  ⟨ok,fun eq => (plain _ eq).elim⟩

private theorem default_app {payload env t x} (plain : ∀ b, t ≠ .lam b) :
    shapeFrom payload env (.app t x) = (shapeFrom payload env t).supply (payload x) := by
  cases t <;> first | rfl | exact (plain _ rfl).elim

private theorem ordinary_app {payload env f x q d a}
    (fn : Estimate payload env f (arrow q d a))
    (arg : (shapeFrom payload env x).Approximates (shape d)) :
    (shapeFrom payload env (.app f x)).Approximates (shape a) := by
  by_cases abstraction : ∃ b, f = .lam b
  · obtain ⟨b,rfl⟩ := abstraction
    rw [shapeFrom]
    split
    · rename_i exactRole
      have distinct := Shape.excludes_nat arg (Bool.and_eq_true_iff.mp exactRole).2
      have old : d ≠ .base .nat := by rintro rfl; exact distinct rfl
      have new : normal d ≠ .base .nat := by
        intro eq
        exact distinct (by rw [← shape_normal,eq]; rfl)
      have typed : normal (arrow q d a) = .arr q (normal d) (normal a) := by
        rw [arrow,if_neg old,normal,arrow,if_neg new]
      rw [← shape_normal a]
      exact fn.applied rfl typed (by rwa [shape_normal])
    · exact .unknown
  · rw [default_app (not_exists.mp abstraction)]
    have hint := fn.shapeOk
    rw [shape_arrow] at hint
    exact Shape.supply_fn hint _

private theorem ordinary_erased {payload env f x a}
    (hot : ∀ b, f = Raw.lam b → ¬ usesOperand 0 b = true)
    (fallback : ((shapeFrom payload env f).supply (payload x)).Approximates (shape a)) :
    (shapeFrom payload env (.app f x)).Approximates (shape a) := by
  by_cases abstraction : ∃ b, f = .lam b
  · obtain ⟨b,rfl⟩ := abstraction
    rw [shapeFrom]
    split
    · rename_i used
      exact (hot _ rfl (Bool.and_eq_true_iff.mp used).1).elim
    · exact .unknown
  · rw [default_app (not_exists.mp abstraction)]
    exact fallback

private theorem Readback.result {checked ks t e Γ a slots} (payload : Raw → Shape)
    (typeOK : ∀ {ks x t}, TypePayload checked ks x t → (payload x).Approximates (shape t))
    (motiveOK : ∀ {ks x k p}, MotivePayload checked ks x k p → (payload x).Approximates (shape p))
    (view : Readback checked ks t e) (ok : Index.check Γ a e) (env : Estimates slots Γ) :
    Estimate payload ⟨ks,slots⟩ t a := by
  induction view generalizing Γ a slots with
  | localVar hit =>
    simp [Index.check] at ok
    refine ordinary ?_ (by simp)
    simp [shapeFrom,hit]
    exact env _ _ ok
  | @global _ i =>
    simp [Index.check] at ok
    have tag : objectKey i % 3 = 2 := by unfold objectKey; omega
    have key : objectKey i / 3 = i := by unfold objectKey; omega
    refine ordinary ?_ (by simp)
    simp [shapeFrom,tag,key]
    exact env _ _ ok
  | @natural _ x _ read =>
    apply ordinary
    · rw [shape_index _ read]
      exact .unknown
    · cases x <;> simp [indexRaw]
  | lam _ ih =>
    cases a <;> simp [Index.check] at ok
    refine ⟨.fn .unknown,?_⟩
    intro b q d c s eq typed arg
    cases eq
    rw [normal,arrow] at typed
    split at typed <;> try contradiction
    cases typed
    rw [shape_normal] at arg ⊢
    exact (ih ok.2 (env.enter arg)).shapeOk
  | intro | introTy | introMotive =>
    cases a <;> simp [Index.check] at ok
    all_goals
      refine ⟨?_,by intros; contradiction⟩
      first | exact .fn .unknown | exact .abstract
  | app _ _ fn arg =>
    simp only [Index.check,Bool.and_eq_true] at ok
    refine ordinary ?_ (by simp)
    exact ordinary_app (fn ok.1 env) (arg ok.2 env).shapeOk
  | @atNat _ f _ _ _ _ _ _ _ read _ fn =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,c⟩ := ok
    refine ordinary ?_ (by simp)
    rw [shape_normal,shape_inst]
    have hint := (fn c env).shapeOk
    by_cases abstraction : ∃ b, f = Raw.lam b
    · obtain ⟨b,rfl⟩ := abstraction
      simp only [shapeFrom,shape_index _ read,Shape.knownObject,Bool.and_false,
        Bool.false_eq_true,if_false]
      exact .unknown
    · rw [default_app (not_exists.mp abstraction)]
      exact Shape.supply_fn hint _
  | atTy src role fn =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ordinary ?_ (by simp)
    apply ordinary_erased
    · rintro b rfl used
      exact (src.term_lambda ok.2 used).1 _ rfl
    · rw [ok.1,shape_normal,shape_type]
      exact Shape.supply_all (fn ok.2 env).shapeOk (typeOK role)
  | atMotive src role fn =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ordinary ?_ (by simp)
    apply ordinary_erased
    · rintro b rfl used
      exact (src.term_lambda ok.2 used).2 _ _ rfl
    · rw [ok.1.1,shape_normal,shape_family]
      exact Shape.supply_all (fn ok.2 env).shapeOk (motiveOK role)
  | pair _ _ left right =>
    cases a <;> simp [Index.check] at ok
    refine ordinary ?_ (by simp)
    exact .both (left ok.1 env).shapeOk (right ok.2 env).shapeOk
  | fst _ pair =>
    rw [Index.check] at ok
    refine ordinary ?_ (by simp)
    exact Shape.arm_ok (pair ok env).shapeOk true
  | snd _ pair =>
    rw [Index.check] at ok
    refine ordinary ?_ (by simp)
    exact Shape.arm_ok (pair ok env).shapeOk false
  | inl | inr =>
    simp only [Index.check] at ok
    split at ok <;> try contradiction
    refine ordinary ?_ (by simp)
    exact .object
  | cases _ _ _ _ left right =>
    simp only [Index.check,Bool.and_eq_true] at ok
    have l := (left ok.1.2 env).shapeOk
    have r := (right ok.2 env).shapeOk
    rw [shape_arrow] at l r
    refine ordinary ?_ (by simp)
    exact Shape.merge_ok (Shape.result_ok l) (Shape.result_ok r)
  | convert _ ih =>
    simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := ih ok.2 env
    refine ⟨?_,?_⟩
    · rw [← shape_normal,← ok.1,shape_normal]
      exact h.shapeOk
    · rw [← ok.1]
      exact h.applied

theorem Readback.shape_ok {checked ks t e Γ a} (payload : Raw → Shape)
    (typeOK : ∀ {ks x t}, TypePayload checked ks x t → (payload x).Approximates (shape t))
    (motiveOK : ∀ {ks x k p}, MotivePayload checked ks x k p → (payload x).Approximates (shape p))
    (view : Readback checked ks t e) (ok : Index.check Γ a e) :
    (shapeFrom payload ⟨ks,Γ.map shape⟩ t).Approximates (shape a) := by
  have env : Estimates (Γ.map shape) Γ := by
    intro i a hit
    simp [hit]
    exact Shape.exact_shape _
  exact (view.result payload typeOK motiveOK ok env).shapeOk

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
