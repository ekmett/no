import EliminatorUsage
import Positivity

/- Quantitative checking of explicit LF application spines. The signature
   supplies closed global types. Locals use the original LF telescope,
   most recent first. Each type is relative to the older binders. -/
namespace No.Eliminators
open Explicit (Raw)
open Usage
open Kernel (Grade)

-- Expose transparent aliases on the application spine. The bound is
-- independent of the number of arguments. No reduction inside fields.
def expose (p : Prefix) : Nat → Raw → Raw
  | 0, t => t
  | n+1, t =>
    match (spine t).1 with
    | .atom i =>
      match p.body i with
      | some b => expose p n (apps b (spine t).2)
      | none => t
    | _ => t

private theorem congr {p f g} (h : Forward p f g) (xs) : Forward p (apps f xs) (apps g xs) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons _ _ ih => exact ih (.app h .refl)

theorem exposed (p n t) : Forward p t (expose p n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    rw [expose]
    split
    · rename_i i head
      split
      · rename_i b defn
        apply Forward.trans _ (ih _)
        have red := congr (Forward.delta defn) (spine t).2
        rwa [← head,spine_eq] at red
      · exact .refl
    · exact .refl

-- A map supplied as a lambda can be applied in a later domain. Contract
-- one exposed application without normalizing the substituted body.
def contract : Raw → Raw → Raw
  | .lam b,x => instantiate [x] 0 b
  | f,x => .app f x

theorem contracted (p : Prefix) (f x : Raw) : Forward p (.app f x) (contract f x) := by
  cases f with
  | lam => exact .beta
  | _ => exact .refl

-- A successful comparison always gives actual forward paths to
-- a common type, without a confluence axiom.
def aliases (p : Prefix) (n : Nat) : Raw → Raw
  | .atom i => expose p n (.atom i)
  | .app f x => contract (aliases p n f) (aliases p n x)
  | .pi q a b => .pi q (aliases p n a) (aliases p n b)
  | .both a b => .both (aliases p n a) (aliases p n b)
  | .neg a => .neg (aliases p n a)
  | t => t

theorem aliases_forward (p n t) : Forward p t (aliases p n t) := by
  induction t with
  | atom i => exact exposed p n _
  | app _ _ f x => exact .trans (.app f x) (contracted ..)
  | pi _ _ _ a b => exact .pi a b
  | both _ _ a b => exact .both a b
  | neg _ a => exact .neg a
  | _ => exact .refl

-- Both indices of the primitive natural predicates are erased.
abbrev comparisonType := Raw.pi .zero .nat (.pi .zero .nat .universe)

structure Signature where
  env : Prefix
  globals : Nat → Option Raw
  locals : Telescope
  fuel : Nat

-- Keep the unused telescope and already supplied arguments together.
-- Substitution into a domain cannot grow the remaining telescope.
structure Spine where
  rest : Raw
  args : List Raw := []
  flow : Flow := .skip

def Spine.ty (t : Spine) := instantiate t.args 0 t.rest

theorem instantiate_lift (x b : Raw) : instantiate [x] 0 (lift 1 0 b) = b := by
  simpa [← serial_parallel []] using cancel_lift [x] [] 0 b

namespace Signature

def agrees (s : Signature) (a b : Raw) := aliases s.env s.fuel a = aliases s.env s.fuel b

instance (s : Signature) (a b : Raw) : Decidable (s.agrees a b) :=
  inferInstanceAs (Decidable (aliases s.env s.fuel a = aliases s.env s.fuel b))

theorem common {s : Signature} {a b} (same : s.agrees a b) :
    ∃ t, Forward s.env a t ∧ Forward s.env b t := by
  refine ⟨_,aliases_forward s.env s.fuel a,?_⟩
  rw [show aliases s.env s.fuel a = _ from same]
  exact aliases_forward _ _ _

def fit (s : Signature) (a : Raw) (t : Spine) : Option Flow :=
  if s.agrees t.ty a then some t.flow else none

def push (f : Spine) (x : Raw) (accept : Raw → Option Flow) : Option Spine := do
  let .pi q a b := f.rest | failure
  let u ← accept (instantiate f.args 0 a)
  return ⟨b,x::f.args,.seq f.flow (Quantitative.arg q u)⟩

-- Follow only the function position. An unapplied lambda, product or
-- rigid head finishes the scan without inspecting any operands.
def headStep (s : Signature) : Raw → Option Raw
  | .atom i => s.env.body i
  | .app (.lam b) x => some (instantiate [x] 0 b)
  | .app f x => (s.headStep f).map (fun y => .app y x)
  | _ => none

-- This is the whole relative work allowance, not the LF depth bound.
-- The executable reader also charges for traversal and every copy.
def revealLimit : Nat := 32768 * 256

def reveal (s : Signature) : Nat → Raw → Raw
  | 0,t => t
  | n+1,t =>
    match s.headStep t with
    | none => t
    | some u => s.reveal n u

def revealed (s : Signature) (t : Raw) := s.reveal revealLimit t

-- Keep the lazy telescope for a syntactic product. If we have to
-- instantiate it, the resulting domains already contain the preceding
-- operands. Restart the argument list, keeping the original flow.
def view (s : Signature) (expand : Bool) (p : Spine) : Spine :=
  if expand then
    match p.rest with
    | .pi .. => p
    | _ =>
      let ty := p.ty
      match ty with
      | .pi .. => ⟨ty,[],p.flow⟩
      | _ => ⟨s.revealed ty,[],p.flow⟩
  else p

@[simp] theorem view_strict (s : Signature) (p : Spine) : s.view false p = p := rfl

theorem headStep_forward {s : Signature} {t u : Raw} (step : s.headStep t = some u) :
    Forward s.env t u := by
  induction t using headStep.induct generalizing u with
  | case1 i => exact .delta step
  | case2 b x =>
    rw [headStep] at step
    cases step
    exact .beta
  | case3 f x ne ih =>
    rw [headStep.eq_3 _ _ _ ne] at step
    obtain ⟨b,next,rfl⟩ := Option.map_eq_some_iff.mp step
    exact .app (ih next) .refl
  | case4 => simp_all [headStep]

theorem reveal_forward (s : Signature) (n : Nat) (t : Raw) :
    Forward s.env t (s.reveal n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    rw [reveal]
    split
    · exact .refl
    · exact .trans (headStep_forward ‹_›) (ih _)

theorem view_flow (s : Signature) (expand : Bool) (p : Spine) :
    (s.view expand p).flow = p.flow := by
  unfold view
  split <;> try rfl
  split <;> try rfl
  dsimp only
  split <;> rfl

theorem view_preserves (s : Signature) (expand : Bool) (p : Spine) (P : Raw → Prop)
    (initial : P p.rest) (subst : P p.ty)
    (step : ∀ t, P t → s.headStep t = none) : P (s.view expand p).rest := by
  unfold view
  split
  · split
    · exact initial
    · dsimp only
      split
      · exact subst
      · change P (s.revealed p.ty)
        have stop (n : Nat) : s.reveal n p.ty = p.ty := by
          cases n <;> simp [reveal,step _ subst]
        rw [revealed,stop]
        exact subst
  · exact initial

theorem view_forward (s : Signature) (expand : Bool) (p : Spine) :
    Forward s.env p.ty (s.view expand p).ty := by
  unfold view
  split
  · split
    · exact .refl
    · dsimp only
      split
      · simpa only [Spine.ty,← serial_parallel [],serial] using
          (show Forward s.env p.ty p.ty from .refl)
      · change Forward s.env p.ty (instantiate [] 0 (s.revealed p.ty))
        rw [← serial_parallel [],serial]
        exact reveal_forward ..
  · exact .refl

theorem view_pi {s : Signature} {expand : Bool} {p : Spine} {q a b}
    (hit : p.ty = .pi q a b) : (s.view expand p).ty = .pi q a b := by
  unfold view
  split
  · split
    · exact hit
    · rw [hit]
      simp only [Spine.ty,← serial_parallel [],serial]
  · exact hit

def asProduct : Bool → Raw → Raw → Raw → Bool
  | true,.pi .zero _ _,.universe,.pi .. => true
  | _,_,_,_ => false

-- Only the function must synthesize its type. Its product supplies
-- the type and grade for checking the next argument, including lambdas.
mutual
def infer (s : Signature) (t : Raw) (expand : Bool := false) : Option Spine :=
  match t with
  | .atom i => do return {rest := ← s.globals i}
  | .var i => do
    let (_,a) ← s.locals[i]?
    return {rest := lift (i+1) 0 a, flow := Quantitative.lookup (s.locals.map Prod.fst) i}
  | .nat => some {rest := .universe}
  | .num _ => some {rest := .nat}
  | .lt | .ne => some {rest := comparisonType}
  | .add | .mul => some {rest := .pi .one .nat (.pi .one .nat .nat)}
  | .app f x => do
    let head := s.view expand (← s.infer f expand)
    push head x (fun a => s.argument expand head.rest a x)
  | _ => none
termination_by sizeOf t * 4
decreasing_by all_goals simp_wf <;> omega

def check (s : Signature) (a t : Raw) (expand : Bool := false) : Option Flow :=
  match t with
  | .lam body => do
    let .pi q dom cod := aliases s.env s.fuel a | failure
    let u ← check {s with locals := (q,dom)::s.locals} cod body expand
    return Quantitative.scope q u
  | t => (s.infer t expand).bind (s.fit a)
termination_by sizeOf t * 4 + 1
decreasing_by all_goals simp_wf

-- The erased application is the only rule that introduces a literal
-- product as an operand. The substituted expected type must be type.
def argument (s : Signature) (expand : Bool) (rest a x : Raw) : Option Flow :=
  if asProduct expand rest a x then
    if (s.shape x).bind Kernel.classify = some .object then some .skip else none
  else s.check a x expand
termination_by sizeOf x * 4 + 3
decreasing_by all_goals simp_wf <;> omega

-- Sort formation uses the original strict checker at each atomic leaf.
def shape (s : Signature) : Raw → Option Kernel.Ty
  | .universe => some .sortTy
  | .pi q a b => do
    let dom ← shape s a
    let body ← shape {s with locals := (q,a) :: s.locals} b
    return .pi q dom body
  | t => do
    let _ ← s.check .universe t false
    return .atom
termination_by t => sizeOf t * 4 + 2
decreasing_by all_goals simp_wf <;> omega
end

def formed (s : Signature) (a : Raw) := (shape s a).bind Kernel.classify

@[simp] theorem argument_strict (s : Signature) (r a x : Raw) :
    s.argument false r a x = s.check a x := by rw [argument]; rfl

theorem argument_cases {s : Signature} {expand : Bool} {r d x : Raw} {u : Flow}
    (hit : s.argument expand r d x = some u) :
    s.check d x expand = some u ∨
      ∃ a b q l m, r = .pi .zero a b ∧ d = .universe ∧ x = .pi q l m ∧
        s.formed x = some .object ∧ u = .skip := by
  rw [argument] at hit
  split at hit
  · rename_i test
    unfold asProduct at test
    split at test <;> try contradiction
    split at hit <;> try contradiction
    cases hit
    exact .inr ⟨_,_,_,_,_,rfl,rfl,rfl,by assumption,rfl⟩
  · exact .inl hit

theorem argument_of_check {s : Signature} {expand : Bool} {a x : Raw} {u : Flow}
    (r : Raw) (ok : s.check a x expand = some u) :
    s.argument expand r a x = some u := by
  rw [argument]
  split
  · rename_i test
    unfold asProduct at test
    split at test <;> try contradiction
    simp [check,infer] at ok
  · exact ok

-- The existing record language has no field for a product binder
-- inside the caller. Every strict derivation stays in this grammar.
def plainTerm : Raw → Bool
  | .atom _ | .var _ | .num _ | .add | .mul | .lt | .ne | .nat => true
  | .app f x => plainTerm f && plainTerm x
  | .lam t => plainTerm t
  | _ => false

theorem lambda {s : Signature} {a b u} {expand : Bool} (ok : s.check a (.lam b) expand = some u) :
    ∃ q dom cod v, aliases s.env s.fuel a = .pi q dom cod ∧
      check {s with locals := (q,dom)::s.locals} cod b expand = some v ∧
      u = Quantitative.scope q v := by
  rw [check] at ok
  split at ok <;> try contradiction
  rename_i q dom cod h
  obtain ⟨v,body,out⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨q,dom,cod,v,h,body,(Option.some.inj out).symm⟩

theorem lambda_app (s : Signature) (b x : Raw) : s.infer (.app (.lam b) x) = none := by
  simp [infer]

theorem convert {s : Signature} {a b t u} (ok : s.check a t = some u)
    (same : s.agrees a b) : s.check b t = some u := by
  unfold agrees at same
  cases t <;> simpa only [check,Option.bind_eq_some_iff,fit,agrees,same] using ok

def consume (s : Signature) (t : Spine) (xs : List Raw) : Option Spine :=
  xs.foldlM (fun f x => push f x (fun a => s.check a x)) t

theorem infer_apps (s : Signature) (h : Raw) (xs : List Raw) :
    s.infer (apps h xs) = (s.infer h).bind fun t => s.consume t xs := by
  induction xs generalizing h with
  | nil => simp [apps,consume]
  | cons x xs ih =>
    change s.infer (apps (.app h x) xs) = _
    rw [ih]
    simp [infer,consume,List.foldlM_cons,Option.bind_assoc]

theorem check_apps {s : Signature} {i ty} (decl : s.globals i = some ty) (a xs) :
    s.check a (apps (.atom i) xs) = (s.consume {rest := ty} xs).bind (s.fit a) := by
  have neutral : ∀ t, apps (.atom i) xs ≠ .lam t := by
    intro t bad
    have h := congrArg (fun y => (spine y).1) bad
    simp [spine_apps,spine] at h
  rw [check.eq_2 _ _ _ _ neutral]
  simp [infer_apps,infer,decl]

theorem consume_cons (s : Signature) (a b q args u x xs) :
    s.consume ⟨.pi q a b,args,u⟩ (x::xs) =
      (s.check (instantiate args 0 a) x).bind fun v =>
        s.consume ⟨b,x::args,.seq u (Quantitative.arg q v)⟩ xs := by
  simp [consume,List.foldlM_cons,push,Option.bind_assoc]

theorem consume_nil (s : Signature) (f) : s.consume f [] = some f := rfl

-- A checked function can be used at its ascribed type, including when
-- the head names a transparent alias of the expected product.
def applyAt (s : Signature) (product : Raw) (t : Raw) : Option Spine := do
  let .app f x := t | failure
  let u ← s.check product f
  push {rest := product,flow := u} x (fun a => s.check a x)

def checkAt (s : Signature) (goal product t : Raw) :=
  (s.applyAt product t).bind (s.fit goal)

theorem app {s : Signature} {f x a b q u v} (fn : s.check (.pi q a b) f = some u)
    (arg : s.check a x = some v) :
    s.applyAt (.pi q a b) (.app f x) = some ⟨b,[x],.seq u (Quantitative.arg q v)⟩ := by
  have id : instantiate [] 0 a = a := (serial_parallel [] a).symm
  simp [applyAt,fn,push,id,arg]

theorem arrow {s : Signature} {f x a b q u v goal}
    (fn : s.check (.pi q a (lift 1 0 b)) f = some u)
    (arg : s.check a x = some v) (target : s.agrees b goal) :
    s.checkAt goal (.pi q a (lift 1 0 b)) (.app f x) = some (.seq u (Quantitative.arg q v)) := by
  simp [checkAt,app fn arg,fit,Spine.ty,instantiate_lift,target]

abbrev Action := Signature → Raw → Raw → Option (Raw × Flow)

-- Enter only lambdas present in the term. The result type may itself
-- still be a product at the point where the action fires.
def under (act : Action) (s : Signature) (goal : Raw) : Raw → Option (Raw × Flow)
  | .lam body => do
    let .pi q a b := goal | failure
    let (t,u) ← under act {s with locals := (q,a)::s.locals} b body
    return (.lam t,Quantitative.scope q u)
  | t => act s goal t

def ascribed (product : Raw) : Action := fun s goal t =>
  return (t,← s.checkAt goal product t)

-- Exposing more products cannot change an existing successful
-- derivation. The inferred spine, pending operands and grades agree.
private theorem preserve (t : Raw) (s : Signature) :
    (∀ p, s.infer t = some p → s.infer t true = some p) ∧
      ∀ a u, s.check a t = some u → s.check a t true = some u := by
  have both (s : Signature) (e : Raw) (ne : ∀ t, e ≠ .lam t)
      (keep : ∀ p, s.infer e = some p → s.infer e true = some p) :
      ∀ a u, s.check a e = some u → s.check a e true = some u := by
    intro a u ok
    rw [check.eq_2 _ _ _ _ ne] at ok ⊢
    obtain ⟨p,hit,fit⟩ := Option.bind_eq_some_iff.mp ok
    rw [keep p hit]
    exact fit
  induction t generalizing s with
  | app f x ih arg =>
    have kept (p : Spine) (ok : s.infer (.app f x) = some p) :
        s.infer (.app f x) true = some p := by
      rw [infer] at ok ⊢
      obtain ⟨⟨ty,xs,v⟩,head,step⟩ := Option.bind_eq_some_iff.mp ok
      rw [(ih s).1 _ head]
      cases ty <;> try contradiction
      simp only [Option.bind_eq_bind,Option.bind_some,view_strict] at step ⊢
      unfold push at step ⊢
      simp only [view,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff] at step ⊢
      obtain ⟨w,checked,result⟩ := step
      rw [argument_strict] at checked
      exact ⟨w,argument_of_check _ ((arg s).2 _ _ checked),result⟩
    exact ⟨kept,both s _ (by simp) kept⟩
  | lam t ih =>
    refine ⟨by simp [infer],?_⟩
    intro a u ok
    obtain ⟨q,x,y,v,found,body,rfl⟩ := lambda ok
    rw [check]
    simp only [found]
    rw [(ih _).2 _ _ body]
    rfl
  | _ =>
    constructor
    · simp only [infer]; exact fun _ h => h
    · apply both _ _ (by simp)
      simp only [infer]; exact fun _ h => h

theorem check_expand {s : Signature} {a t : Raw} {u : Flow}
    (hit : s.check a t = some u) : s.check a t true = some u :=
  (preserve t s).2 a u hit

theorem infer_expand {s : Signature} {t : Raw} {p : Spine}
    (hit : s.infer t = some p) : s.infer t true = some p :=
  (preserve t s).1 p hit

private theorem plain (t : Raw) (s : Signature) :
    (∀ p, s.infer t = some p → plainTerm t) ∧
      ∀ a u, s.check a t = some u → plainTerm t := by
  induction t generalizing s with
  | app f x fn arg =>
    have checked (p : Spine) (hit : s.infer (.app f x) = some p) : plainTerm (.app f x) := by
      rw [infer] at hit
      obtain ⟨head,read,step⟩ := Option.bind_eq_some_iff.mp hit
      simp only [push,view_strict] at step
      split at step <;> try contradiction
      obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp step
      rw [argument_strict] at ok
      exact Bool.and_eq_true_iff.mpr ⟨(fn s).1 _ read,(arg s).2 _ _ ok⟩
    refine ⟨checked,?_⟩
    intro a u ok
    rw [check.eq_2 _ _ _ _ (by simp)] at ok
    obtain ⟨p,hit,_⟩ := Option.bind_eq_some_iff.mp ok
    exact checked p hit
  | lam t ih =>
    refine ⟨by simp [infer],?_⟩
    intro a u hit
    obtain ⟨_,_,_,_,_,body,_⟩ := lambda hit
    exact (ih _).2 _ _ body
  | _ => simp [plainTerm,check,infer]

theorem check_plain {s : Signature} {a t : Raw} {u : Flow}
    (hit : s.check a t = some u) : plainTerm t := (plain t s).2 a u hit

#print axioms argument_cases
#print axioms argument_of_check
#print axioms check_plain

end Signature

#print axioms exposed
#print axioms aliases_forward
#print axioms Signature.common
#print axioms Signature.headStep_forward
#print axioms Signature.reveal_forward
#print axioms Signature.view_preserves
#print axioms Signature.view_forward
#print axioms Signature.view_pi
#print axioms Signature.view_flow
#print axioms Signature.check_expand
#print axioms Signature.infer_expand
#print axioms Signature.lambda
#print axioms Signature.lambda_app
#print axioms Signature.check_apps
#print axioms Signature.convert
#print axioms Signature.app
#print axioms Signature.arrow
end No.Eliminators
