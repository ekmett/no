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

-- Only the function must synthesize its type. Its product supplies
-- the type and grade for checking the next argument, including lambdas.
mutual
def infer (s : Signature) : Raw → Option Spine
  | .atom i => do return {rest := ← s.globals i}
  | .var i => do
    let (_,a) ← s.locals[i]?
    return {rest := lift (i+1) 0 a, flow := Quantitative.lookup (s.locals.map Prod.fst) i}
  | .nat => some {rest := .universe}
  | .num _ => some {rest := .nat}
  | .add | .mul => some {rest := .pi .one .nat (.pi .one .nat .nat)}
  | .app f x => do push (← s.infer f) x (fun a => s.check a x)
  | _ => none
termination_by t => sizeOf t * 2
decreasing_by all_goals simp_wf <;> omega

def check (s : Signature) (a : Raw) : Raw → Option Flow
  | .lam body => do
    let .pi q dom cod := aliases s.env s.fuel a | failure
    let u ← check {s with locals := (q,dom)::s.locals} cod body
    return Quantitative.scope q u
  | t => (s.infer t).bind (s.fit a)
termination_by t => sizeOf t * 2 + 1
decreasing_by all_goals simp_wf
end

theorem lambda {s : Signature} {a b u} (ok : s.check a (.lam b) = some u) :
    ∃ q dom cod v, aliases s.env s.fuel a = .pi q dom cod ∧
      check {s with locals := (q,dom)::s.locals} cod b = some v ∧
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
  rw [check.eq_2 _ _ _ neutral]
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

end Signature

#print axioms exposed
#print axioms aliases_forward
#print axioms Signature.common
#print axioms Signature.lambda
#print axioms Signature.lambda_app
#print axioms Signature.check_apps
#print axioms Signature.convert
#print axioms Signature.app
#print axioms Signature.arrow
end No.Eliminators
