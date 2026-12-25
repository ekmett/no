import DependentBranch

/- Check open applications of object methods with the existing Core
   verifier. Every lexical slot binds an object. A grade-zero object
   still has an address in both representations. -/
namespace No.EventText.Subject.Method
open Eliminators
open Explicit (Raw)
open CoreReduct

-- Nullary families and fixed tags inhabit disjoint sets of Core
-- atoms. A product depending on a field has no simple translation.
def simple (pred : Nat) : Raw → Option Raw
  | .nat => some .nat
  | .atom i => some (.atom (2*i))
  | .app (.atom k) (.num n) => if k = pred then some (.atom (2*n+1)) else none
  | .pi q a b => return .pi q (← simple pred a) (← simple pred b)
  | _ => none

theorem fixed_tag {pred n : Nat} {t : Raw} (hit : simple pred t = some (.atom (2*n+1))) :
    t = .app (.atom pred) (.num n) := by
  cases t with
  | app f x =>
    cases f <;> try simp [simple] at hit
    cases x <;> simp [simple] at hit
    obtain ⟨rfl,eq⟩ := hit
    simp only [Raw.app.injEq,Raw.num.injEq,true_and]
    omega
  | _ => simp [simple,Option.bind_eq_some_iff] at hit <;> omega

#print axioms fixed_tag

def objectType (pred : Nat) (t : Raw) :=
  (simple pred t).bind (Explicit.readTy [])

structure Context where
  pred : Nat
  graph : Graph
  scope : Telescope
  limit : Nat

def Context.global (c : Context) (i : Nat) :=
  (c.graph.globals (objectKey i)).bind (objectType c.pred)

-- Preserve the source ordinals even across unused declarations.
-- The term translation below excludes all unrepresented positions.
def Context.types (c : Context) : Option Core.Ctx := do
  let localTypes ← c.scope.reverse.mapM (fun b => objectType c.pred b.2)
  return localTypes ++ (List.range c.limit).map fun i => (c.global i).getD .nat

def Context.grades (c : Context) :=
  c.scope.reverse.map Prod.fst ++ List.replicate c.limit Kernel.Grade.many

def translate (c : Context) (n : Nat) : Raw → Option (Raw × Core.Term)
  | .var i => if i < n then some (.var i,.var i) else none
  | .atom k => do
    let i := k/3
    guard (k = objectKey i ∧ i < c.limit ∧ (c.global i).isSome)
    return (.var (n+i),.var (n+i))
  | .app f a => do
    let (x,u) ← translate c n f
    let (y,v) ← translate c n a
    return (.app x y,.app u v)
  | .lam b => do
    let (x,u) ← translate c (n+1) b
    return (.lam x,.lam u)
  | _ => none

variable {c : Context} {n : Nat} {t a : Raw} {e : Core.Term}

private theorem termSlot {i n : Nat} (bound : i < n) :
    Slot (List.replicate n true) i i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ]
    cases i with
    | zero => exact .here
    | succ i => exact .term (ih (by omega))

private theorem lexical (valid : translate c n t = some (a,e)) :
    Erasure (List.replicate n true) t e := by
  induction t generalizing n a e <;>
    simp [translate,guard,Option.bind_eq_some_iff] at valid
  case var _ =>
    obtain ⟨bound,rfl,rfl⟩ := valid
    exact .var (termSlot bound)
  case atom k =>
    obtain ⟨⟨key,_⟩,rfl,rfl⟩ := valid
    generalize k/3 = i at *
    subst k
    simpa using (Erasure.global (i:=i) (ks:=List.replicate n true))
  case app _ _ ih ik =>
    obtain ⟨_,_,l,_,_,r,rfl,rfl⟩ := valid
    exact .app (ih l) (ik r)
  case lam _ ih =>
    obtain ⟨_,_,h,rfl,rfl⟩ := valid
    exact .lam (by simpa [List.replicate_succ] using ih h)

private theorem formals {k} (valid : translate c n (closeLams k t) = some (a,e)) :
    Formal (List.replicate n true) (List.replicate k true) (closeLams k t) e := by
  induction k generalizing a n e with
  | zero => exact .stop (lexical valid)
  | succ k ih =>
    simp [closeLams,translate,Option.bind_eq_some_iff] at valid
    obtain ⟨_,_,hit,rfl,rfl⟩ := valid
    rw [List.replicate_succ,closeLams]
    apply Formal.term
    simpa only [List.replicate_succ] using ih hit

private theorem fields {xs ys} (ok : List.mapM (translate c n) xs = some ys) :
    let args := ys.map (some ∘ Prod.snd)
    Actual (List.replicate n true) xs args ∧ args.map Option.isSome = List.replicate xs.length true := by
  induction xs generalizing ys with
  | nil => cases ok;exact ⟨.nil,rfl⟩
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,read,_,more,rfl⟩ := ok
    obtain ⟨tail,length⟩ := ih more
    exact ⟨.term (lexical read) tail,by simpa [List.replicate_succ] using congrArg (List.cons true) length⟩

def Context.budget (c : Context) (live : Bool) :=
  List.replicate (Replay.slots c.scope) live

structure Application (c : Context) (decl goal body : Raw) (xs : List Raw) where
  types : Core.Ctx
  target : Core.Ty
  head : Raw × Core.Term
  actual : List (Raw × Core.Term)
  proof : Core.Evidence
  annotation : Raw
  declared : simple c.pred decl = some annotation
  inferred : (Explicit.infer (types.map some) (some target)
    (apps (.ann annotation head.1) (actual.map Prod.fst))).map Explicit.Checked.term = some proof
  context : c.types = some types
  result : objectType c.pred goal = some target
  function : translate c c.scope.length (closeLams xs.length body) = some head
  arguments : xs.mapM (translate c c.scope.length) = some actual
  exact : Core.erase proof = applyArgs head.2 (actual.map (some ∘ Prod.snd))
  checked : Quantitative.verify types c.grades target proof (c.budget true) = some (c.budget false)

-- Only the application before beta receives an annotation. Core
-- reconstructs that evidence, then checks its result and open budget.
def application (c : Context) (decl goal body : Raw) (xs : List Raw) :
    Option (Application c decl goal body xs) := do
  let ⟨types,context⟩ ← c.types.attach
  let ⟨target,result⟩ ← (objectType c.pred goal).attach
  let ⟨head,fn⟩ ← (translate c c.scope.length (closeLams xs.length body)).attach
  let ⟨actual,args⟩ ← (xs.mapM (translate c c.scope.length)).attach
  let ⟨annotation,declared⟩ ← (simple c.pred decl).attach
  let term := apps (.ann annotation head.1) (actual.map Prod.fst)
  let ⟨e,inferred⟩ ← (Explicit.infer (types.map some) (some target) term).attach
  if valid : Core.erase e.term = applyArgs head.2 (actual.map (some ∘ Prod.snd)) ∧
      Quantitative.verify types c.grades target e.term (c.budget true) = some (c.budget false) then
    return ⟨types,target,head,actual,e.term,annotation,declared,
      congrArg (Option.map Explicit.Checked.term) inferred,context,result,fn,args,valid.1,valid.2⟩
  failure

theorem Application.use {decl goal body xs} (app : Application c decl goal body xs) :
    Footprint.Uses (Quantitative.flow c.grades app.target app.proof)
      (Footprint.full (Replay.slots c.scope)) := by
  apply (Footprint.exhausts ..).mp
  have ok := app.checked
  unfold Quantitative.verify at ok
  split at ok <;> first | contradiction | exact ok

theorem Application.reduce {decl goal body xs} (app : Application c decl goal body xs) :
    ∃ out, Erasure (List.replicate c.scope.length true) (instantiate xs.reverse 0 body)
          (Core.erase out) ∧
      Core.Steps (Core.erase app.proof) (Core.erase out) ∧
      Core.check app.types app.target out ∧
      Quantitative.verify app.types c.grades app.target out =
        Quantitative.verify app.types c.grades app.target app.proof := by
  obtain ⟨actual,width⟩ := fields app.arguments
  have formal := formals (a:=app.head.1) (e:=app.head.2) app.function
  rw [←width] at formal
  obtain ⟨_,u,raw,_,erased,steps⟩ := formal.apply actual
  rw [(beta_parallel xs body).1] at raw
  cases raw
  rw [←app.exact] at steps
  have ok := app.checked
  unfold Quantitative.verify at ok
  split at ok <;> try contradiction
  next verified =>
    obtain ⟨out,rfl,valid,same⟩ := Quantitative.same_verifier verified.2.2 app.use steps
    exact ⟨out,erased,steps,valid,same⟩

#print axioms Application.reduce
end No.EventText.Subject.Method
