import HandlerFields
import ProjectedOpen
import DefinitionAction

/- A single deterministic weak-head transition. The next redex is on
   the elimination spine. A supplied argument is never traversed.
   Stuck heads and constructor calls are left to the caller. -/
namespace No.EventText.Weak
open Index IndexEvents Usage MixedReduct
open Explicit (Raw)
open Eliminators (Prefix Forward instantiate Earlier)

abbrev Library := Nat → Option (Raw × Proof)

def Installed (lib : Library) (root : List Ty) (registry : Prefix) : Prop :=
  ∀ {slot t p}, lib slot = some (t,p) →
    registry.body (objectKey slot) = some t ∧ Earlier registry (objectKey slot) t ∧
      Definition root slot t p

inductive Rule where
  | beta
  | delta (slot : Nat)
  | proj (left : Bool)
  deriving DecidableEq

structure Move where
  rule : Rule
  result : Raw
  act : Proof → Option Proof

def Move.under (f : Demand) (m : Move) :=
  { m with result := f.fill m.result, act := carry f m.act }

def step (lib : Library) (env : Layout) : Raw → Option Move
  | .atom key => do
    let slot := key / 3
    guard (key = objectKey slot)
    let (body,p) ← lib slot
    return ⟨.delta slot,body,replaceGlobal env.roles p⟩
  | .app (.lam b) x => do
    guard (resumable env x && CoreReduct.fitsFields b [x])
    return ⟨.beta,instantiate [x] 0 b,betaProof env.roles x⟩
  | .proj side (.pair l r) =>
    some ⟨.proj side,if side then l else r,chooseSide side⟩
  | .app f x => (step lib env f).map (Move.under (.arg x))
  | .proj side t => (step lib env t).map (Move.under (.proj side))
  | .cases t l r => (step lib env t).map (Move.under (.cases l r))
  | _ => none

variable {lib : Library} {env : Layout} {x : Raw} {m : Move}
  {obj : List Ty} {registry : Prefix}

def Acts (env : Layout) (x y : Raw) (act : Proof → Option Proof) (obj : List Ty) :=
  ∀ {ctx gs}, Extension ⟨[],obj,Index.signature obj⟩ ⟨env.roles,ctx,gs⟩ →
    Motion env x y act ctx gs

structure Sound (env : Layout) (obj : List Ty) (registry : Prefix) (x : Raw) (m : Move) : Prop where
  demanded : ∀ b, ¬ MethodStep.inert b x
  reduces : Forward registry x m.result
  action : Acts env x m.result m.act obj

private theorem Sound.under (ok : Sound env obj registry x m)
    (f : Demand) (outer : f.outer) :
    Sound env obj registry (f.fill x) (m.under f) := by
  constructor
  · intro b
    cases f <;> simp [Demand.outer,Demand.fill,MethodStep.inert,ok.demanded] at outer ⊢
  · exact Demand.map_forward ok.reduces [f]
  · intro ctx gs ext a p slots view typed fit
    exact Motion.wrap (ok.demanded false) (ok.action ext) f outer slots view typed fit

theorem step_sound (known : Installed lib obj registry) (hit : step lib env x = some m) :
    Sound env obj registry x m := by
  fun_induction step lib env x generalizing m
  case case1 key =>
    simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨eq,t,p,read,rfl⟩ := hit
    obtain ⟨bind,_,valid⟩ := known read
    rw [eq]
    refine ⟨?_,.delta bind,?_⟩
    · intro b; simp [MethodStep.inert,objectKey]
    · intro ctx gs ext a e slots view checked fit
      exact valid.openAt ext slots view checked fit
  case case2 b x =>
    simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨ok,_⟩,rfl⟩ := hit
    refine ⟨by simp [MethodStep.inert],.beta,?_⟩
    intro ctx gs _ a e slots view checked fit
    exact Motion.beta ok b ctx gs slots view checked fit
  case case3 side l r =>
    obtain rfl := Option.some.inj hit
    refine ⟨by simp [MethodStep.inert],?_,?_⟩
    · cases side
      · exact .right
      · exact .left
    · intro ctx gs _ a p slots view checked fit
      exact Motion.choose env ctx gs side l r slots view checked fit
  all_goals try contradiction
  all_goals
    obtain ⟨prev,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    rename_i ih
    first | exact (ih found).under (.arg _) rfl
          | exact (ih found).under (.proj _) rfl
          | exact (ih found).under (.cases _ _) rfl

#print axioms step_sound

-- Each accepted state bounds the next descent. The beta rule also
-- checks the substitution's dimensions before instantiating its body.
def runSteps (lib : Library) (env : Layout) : Nat → Raw → Option (List Move)
  | 0,_ => some []
  | n+1,t => do
    let m ← step lib env t
    guard (CoreReduct.fitsFields m.result [])
    let rest ← runSteps lib env n m.result
    return m::rest

def finish : Raw → List Move → Raw
  | t,[] => t
  | _,m::rest => finish m.result rest

def applySteps : List Move → Proof → Option Proof
  | [],p => some p
  | m::rest,p => (m.act p).bind (applySteps rest)

theorem finish_append (t front rest) :
    finish t (front ++ rest) = finish (finish t front) rest := by
  induction front generalizing t with
  | nil => rfl
  | cons m ms ih => exact ih m.result

theorem applySteps_append (front rest p) :
    applySteps (front ++ rest) p = (applySteps front p).bind (applySteps rest) := by
  induction front generalizing p with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.cons_append,applySteps,Option.bind_assoc]
    rw [show applySteps (ms ++ rest) = _ from funext ih]

theorem runSteps_add (lib env i j x) :
    runSteps lib env (i+j) x = (runSteps lib env i x).bind fun front =>
      (runSteps lib env j (finish x front)).map (front ++ ·) := by
  induction i generalizing x with
  | zero => simp [runSteps,finish]
  | succ i ih =>
    rw [Nat.succ_add,runSteps,runSteps]
    cases found : step lib env x with
    | none => rfl
    | some m =>
      by_cases fits : CoreReduct.fitsFields m.result [] = true
      · simp only [guard,if_pos fits,Option.bind_eq_bind,Option.pure_def,Option.bind_some,ih]
        cases runSteps lib env i m.result <;> simp [finish]
        rename_i prefixSteps
        cases runSteps lib env j (finish m.result prefixSteps) <;> rfl
      · simp [guard,fits]; rfl

variable {n : Nat} {ms : List Move}

theorem runSteps_length (hit : runSteps lib env n x = some ms) : ms.length = n := by
  induction n generalizing x ms with
  | zero => cases hit; rfl
  | succ i ih =>
    simp [runSteps,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨m,_,_,rest,tail,rfl⟩ := hit
    rw [List.length_cons,ih tail]

theorem split {front rest : List Move} (hit : runSteps lib env n x = some (front ++ rest)) :
    runSteps lib env front.length x = some front ∧
      runSteps lib env rest.length (finish x front) = some rest := by
  rw [← runSteps_length hit,List.length_append,runSteps_add] at hit
  obtain ⟨xs,first,eq⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ys,next,same⟩ := Option.map_eq_some_iff.mp eq
  have length := runSteps_length first
  have prefixEq : xs = front := by
    have left := congrArg (List.take front.length) same
    simpa [List.take_append_of_le_length (show front.length ≤ xs.length by omega),
      ← length] using left
  subst xs
  cases List.append_cancel_left same
  exact ⟨first,next⟩

-- Fuel is only a bound. No longer prefix can start from the same
-- term after a terminal head has been reached.
private theorem no_more {k rest} (hit : runSteps lib env n x = some ms)
    (last : step lib env (finish x ms) = none)
    (other : runSteps lib env k x = some rest) : k ≤ n := by
  by_cases later : k ≤ n
  · exact later
  obtain ⟨d,rfl⟩ : ∃ d, k = n+(d+1) := ⟨k-(n+1),by omega⟩
  rw [runSteps_add,hit,Option.bind_some,runSteps,last] at other
  contradiction

theorem terminal_unique {k rest}
    (hit : runSteps lib env n x = some ms) (last : step lib env (finish x ms) = none)
    (other : runSteps lib env k x = some rest) (endAt : step lib env (finish x rest) = none) :
    k = n ∧ rest = ms := by
  have same := Nat.le_antisymm (no_more hit last other) (no_more other endAt hit)
  subst k
  exact ⟨rfl,Option.some.inj (other.symm.trans hit)⟩

theorem transition {front rest : List Move}
    (hit : runSteps lib env n x = some (front ++ m::rest)) :
    step lib env (finish x front) = some m ∧ CoreReduct.fitsFields m.result [] := by
  have next := (split hit).2
  simp [runSteps,guard,Option.bind_eq_some_iff] at next
  obtain ⟨_,step,bound,_,_,rfl,_⟩ := next
  exact ⟨step,bound⟩

theorem acts (known : Installed lib obj registry) (hit : runSteps lib env n x = some ms) :
    Forward registry x (finish x ms) ∧ Acts env x (finish x ms) (applySteps ms) obj := by
  induction n generalizing x ms with
  | zero =>
    cases hit
    refine ⟨.refl,?_⟩
    intro ctx gs _ a p slots view typed fit
    exact Motion.refl env x ctx gs slots view typed fit
  | succ i ih =>
    simp [runSteps,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨m,next,_,rest,tail,rfl⟩ := hit
    have now := step_sound known next
    obtain ⟨later,kept⟩ := ih tail
    refine ⟨.trans now.reduces later,?_⟩
    intro ctx gs ext a p slots view typed fit
    exact follow (now.action ext) (kept ext) slots view typed fit

-- The caller frames are fixed for the entire sequence. Every prefix
-- has an annotation in the original judgment with the same residual.
theorem verified_prefix {h dag g k fs goal e front rest}
    (graph : readGraph h dag = some g)
    (roles : bodyLayout k (layout obj) goal = some env)
    (known : Installed lib obj registry)
    (hit : runSteps lib env (n+1) x = some (front ++ rest))
    (src : Represents g (closeLams k (Demand.plug fs x)) e)
    (ok : Index.verify obj goal e) :
    let tgt := closeLams k (Demand.plug fs (finish x front))
    Forward registry (closeLams k (Demand.plug fs x)) tgt ∧
    ∃ out, applyIn (applySteps front) k fs e = some out ∧
      View [] tgt out ∧ Index.verify obj goal out ∧
      run (out.flow (Index.signature obj)) = run (e.flow (Index.signature obj)) := by
  obtain ⟨forward,action⟩ := acts known (split hit).1
  simp [runSteps,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨m,next,_⟩ := hit
  refine ⟨close_forward (Demand.map_forward forward fs) k,?_⟩
  apply verified_local graph roles ((step_sound known next).demanded true) _ src ok
  intro ctx gs ext a p slots view typed fit
  exact Motion.start graph (action ext) slots view typed fit

#print axioms runSteps_add
#print axioms terminal_unique
#print axioms transition
#print axioms acts
#print axioms verified_prefix
end No.EventText.Weak
