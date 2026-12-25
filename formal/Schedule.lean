import CoverageText
import Totality

/- A clause schedule on the projected LF spines. Input coverage and every
   result inversion share lexical levels. The continuation must accept
   *all* matching returned constructors with the preceding bindings fixed.
   Fields stand for opaque terms. LF conversion and inhabitation of their
   dependent types remain outside this projection. -/
namespace No.Coverage.Schedule
open No.Totality

structure Call where
  position : Nat
  family : String
  inputs : Row
  result : P

inductive Slot where
  | param (hidden : Bool)
  | premise (family : String) (args : Row) (result : P)

structure Clause where
  name : String
  slots : List Slot
  inputs : Row
  result : P

-- A recursive field is identified by the level of its constructor
-- argument. The argument can itself take graded hypotheses.
structure Argument where
  level : Nat
  grade : Kernel.Grade
  domain : P

structure Field where
  level : Nat
  grade : Kernel.Grade
  args : List Argument
  domain : P
  hidden : Bool

-- Free constructor tree arguments are printed as visible applications.
def Field.ordinary (f : Field) := decide (f.grade = .many ∧ f.hidden = false)

-- A declaration's implicit indices and the block telescope have
-- distinct namespaces. The first parameters of the telescope are
-- erased witnesses supplied by the preceding context.
structure Schema where
  name : String
  indices : Row
  parameters : Nat
  telescope : List Argument
  -- References to a local declaration are its position in this block.
  levels : ∀ (i : Nat) (x : Argument), telescope[i]? = some x → x.level = i

structure Plan where
  family : String
  names : List String
  order : Nat
  inputs : Row
  axes : List Axis
  output : P
  choices : List (P × P)
  clauses : List Clause
  fields : List Field
  world : List Schema
  -- A local rule can mention the scheduled family itself. The reader
  -- resolves its identity before a structural interpretation renames roles.
  relation : Option Nat := none

def Clause.params (r : Clause) :=
  r.slots.zipIdx.filterMap fun (b,i) => match b with
    | .param _ => some i
    | _ => none

def Clause.calls (r : Clause) :=
  r.slots.zipIdx.filterMap fun (b,i) => match b with
    | .premise family args y => some (Call.mk i family args y)
    | _ => none

def vars : P → List Nat
  | .var i => [i]
  | .symbol _ => []
  | .app f x => vars f ++ vars x

def learn (xs : Row) := xs.flatMap vars
def observed (ks : List Nat) (y : P) := ks ++ vars y
def Closed (p : P) := vars p = []
def Filled (s : Sub) (ks : List Nat) := ∀ k ∈ ks, Closed (s k)
def Agree (s t : Sub) (ks : List Nat) := ∀ k ∈ ks, t k = s k
def request (s : Sub) (xs : Row) := xs.map (act s)

theorem agree {s t : Sub} {x : P} (h : Agree s t (vars x)) :
    act t x = act s x := by
  induction x with
  | var i => exact h i (by simp [vars])
  | symbol => rfl
  | app f x l r =>
    simp only [Agree,vars,List.forall_mem_append] at h
    rw [act,act,l h.1,r h.2]

private theorem closed {s : Sub} {x : P} :
    Closed (act s x) ↔ Filled s (vars x) := by
  induction x <;> simp_all [Closed,Filled,vars,act] <;> grind

theorem request_eq {s t xs} (h : Agree s t (learn xs)) :
    request t xs = request s xs := by
  apply List.map_congr_left
  intro x mem
  exact agree (fun i hi => h i (by simp [learn]; exact ⟨x,mem,hi⟩))

private theorem filled {s xs} (h : ∀ x ∈ request s xs, Closed x) :
    Filled s (learn xs) := by
  intro i hi
  simp [learn] at hi
  obtain ⟨x,mem,atIx⟩ := hi
  exact closed.mp (h _ (List.mem_map_of_mem mem)) i atIx

-- The output family is a single schema in the formal inputs. Instantiating
-- it at each actual call prevents an inversion for a different call being
-- supplied in its place.
def target (p : Plan) (xs : Row) := act (assignment xs) p.output

private theorem target_act {p : Plan} {xs} (s : Sub)
    (bound : ∀ i ∈ vars p.output, i < xs.length) :
    act s (target p xs) = target p (request s xs) := by
  unfold target
  rw [compose]
  apply agree
  intro i hi
  have := bound i hi
  simp [assignment,request,this]

-- A canonical output has a declared outer constructor with compatible
-- indices. The constructor's local variables use a fresh namespace.
def Compatible (p : Plan) (ty value : P) :=
  ∃ q ∈ p.choices, ∃ u : Sub, act u q.1 = value ∧ act u q.2 = ty

abbrev Result (p : Plan) (xs : Row) :=
  { y : P // Closed y ∧ Compatible p (target p xs) y }

private def shift (n : Nat) (q : P × P) :=
  let localVar := fun i => P.var (n+1+i)
  (act localVar q.1, act localVar q.2)

def inversion (p : Plan) (n : Nat) (ks : List Nat) (c : Call) : Matrix :=
  ⟨ks.map P.var ++ [.var n],
    [⟨.var n,target p c.inputs,p.choices.map (shift n)⟩],
    [ks.map P.var ++ [c.result]]⟩

variable {p : Plan} {r : Clause} {c : Call}

private theorem invert {s n ks}
    (ok : validate (inversion p n ks c) = true)
    (bound : ∀ i ∈ ks, i < n)
    (scope : ∀ i ∈ vars (target p c.inputs), i ∈ ks)
    (schema : ∀ i ∈ vars p.output, i < c.inputs.length)
    (y : Result p (request s c.inputs)) :
    ∃ t, Agree s t ks ∧ act t c.result = y.val := by
  obtain ⟨q,mem,u,term,ty⟩ := y.property.2
  let env : Sub := fun i => if i < n then s i else if i = n then y.val else u (i - (n+1))
  have prior : Agree s env ks := fun i hi => by simp [env,bound i hi]
  have returned : env n = y.val := by simp [env]
  have localVar (x : P) : act env (act (fun i => P.var (n+1+i)) x) = act u x := by
    rw [compose]
    have eq : act env ∘ (fun i => P.var (n+1+i)) = u := by
      funext i
      simp [act,env,show ¬n+1+i<n by omega,show n+1+i ≠ n by omega]
    rw [eq]
  have selected : Selection (inversion p n ks c).axes
      [(target p c.inputs,(shift n q).2),(.var n,(shift n q).1)] :=
    .pick (List.mem_map_of_mem mem) .nil
  have sat : Satisfies env [(target p c.inputs,(shift n q).2),(.var n,(shift n q).1)] := by
    have eq : act env (target p c.inputs) = act s (target p c.inputs) :=
      agree (fun i hi => prior i (scope i hi))
    simp only [Satisfies,List.forall_mem_cons,shift,act,localVar,eq,term,ty,returned,
      target_act s schema]
    simp
  obtain ⟨t,fixed,matched⟩ := output_coverage ks (.var n) c.result rfl rfl ok selected sat
  exact ⟨t,fun i hi => (fixed i hi).trans (prior i hi),matched.trans returned⟩

def size : P → Nat
  | .app f x => size f + size x + 1
  | _ => 1

def rank (p : Plan) (xs : Row) := size (xs[p.order]?.getD (.var 0))

def decreases (i : Nat) (r : Clause) (c : Call) : Bool :=
  match r.inputs[i]?, c.inputs[i]? with
  | some (.app f x),some (.var i) => (vars f ++ vars x).contains i
  | _,_ => false

theorem strict {j : Nat} (smaller : decreases j r c = true) (s) :
    size ((request s c.inputs)[j]?.getD (.var 0)) <
      size ((request s r.inputs)[j]?.getD (.var 0)) := by
  have le {i} {x : P} (hit : i ∈ vars x) : size (s i) ≤ size (act s x) := by
    induction x with
    | symbol => contradiction
    | var j => simp [vars] at hit; subst i; exact Nat.le_refl _
    | app f y l h =>
      rw [act,size]
      rcases List.mem_append.mp hit with left | right
      · have := l left; omega
      · have := h right; omega
  unfold decreases at smaller
  split at smaller
  · rename_i f x i lhs rhs
    simp only [request,List.getElem?_map,lhs,rhs,Option.map_some,Option.getD_some,act,size]
    rcases List.mem_append.mp (List.contains_iff.mp smaller) with l | r
    · have := le l; omega
    · have := le r; omega
  · contradiction

def fitting (p : Plan) (r : Clause) : Matrix :=
  ⟨[r.result,target p r.inputs],[],p.choices.map fun q => [q.1,q.2]⟩

-- Every call resolves to one member before checking the arity,
-- result indices, order, and scope under its own telescope.
structure Callees where
  Member : Type
  resolve : Call → Option Member
  plan : Member → Plan

def Callees.single (p : Plan) : Callees := ⟨Unit,fun _ => some (),fun _ => p⟩

variable {d : Callees}

-- A direct constructor belongs to the caller. Forwarding a whole
-- answer additionally requires the callee's declared constructors and
-- the return type instantiated at this exact request.
def forwards (d : Callees) (p : Plan) (r : Clause) (c : Call) : Bool :=
  decide (r.result = c.result) && (d.resolve c).any fun m =>
    let q := d.plan m
    decide (target p r.inputs = target q c.inputs ∧ p.choices = q.choices)

def produces (d : Callees) (p : Plan) (r : Clause) : Bool :=
  r.calls.any (forwards d p r) || validate (fitting p r)

def Admits (d : Callees) (s : Sub) (c : Call) :=
  ∀ m, d.resolve c = some m →
    Compatible (d.plan m) (act s (target (d.plan m) c.inputs)) (act s c.result)

private theorem produces_ok (ok : produces d p r = true) (s : Sub)
    (premises : ∀ c ∈ r.calls, Admits d s c) :
    Compatible p (act s (target p r.inputs)) (act s r.result) := by
  rcases Bool.or_eq_true_iff.mp ok with forwarded | direct
  · obtain ⟨c,mem,h⟩ := List.any_eq_true.mp forwarded
    simp only [forwards,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at h
    obtain ⟨answer,m,found,ty,choices⟩ := h
    rw [answer,ty]
    unfold Compatible
    rw [choices]
    exact premises c mem m found
  · obtain ⟨row,mem,u,eq⟩ := all_cases direct (s:=s) .nil (by simp [Satisfies])
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact ⟨q,hq,u,by simpa [fitting] using eq⟩

def checkSpineBy (d : Callees)
    (r : Clause) (needed : List Nat) (check : List Nat → Call → d.Member → Bool) :
    List Nat → List Call → Bool
  | ks,[] => needed.all ks.contains
  | ks,c::cs => (d.resolve c).any fun member =>
    let p := d.plan member
    c.inputs.length == p.inputs.length &&
    ks.all (· < r.slots.length) &&
    (learn c.inputs).all (fun i => ks.contains i && i < c.position) &&
    (vars (target p c.inputs)).all ks.contains &&
    (vars c.result).all (fun i => r.params.contains i && i < c.position) &&
    check ks c member &&
    checkSpineBy d r needed check (observed ks c.result) cs

theorem checkSpineBy.each {needed test ks cs}
    {Q : Call → Prop} (ok : checkSpineBy d r needed test ks cs = true)
    (step : ∀ prior c m, d.resolve c = some m → test prior c m = true → Q c) :
    ∀ c ∈ cs, Q c := by
  induction cs generalizing ks with
  | nil => simp
  | cons c cs ih =>
    rw [checkSpineBy,Option.any_eq_true] at ok
    obtain ⟨m,found,ok⟩ := ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact List.forall_mem_cons.mpr ⟨step ks c m found (Bool.and_eq_true_iff.mp first).2,ih rest⟩

theorem checkSpineBy.weaken {needed needed' test test' ks cs}
    (ok : checkSpineBy d r needed test ks cs = true)
    (keep : ∀ i ∈ needed', i ∈ needed)
    (step : ∀ prior c, c ∈ cs → ∀ m, d.resolve c = some m →
      test prior c m = true → test' prior c m = true) :
    checkSpineBy d r needed' test' ks cs = true := by
  induction cs generalizing ks with
  | nil =>
    exact List.all_eq_true.mpr fun i hi => List.all_eq_true.mp ok i (keep i hi)
  | cons c cs ih =>
    rw [checkSpineBy,Option.any_eq_true] at ok ⊢
    obtain ⟨m,found,ok⟩ := ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨scope,checked⟩ := Bool.and_eq_true_iff.mp first
    exact ⟨m,found,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨scope,step ks c (by simp) m found checked⟩,
       ih rest (fun prior b hb => step prior b (List.mem_cons_of_mem _ hb))⟩⟩

def callsBy (d : Callees) (order : Clause → Call → d.Member → Bool) (r : Clause) :=
  checkSpineBy d r (r.params ++ vars r.result) fun ks c m =>
    order r c m && validate (inversion (d.plan m) r.slots.length ks c)

abbrev checkCalls (p : Plan) := callsBy (.single p) (fun r c _ => decreases p.order r c)

def headFits (p : Plan) (r : Clause) : Bool :=
  r.inputs.length == p.inputs.length &&
  (learn r.inputs ++ vars r.result).all r.params.contains

def validBy (d : Callees) (p : Plan) (order : Clause → Call → d.Member → Bool)
    (r : Clause) : Bool :=
  headFits p r && callsBy d order r (learn r.inputs) r.calls && produces d p r

abbrev valid (p : Plan) := validBy (.single p) p (fun r c _ => decreases p.order r c)

def inputCases (p : Plan) : Matrix :=
  ⟨p.inputs,p.axes,p.clauses.map Clause.inputs⟩

def inputReady (p : Plan) : Bool :=
  (vars p.output).all (· < p.inputs.length) && validate (inputCases p)

-- Input coverage and every output inversion are independent of how
-- recursive requests are ordered. Combine them in one pass if needed.
def coversBy (d : Callees) (p : Plan) (order : Clause → Call → d.Member → Bool) : Bool :=
  inputReady p && p.clauses.all (validBy d p order)

abbrev coversWith (p : Plan) (order : Clause → Call → Bool) :=
  coversBy (.single p) p (fun r c _ => order r c)

def covers (p : Plan) := coversWith p (fun _ _ => true)

def accepts (p : Plan) : Bool :=
  p.order < p.inputs.length && coversWith p (decreases p.order)

theorem accepts_coversWith (ok : accepts p = true) :
    coversWith p (decreases p.order) = true :=
  (Bool.and_eq_true_iff.mp ok).2

theorem coversBy.rule {order} (ok : coversBy d p order = true) (mem : r ∈ p.clauses) :
    validBy d p order r = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r mem

theorem coversBy.calls {order} (ok : coversBy d p order = true) (mem : r ∈ p.clauses) :
    callsBy d order r (learn r.inputs) r.calls = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (coversBy.rule ok mem)).1).2

theorem coversBy.weaken {f g} (ok : coversBy d p f = true)
    (step : ∀ r ∈ p.clauses, ∀ c ∈ r.calls, ∀ m, d.resolve c = some m →
      f r c m = true → g r c m = true) :
    coversBy d p g = true := by
  simp only [coversBy,validBy,callsBy,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  refine ⟨ok.1,?_⟩
  intro r hr
  obtain ⟨⟨head,calls⟩,out⟩ := ok.2 r hr
  refine ⟨⟨head,checkSpineBy.weaken calls (fun _ h => h) ?_⟩,out⟩
  intro ks c hc m found checked
  exact Bool.and_eq_true_iff.mpr
    ((Bool.and_eq_true_iff.mp checked).imp_left (step r hr c hc m found))

theorem coversWith.weaken {f g} (ok : coversWith p f = true)
    (step : ∀ r ∈ p.clauses, ∀ c ∈ r.calls, f r c = true → g r c = true) :
    coversWith p g = true :=
  coversBy.weaken ok (fun r hr c hc _ _ h => step r hr c hc h)

theorem coversWith_covers {order} (ok : coversWith p order = true) : covers p = true :=
  coversWith.weaken ok (fun _ _ _ _ _ => rfl)

theorem clause_valid (ok : accepts p = true) (mem : r ∈ p.clauses) :
    valid p r = true :=
  coversBy.rule (accepts_coversWith ok) mem

theorem clause_arity (ok : accepts p = true) (mem : r ∈ p.clauses) :
    r.inputs.length = p.inputs.length := by
  have rule := clause_valid ok mem
  simp only [valid,validBy,headFits,Bool.and_eq_true,beq_iff_eq] at rule
  exact rule.1.1.1

-- All lexical parameters must have values. Every recursive premise must
-- have a derivation at its input and output under the same substitution.
-- The chosen context can also supply a complete local rule. Such a
-- leaf has no recursive request and must justify the entire indexed row.
inductive DerivesVia (p : Plan) (step : Row → Row → Prop) (given : Row → P → Prop) :
    Row → P → Prop where
  | hyp : given xs y → DerivesVia p step given xs y
  | apply {r : Clause} {s : Sub} : r ∈ p.clauses → Filled s r.params →
      (∀ c ∈ r.calls, DerivesVia p step given (request s c.inputs) (act s c.result)) →
      DerivesVia p step given (request s r.inputs) (act s r.result)
  | convert : step xs ys → DerivesVia p step given ys y → DerivesVia p step given xs y

-- A direct derivation has no conversion rule available.
abbrev Derives (p : Plan) := DerivesVia p (fun _ _ => False) (fun _ _ => False)

-- Once the head and all answers are ground, every declared parameter
-- of an accepted clause has a value, regardless of binder order.
theorem parameters {t : Sub} (ok : valid p r = true)
    (head : ∀ x ∈ request t r.inputs, Closed x)
    (answers : ∀ c ∈ r.calls, Closed (act t c.result)) : Filled t r.params := by
  have calls := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  suffices endOf : ∀ cs ks, checkCalls p r ks cs = true → Filled t ks →
      (∀ c ∈ cs, Closed (act t c.result)) → Filled t r.params from
    endOf r.calls _ calls (filled head) answers
  intro cs
  induction cs with
  | nil =>
    intro ks checked known _ i hi
    exact known i (List.contains_iff.mp (List.all_eq_true.mp checked i (List.mem_append_left _ hi)))
  | cons c cs ih =>
    intro ks checked known next
    apply ih (observed ks c.result) (Bool.and_eq_true_iff.mp checked).2
    · exact List.forall_mem_append.mpr ⟨known,closed.mp (next c (by simp))⟩
    · exact fun b hb => next b (List.mem_cons_of_mem _ hb)

-- Record the actual requests, in order. Every possible result must be
-- accepted without revising the values of any earlier observations.
inductive Follows (p : Plan) (r : Clause) (root : Row) :
    List Nat → List Call → Sub → Body (Result p) root → Prop where
  | done {ks s} {y : Result p root} : Filled s r.params → act s r.result = y.val →
      Follows p r root ks [] s (.done y)
  | call {ks cs s} {c : Call} {k : Result p (request s c.inputs) → Body (Result p) root} :
      (∀ i ∈ learn c.inputs, i ∈ ks) →
      (∀ x ∈ request s c.inputs, Closed x) →
      (next : Result p (request s c.inputs) → Sub) →
      (∀ y, Agree s (next y) ks ∧ act (next y) c.result = y.val) →
      (∀ y, Follows p r root (observed ks c.result) cs (next y) (k y)) →
      Follows p r root ks (c::cs) s (.call (request s c.inputs) k)

-- The continuation holds the obligation to finish the original
-- clause. Each previous premise retains its callee and its exact output.
def Finish (r : Clause) (ks : List Nat) (cs : List Call) (s : Sub)
    (prove : String → Row → P → Prop) (result : P → Prop) :=
  ∀ t, Agree s t ks → Filled t r.params →
    (∀ c ∈ cs, prove c.family (request t c.inputs) (act t c.result)) →
    result (act t r.result)

theorem Finish.advance {ks cs s next prove result y}
    (finish : Finish r ks (c::cs) s prove result)
    (scope : ∀ i ∈ learn c.inputs, i ∈ ks)
    (fixed : Agree s next ks) (returned : act next c.result = y)
    (proof : prove c.family (request s c.inputs) y) :
    Finish r (observed ks c.result) cs next prove result := by
  intro t eq filled rest
  have prior : Agree s t ks :=
    fun i hi => (eq i (List.mem_append_left _ hi)).trans (fixed i hi)
  refine finish t prior filled ?_
  intro b hb
  rcases List.mem_cons.mp hb with hit | more
  · subst b
    have saved : Agree s t (learn c.inputs) := fun i hi => prior i (scope i hi)
    rw [request_eq saved,agree (x:=c.result) (fun i h => eq i (List.mem_append_right _ h)),returned]
    exact proof
  · exact rest b more

private theorem builds {root ks cs s b} (trace : Follows p r root ks cs s b)
    (finish : Finish r ks cs s (fun _ => Derives p) (Derives p root)) :
    Builds (O := Result p) (fun xs y => Derives p xs y.val) b := by
  induction trace with
  | done complete output =>
    apply Builds.done
    rw [← output]
    exact finish _ (fun _ _ => rfl) complete (by simp)
  | @call ks cs s c k scope _ next hit _ ih =>
    exact .call (fun y h => ih y (finish.advance scope (hit y).1 (hit y).2 h))

-- Each continuation must accept every answer at the resolved callee's
-- own output indices, remembering the bindings recovered by the match.
-- Only a completed clause supplies an answer for the original caller.
def Resumes (d : Callees) (p : Plan) (r : Clause) (root : Row) :
    List Nat → List Call → Sub → Prop
  | ks,[],s => Filled s r.params ∧ (∀ i ∈ vars r.result, i ∈ ks) ∧
      ∃ y : Result p root, act s r.result = y.val
  | ks,c::cs,s =>
      ∃ m, d.resolve c = some m ∧ c.inputs.length = (d.plan m).inputs.length ∧
        (∀ i ∈ learn c.inputs, i ∈ ks) ∧ (∀ x ∈ request s c.inputs, Closed x) ∧
        ∀ y : Result (d.plan m) (request s c.inputs), ∃ t,
          Agree s t ks ∧ act t c.result = y.val ∧ Resumes d p r root (observed ks c.result) cs t

structure CoverageAt (d : Callees) (p : Plan) : Prop where
  pass : coversBy d p (fun _ _ _ => true) = true
  returns : ∀ c m, d.resolve c = some m →
    ∀ i ∈ vars (d.plan m).output, i < (d.plan m).inputs.length

theorem CoverageAt.single (ok : covers p = true) : CoverageAt (.single p) p := by
  refine ⟨ok,?_⟩
  intro c m found
  have scope := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  simpa [Callees.single,List.all_eq_true] using scope

-- Invert the actual answer of each recursive premise and extend the
-- current substitution. No rank is needed to construct this local tree.
private theorem assemble {ks cs s root}
    (checked : CoverageAt d p)
    (ok : callsBy d (fun _ _ _ => true) r ks cs = true)
    (given : Filled s ks)
    (emit : ∀ t, Agree s t ks → (∀ c ∈ cs, Admits d t c) →
      Compatible p (target p root) (act t r.result)) :
    Resumes d p r root ks cs s := by
  induction cs generalizing ks s with
  | nil =>
    simp only [callsBy,checkSpineBy,List.all_eq_true,List.contains_iff] at ok
    have full : Filled s r.params := fun i hi => given i (ok i (List.mem_append_left _ hi))
    have closedResult : Closed (act s r.result) :=
      closed.mpr (fun i hi => given i (ok i (List.mem_append_right _ hi)))
    let y : Result p root := ⟨_,closedResult,emit s (fun _ _ => rfl) (by simp)⟩
    exact ⟨full,fun i hi => ok i (List.mem_append_right _ hi),y,rfl⟩
  | cons c cs ih =>
    rw [callsBy,checkSpineBy,Option.any_eq_true] at ok
    obtain ⟨m,found,ok⟩ := ok
    have schema := checked.returns _ _ found
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff,
      decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨len,bound⟩,scope⟩,ty⟩,_⟩,_,cover⟩,rest⟩ := ok
    have localSchema : ∀ i ∈ vars (d.plan m).output, i < c.inputs.length := by rw [len]; exact schema
    have step (y : Result (d.plan m) (request s c.inputs)) :
        ∃ t, Agree s t ks ∧ act t c.result = y.val ∧
          Resumes d p r root (observed ks c.result) cs t := by
      obtain ⟨t,fix,out⟩ := invert cover bound ty localSchema y
      have extendsKnown : Filled t (observed ks c.result) := by
        intro i hi
        rcases List.mem_append.mp hi with old | new
        · rw [fix i old]; exact given i old
        · exact closed.mp (out.symm ▸ y.property.1) i new
      have prior (u) (eq : Agree t u (observed ks c.result)) : Agree s u ks :=
        fun i hi => (eq i (List.mem_append_left _ hi)).trans (fix i hi)
      have trace := ih rest extendsKnown (by
        intro u eq assumptions
        apply emit u (prior u eq)
        intro k hk
        rcases List.mem_cons.mp hk with hitK | more
        · subst k
          have args : Agree s u (learn c.inputs) :=
            fun i hi => prior u eq i (scope i hi).1
          intro owner chosen
          obtain rfl := Option.some.inj (found.symm.trans chosen)
          rw [target_act u localSchema,request_eq args,
            agree (x:=c.result) (fun i hi => eq i (List.mem_append_right _ hi)),out]
          exact y.property.2
        · exact assumptions k more)
      exact ⟨t,fix,out,trace⟩
    have ground (x) (mem : x ∈ request s c.inputs) : Closed x := by
      obtain ⟨arg,ha,rfl⟩ := List.mem_map.mp mem
      exact closed.mpr fun i hi => given i (scope i (List.mem_flatMap.mpr ⟨arg,ha,hi⟩)).1
    exact ⟨m,found,len,fun i hi => (scope i hi).1,ground,step⟩

-- In a single relation every call returns the same result family.
-- Recover the original call tree from those continuations.
private theorem Resumes.tree {root ks cs s}
    (trace : Resumes (.single p) p r root ks cs s) :
    ∃ b, Follows p r root ks cs s b := by
  induction cs generalizing ks s with
  | nil =>
    obtain ⟨full,_,y,out⟩ := trace
    exact ⟨.done y,.done full out⟩
  | cons c cs ih =>
    obtain ⟨_,_,_,scope,ground,resume⟩ := trace
    have step (y : Result p (request s c.inputs)) :
        ∃ t b, Agree s t ks ∧ act t c.result = y.val ∧
          Follows p r root (observed ks c.result) cs t b := by
      obtain ⟨t,fix,out,tail⟩ := resume y
      obtain ⟨b,hb⟩ := ih tail
      exact ⟨t,b,fix,out,hb⟩
    let next y := (step y).choose
    let k y := (step y).choose_spec.choose
    have spec (y) := (step y).choose_spec.choose_spec
    exact ⟨.call _ k,
      .call scope ground next (fun y => ⟨(spec y).1,(spec y).2.1⟩)
        (fun y => (spec y).2.2)⟩

-- Recover the original fuel bound for a caller which checked descent
-- on a single coordinate. Keep the actual substitutions of the tree.
private theorem ranked {ks cs s root b} (trace : Follows p r root ks cs s b)
    (head : ∀ t, Agree s t ks → request t r.inputs = root)
    (steps : ∀ c ∈ cs, decreases p.order r c = true) : Ready (rank p) b := by
  induction trace with
  | done => exact .done
  | @call ks cs s c k _ _ next hit _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp steps
    refine .call ?_ (fun y => ih y ?_ rest)
    · rw [← head s (fun _ _ => rfl)]
      exact strict first s
    · intro t keep
      exact head t (fun i hi => (keep i (List.mem_append_left _ hi)).trans ((hit y).1 i hi))

theorem Follows.ready {root s b} (trace : Follows p r root (learn r.inputs) r.calls s b)
    (ok : accepts p = true) (hr : r ∈ p.clauses) (head : request s r.inputs = root) :
    Ready (rank p) b := by
  have calls := coversBy.calls (accepts_coversWith ok) hr
  exact ranked trace (fun _ h => (request_eq h).trans head)
    (checkSpineBy.each calls (fun _ _ _ _ h => (Bool.and_eq_true_iff.mp h).1))

-- A caller that already has a matching clause can keep its exact
-- constructor substitution, including the identities of all children.
private theorem selectedResume {t} (ok : CoverageAt d p) (hr : r ∈ p.clauses)
    (given : ∀ x ∈ request t r.inputs, Closed x) :
    Resumes d p r (request t r.inputs) (learn r.inputs) r.calls t := by
  have pass := ok.pass
  simp only [coversBy,inputReady,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨schema,_⟩,validRules⟩ := pass
  have rules := validRules r hr
  simp only [validBy,headFits,Bool.and_eq_true,beq_iff_eq] at rules
  obtain ⟨⟨⟨len,_⟩,calls⟩,output⟩ := rules
  have bound : ∀ i ∈ vars p.output, i < r.inputs.length := by rw [len]; exact schema
  exact assemble ok calls (filled given)
    (fun u same args => by
      have result := produces_ok output u args
      rw [target_act u bound,request_eq same] at result
      exact result)

theorem coveredResume {eqs s} (ok : CoverageAt d p) (chosen : Selection p.axes eqs)
    (sat : Satisfies s eqs) (given : ∀ x ∈ request s p.inputs, Closed x) :
    ∃ r ∈ p.clauses, ∃ t, request t r.inputs = request s p.inputs ∧
      Resumes d p r (request s p.inputs) (learn r.inputs) r.calls t := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.pass).1).2
  obtain ⟨row,mem,t,eq⟩ := all_cases all chosen sat
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  change request t r.inputs = request s p.inputs at eq
  rw [← eq] at given ⊢
  exact ⟨r,hr,t,rfl,selectedResume ok hr given⟩

private theorem completed {root s} (hr : r ∈ p.clauses) (head : request s r.inputs = root)
    (trace : Resumes (.single p) p r root (learn r.inputs) r.calls s) :
    ∃ b, Follows p r root (learn r.inputs) r.calls s b ∧
      Builds (O := Result p) (fun xs y => Derives p xs y.val) b := by
  obtain ⟨b,trace⟩ := trace.tree
  refine ⟨b,trace,builds trace ?_⟩
  intro u same full premises
  rw [←head,←request_eq same]
  exact .apply hr full premises

def Covered (p : Plan) (root : Row) :=
  ∃ r ∈ p.clauses, ∃ s b, request s r.inputs = root ∧
    Follows p r root (learn r.inputs) r.calls s b ∧
    Ready (rank p) b ∧ Builds (O := Result p) (fun xs y => Derives p xs y.val) b

theorem selected {t} (ok : accepts p = true) (hr : r ∈ p.clauses)
    (given : ∀ x ∈ request t r.inputs, Closed x) :
    ∃ b, Follows p r (request t r.inputs) (learn r.inputs) r.calls t b ∧
      Ready (rank p) b ∧ Builds (O := Result p) (fun xs y => Derives p xs y.val) b := by
  obtain ⟨b,trace,post⟩ := completed hr rfl
    (selectedResume (.single (coversWith_covers (accepts_coversWith ok))) hr given)
  exact ⟨b,trace,trace.ready ok hr rfl,post⟩

-- This is a local theorem. Applying it recursively would also require
-- showing that *each call* inhabits the input axes with matching indices.
theorem covered {eqs s} (ok : accepts p = true) (chosen : Selection p.axes eqs)
    (sat : Satisfies s eqs) (given : ∀ x ∈ request s p.inputs, Closed x) :
    Covered p (request s p.inputs) := by
  obtain ⟨r,hr,t,head,resume⟩ :=
    coveredResume (.single (coversWith_covers (accepts_coversWith ok))) chosen sat given
  obtain ⟨b,trace,post⟩ := completed hr head resume
  exact ⟨r,hr,t,b,head,trace,trace.ready ok hr head,post⟩

#print axioms coveredResume
#print axioms Follows.ready
#print axioms selected
#print axioms invert
#print axioms covered

end No.Coverage.Schedule
