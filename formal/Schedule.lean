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
  inputs : Row
  result : P

inductive Slot where
  | param (hidden : Bool)
  | premise (args : Row) (result : P)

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
    | .premise args y => some (Call.mk i args y)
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

-- A clause may return a constructor instance or forward a call's answer
-- at precisely the same indices.
def produces (p : Plan) (r : Clause) : Bool :=
  r.calls.any (fun c => decide (r.result = c.result ∧ target p r.inputs = target p c.inputs))
  || validate (fitting p r)

def Admits (p : Plan) (s : Sub) (c : Call) :=
  Compatible p (act s (target p c.inputs)) (act s c.result)

private theorem produces_ok (ok : produces p r = true) (s : Sub)
    (premises : ∀ c ∈ r.calls, Admits p s c) :
    Compatible p (act s (target p r.inputs)) (act s r.result) := by
  rcases Bool.or_eq_true_iff.mp ok with forwarded | direct
  · obtain ⟨c,mem,h⟩ := List.any_eq_true.mp forwarded
    obtain ⟨input,ty⟩ := of_decide_eq_true h
    rw [input,ty]
    exact premises c mem
  · obtain ⟨row,mem,u,eq⟩ := all_cases direct (s:=s) .nil (by simp [Satisfies])
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact ⟨q,hq,u,by simpa [fitting] using eq⟩

-- Mode and scope are shared by both the termination and coverage checks.
-- Only a preceding answer may contribute new variables to an input.
def checkSpine (p : Plan) (r : Clause) (needed : List Nat)
    (check : List Nat → Call → Bool) : List Nat → List Call → Bool
  | ks,[] => needed.all ks.contains
  | ks,c::cs =>
    c.inputs.length == p.inputs.length &&
    ks.all (· < r.slots.length) &&
    (learn c.inputs).all (fun i => ks.contains i && i < c.position) &&
    (vars (target p c.inputs)).all ks.contains &&
    (vars c.result).all (fun i => r.params.contains i && i < c.position) &&
    check ks c &&
    checkSpine p r needed check (observed ks c.result) cs

def checkCalls (p : Plan) (r : Clause) :=
  checkSpine p r (r.params ++ vars r.result) fun ks c =>
    decreases p.order r c && validate (inversion p r.slots.length ks c)

def headFits (p : Plan) (r : Clause) : Bool :=
  r.inputs.length == p.inputs.length &&
  (learn r.inputs ++ vars r.result).all r.params.contains

def valid (p : Plan) (r : Clause) : Bool :=
  headFits p r &&
  checkCalls p r (learn r.inputs) r.calls && produces p r

def inputCases (p : Plan) : Matrix :=
  ⟨p.inputs,p.axes,p.clauses.map Clause.inputs⟩

def accepts (p : Plan) : Bool :=
  p.order < p.inputs.length && (vars p.output).all (· < p.inputs.length) &&
  validate (inputCases p) && p.clauses.all (valid p)

theorem clause_arity (ok : accepts p = true) (mem : r ∈ p.clauses) :
    r.inputs.length = p.inputs.length := by
  have rule := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem
  simp only [valid,headFits,Bool.and_eq_true,beq_iff_eq] at rule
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

private theorem builds {root ks cs s b} (trace : Follows p r root ks cs s b)
    (finish : ∀ t, Agree s t ks → Filled t r.params →
      (∀ c ∈ cs, Derives p (request t c.inputs) (act t c.result)) →
      Derives p root (act t r.result)) :
    Builds (O := Result p) (fun xs y => Derives p xs y.val) b := by
  induction trace with
  | done complete output =>
    apply Builds.done
    rw [← output]
    exact finish _ (fun _ _ => rfl) complete (by simp)
  | @call ks cs s c k scope _ next hit _ ih =>
    apply Builds.call
    intro y proof
    apply ih y
    intro t eq filled rest
    refine finish t (fun i hi =>
      (eq i (List.mem_append_left _ hi)).trans ((hit y).1 i hi)) filled ?_
    intro b hb
    rcases List.mem_cons.mp hb with hitB | more
    · subst b
      have saved : Agree s t (learn c.inputs) := fun i hi =>
        (eq i (List.mem_append_left _ (scope i hi))).trans ((hit y).1 i (scope i hi))
      rw [request_eq saved,agree (x:=c.result) (fun i h => eq i (List.mem_append_right _ h)),
        (hit y).2]
      exact proof
    · exact rest b more

private theorem ready {ks cs s root}
    (ok : checkCalls p r ks cs = true)
    (schema : ∀ i ∈ vars p.output, i < p.inputs.length)
    (given : Filled s ks)
    (head : ∀ t, Agree s t ks → request t r.inputs = root)
    (emit : ∀ t, Agree s t ks → (∀ c ∈ cs, Admits p t c) →
      Compatible p (target p root) (act t r.result)) :
    ∃ b, Follows p r root ks cs s b ∧ Ready (rank p) b := by
  induction cs generalizing ks s with
  | nil =>
    simp only [checkCalls,checkSpine,List.all_eq_true,List.contains_iff] at ok
    have full : Filled s r.params := fun i hi => given i (ok i (List.mem_append_left _ hi))
    have closedResult : Closed (act s r.result) :=
      closed.mpr (fun i hi => given i (ok i (List.mem_append_right _ hi)))
    let y : Result p root := ⟨_,closedResult,emit s (fun _ _ => rfl) (by simp)⟩
    exact ⟨.done y,.done full rfl,.done⟩
  | cons c cs ih =>
    simp only [checkCalls,checkSpine,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff,
      decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨len,bound⟩,scope⟩,ty⟩,_⟩,smaller,cover⟩,rest⟩ := ok
    have localSchema : ∀ i ∈ vars p.output, i < c.inputs.length := by rw [len]; exact schema
    have step (y : Result p (request s c.inputs)) :
        ∃ t b, Agree s t ks ∧ act t c.result = y.val ∧
          Follows p r root (observed ks c.result) cs t b ∧ Ready (rank p) b := by
      obtain ⟨t,fix,out⟩ := invert cover bound ty localSchema y
      have extendsKnown : Filled t (observed ks c.result) := by
        intro i hi
        rcases List.mem_append.mp hi with old | new
        · rw [fix i old]; exact given i old
        · exact closed.mp (out.symm ▸ y.property.1) i new
      have prior (u) (eq : Agree t u (observed ks c.result)) : Agree s u ks :=
        fun i hi => (eq i (List.mem_append_left _ hi)).trans (fix i hi)
      obtain ⟨b,trace,ready⟩ := ih rest extendsKnown
        (fun u eq => head u (prior u eq)) (by
          intro u eq assumptions
          apply emit u (prior u eq)
          intro k hk
          rcases List.mem_cons.mp hk with hitK | more
          · subst k
            have args : Agree s u (learn c.inputs) :=
              fun i hi => prior u eq i (scope i hi).1
            unfold Admits
            rw [target_act u localSchema,request_eq args,
              agree (x:=c.result) (fun i hi => eq i (List.mem_append_right _ hi)),out]
            exact y.property.2
          · exact assumptions k more)
      exact ⟨t,b,fix,out,trace,ready⟩
    let next y := (step y).choose
    let k y := (step y).choose_spec.choose
    have spec (y) := (step y).choose_spec.choose_spec
    have ground (x) (mem : x ∈ request s c.inputs) : Closed x := by
      obtain ⟨arg,ha,rfl⟩ := List.mem_map.mp mem
      exact closed.mpr fun i hi => given i (scope i (List.mem_flatMap.mpr ⟨arg,ha,hi⟩)).1
    refine ⟨.call _ k,
      .call (fun i hi => (scope i hi).1) ground next (fun y => ⟨(spec y).1,(spec y).2.1⟩)
        (fun y => (spec y).2.2.1),.call ?_ (fun y => (spec y).2.2.2)⟩
    rw [← head s (fun _ _ => rfl)]
    exact strict smaller s

def Covered (p : Plan) (root : Row) :=
  ∃ r ∈ p.clauses, ∃ s b, request s r.inputs = root ∧
    Follows p r root (learn r.inputs) r.calls s b ∧
    Ready (rank p) b ∧ Builds (O := Result p) (fun xs y => Derives p xs y.val) b

-- A caller that already has a matching clause can keep its exact
-- constructor substitution, including the identities of all children.
theorem selected {t} (ok : accepts p = true) (hr : r ∈ p.clauses)
    (given : ∀ x ∈ request t r.inputs, Closed x) :
    ∃ b, Follows p r (request t r.inputs) (learn r.inputs) r.calls t b ∧
      Ready (rank p) b ∧ Builds (O := Result p) (fun xs y => Derives p xs y.val) b := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,schema⟩,_⟩,validRules⟩ := ok
  have rules := validRules r hr
  simp only [valid,headFits,Bool.and_eq_true,beq_iff_eq] at rules
  obtain ⟨⟨⟨len,_⟩,calls⟩,output⟩ := rules
  have bound : ∀ i ∈ vars p.output, i < r.inputs.length := by rw [len]; exact schema
  obtain ⟨b,trace,safe⟩ := ready calls schema (filled given) (fun _ hit => request_eq hit)
    (fun u same args => by
      have result := produces_ok output u args
      rw [target_act u bound,request_eq same] at result
      exact result)
  refine ⟨b,trace,safe,builds trace ?_⟩
  intro u same full premises
  rw [←request_eq same]
  exact .apply hr full premises

-- This is a local theorem. Applying it recursively would also require
-- showing that *each call* inhabits the input axes with matching indices.
theorem covered {eqs s} (ok : accepts p = true) (chosen : Selection p.axes eqs)
    (sat : Satisfies s eqs) (given : ∀ x ∈ request s p.inputs, Closed x) :
    Covered p (request s p.inputs) := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨row,mem,t,eq⟩ := all_cases all chosen sat
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  change request t r.inputs = request s p.inputs at eq
  rw [← eq] at given ⊢
  obtain ⟨b,trace,safe,post⟩ := selected ok hr given
  exact ⟨r,hr,t,b,rfl,trace,safe,post⟩

#print axioms selected
#print axioms invert
#print axioms covered

end No.Coverage.Schedule
