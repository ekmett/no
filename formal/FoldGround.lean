import ScheduleGround

/- A free constructor schedule can have several arguments. A clause
   application retains every implicit or named parameter and places its
   premise proofs at the levels of the original telescope. -/
namespace No.Coverage.Schedule.Fold
open RuleTree (Tree Term Spine Signature encode)

def codes (names : List String) (sig : Signature) :=
  sig.map fun op => (2 * names.idxOf op.1,op.2)

-- Only the object constructors of the shared sort have visible fields.
-- A variable cannot be printed in place of a missing argument.
def emit (names : List String) : P → Option Term
  | .var _ => none
  | .symbol j => do
    guard (j % 2 = 0)
    return .app (← names[j/2]?) []
  | .app f x => do
    let .app name args ← emit names f
    return .app name (args ++ [(false,← emit names x)])

structure Checked where
  group : Group
  names : List String
  sig : Signature
  recursive : group.recursive = true
  labels : ∀ op ∈ sig, op.1 ∈ names
  ordinary : ∀ q ∈ group.members, ∀ f ∈ q.fields, f.ordinary = true
  profiles : ∀ q ∈ group.members, constructorClosed q.toPlan = true ∧
    CoverageAt group.dispatch q.toPlan ∧ q.names = names ∧
    signature q.toPlan = codes names sig

variable {d : Checked}

-- Parameter evidence may use the declared type at the clause level.
-- The shared argument spine keeps the same witness in either fragment.
abbrev Parameter := OrderedPlan → Clause → Sub → Nat → Term → Prop

-- Logical adequacy may use any matching clause. The executable proof
-- uses this same derivation with declaration order imposed at every node.
abbrev Policy := OrderedPlan → Clause → Row → Prop
def anyClause : Policy := fun _ _ _ => True

inductive Execution (g : Group) (argument : Parameter) (policy : Policy) :
    String → Row → P → Term → Prop where
  | apply {q : OrderedPlan} {r : Clause} {s : Sub} {a : Spine} :
      q ∈ g.members → r ∈ q.clauses → policy q r (request s r.inputs) → a.length = r.slots.length →
      (∀ i h, r.slots[i]? = some (.param h) →
        ∃ t, argument q r s i t ∧ a[i]? = some (h,t)) →
      (∀ c ∈ r.calls, ∃ t, a[c.position]? = some (false,t)) →
      (∀ c ∈ r.calls, ∀ t, a[c.position]? = some (false,t) →
        Execution g argument policy c.family (request s c.inputs) (act s c.result) t) →
      Execution g argument policy q.family (request s r.inputs) (act s r.result) (.app r.name a)

abbrev Derivation (g : Group) (argument : Parameter) := Execution g argument anyClause

theorem Execution.forget {g arg policy f xs y t} (run : Execution g arg policy f xs y t) :
    Derivation g arg f xs y t := by
  induction run with
  | apply member owner _ len params placed _ ih =>
    exact .apply member owner trivial len params placed ih

abbrev Trace (d : Checked) :=
  Derivation d.group (fun _ _ s i t => emit d.names (s i) = some t)

def quoteTree (d : Checked) (x : Tree d.sig) := Ground.quoteTerm d.names (encode x)

def Checked.parameter (d : Checked) : Parameter := fun _ _ s i t =>
  ∃ x : Tree d.sig, s i = quoteTree d x ∧ t = encode x

abbrev Grounded (d : Checked) := Derivation d.group d.parameter

def Placed (g : Group) (argument : Parameter) (policy : Policy) (q : OrderedPlan) (r : Clause) (s : Sub) (i : Nat) :
    Slot → Bool × Term → Prop
  | .param h,(b,t) => b = h ∧ argument q r s i t
  | .premise f xs y,(b,t) => b = false ∧ Execution g argument policy f (request s xs) (act s y) t

theorem Execution.fromSlots {g : Group} {argument policy} {q : OrderedPlan} {r : Clause} {s : Sub} {a : Spine}
    (member : q ∈ g.members) (owner : r ∈ q.clauses) (chosen : policy q r (request s r.inputs))
    (len : a.length = r.slots.length)
    (fill : ∀ i b, r.slots[i]? = some b →
      ∃ arg, a[i]? = some arg ∧ Placed g argument policy q r s i b arg) :
    Execution g argument policy q.family (request s r.inputs) (act s r.result) (.app r.name a) := by
  have step (c : Call) (hc : c ∈ r.calls) :
      ∃ t, a[c.position]? = some (false,t) ∧
        Execution g argument policy c.family (request s c.inputs) (act s c.result) t := by
    obtain ⟨⟨b,i⟩,mem,hit⟩ := List.mem_filterMap.mp hc
    cases b <;> cases hit
    obtain ⟨⟨_,t⟩,atIx,rfl,proof⟩ := fill i _ (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    exact ⟨t,atIx,proof⟩
  refine .apply member owner chosen len ?_ ?_ ?_
  · intro i h hit
    obtain ⟨⟨_,t⟩,atIx,rfl,term⟩ := fill i _ hit
    exact ⟨t,term,atIx⟩
  · intro c hc
    obtain ⟨t,hit,_⟩ := step c hc
    exact ⟨t,hit⟩
  · intro c hc t hit
    obtain ⟨u,other,proof⟩ := step c hc
    cases Option.some.inj (hit.symm.trans other)
    exact proof

private def aligned (g : Group) (ns : List String) (sig : Signature) :=
  sig.all (fun op => ns.contains op.1) && g.members.all fun q =>
    q.fields.all Field.ordinary &&
    decide (q.names = ns ∧ signature q.toPlan = codes ns sig)

private def fromGroup (g : Group) : Option Checked := do
  let q ← g.members.head?
  let ns := q.names
  let sig ← (signature q.toPlan).mapM fun op => do return (← ns[op.1 / 2]?, op.2)
  if full : g.folds then
    if agrees : aligned g ns sig then
      have names := List.all_eq_true.mp (Bool.and_eq_true_iff.mp agrees).1
      have same := List.all_eq_true.mp (Bool.and_eq_true_iff.mp agrees).2
      have ok := Group.folds_ok full
      return ⟨g,ns,sig,ok.1,fun op h => List.contains_iff.mp (names op h),
        fun p h => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (same p h)).1,
        fun p h =>
          ⟨(ok.2 p h).1,(ok.2 p h).2,of_decide_eq_true (Bool.and_eq_true_iff.mp (same p h)).2⟩⟩
    else failure
  else failure

def check (text : String) : Option Checked :=
  (Ground.readSchedule text).bind fromGroup

private theorem group_of {g} (ok : fromGroup g = some d) : d.group = g := by
  unfold fromGroup at ok
  obtain ⟨q,_,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sig,_,rest⟩ := Option.bind_eq_some_iff.mp more
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  cases rest
  rfl

theorem parsed {text : String} (ok : check text = some d) :
    Ground.Parsed Ground.readSchedule text d.group := by
  obtain ⟨g,read,link⟩ := Option.bind_eq_some_iff.mp ok
  rw [group_of link]
  exact ⟨read⟩

abbrev Value (d : Checked) (x : P) := Form (codes d.names d.sig) x 0
def Inputs (d : Checked) (xs : Row) := ∀ x ∈ xs, Value d x

theorem tree_value (d : Checked) (t : Tree d.sig) : Value d (quoteTree d t) := by
  induction t with
  | node op xs ih =>
    rw [quoteTree,RuleTree.encode,Ground.quoteTerm]
    apply saturate
    · rw [List.length_map,List.length_ofFn]
      exact .symbol (List.mem_map_of_mem op.property)
    · intro v hv
      obtain ⟨arg,ha,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact ih i

-- An incomplete spine has exactly n parameters still pending. Reconstruct
-- a typed tree while keeping the exact term printed for the prefix.
private theorem represent {v : P} {n} (ok : Form (codes d.names d.sig) v n)
    (args : List (Tree d.sig)) (len : args.length = n) :
    ∃ x : Tree d.sig, (args.map (quoteTree d)).foldl P.app v = quoteTree d x ∧
      ∃ op prev, emit d.names v = some (.app op prev) ∧
        encode x = .app op (prev ++ args.map fun u => (false,encode u)) := by
  induction ok generalizing args with
  | @symbol i n known =>
    obtain ⟨⟨name,k⟩,mem,e⟩ := List.mem_map.mp known
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    change args.length = k at len
    subst k
    let node : Tree d.sig := .node ⟨(name,args.length),mem⟩ args.get
    have spine : encode node = .app name (args.map fun u => (false,encode u)) := by
      unfold node
      rw [RuleTree.encode]
      apply congrArg (Term.app name)
      apply List.ext_getElem (by simp)
      intros
      simp
    refine ⟨node,?_,name,[],?_,spine⟩
    · rw [quoteTree,spine,Ground.quoteTerm,List.map_map]
      rfl
    · have nameAt := Ground.address (d.labels _ mem)
      simp [emit,guard,show 2 * d.names.idxOf name / 2 = d.names.idxOf name by omega,nameAt]
  | @app f n t _ _ funPart argPart =>
    obtain ⟨x,value,op,prev,hit,body⟩ := argPart [] rfl
    have et : emit d.names t = some (encode x) := by simpa [body] using hit
    obtain ⟨y,result,g,us,hg,eq⟩ := funPart (x::args) (by simp [len])
    refine ⟨y,?_,g,us ++ [(false,encode x)],?_,?_⟩
    · simpa [←value] using result
    · simp [emit,hg,et]
    · simpa using eq

theorem object {v : P} (ok : Value d v) :
    ∃ x : Tree d.sig, v = quoteTree d x ∧ emit d.names v = some (encode x) := by
  obtain ⟨x,eq,op,prev,hit,body⟩ := represent ok [] rfl
  exact ⟨x,eq,by simpa [body] using hit⟩

-- Accumulate the types of earlier answers in the same order as the
-- checked call list. The next input can use any number of these values.
theorem walk {dispatch : Callees} {r : Clause} {needed test ks cs}
    {K : Nat → Prop} {Q : Call → Prop}
    (valid : checkSpineBy dispatch r needed test ks cs = true)
    (known : ∀ i ∈ ks, K i)
    (step : ∀ c ∈ cs, (∀ i ∈ learn c.inputs, K i) → (∀ i ∈ vars c.result, K i) ∧ Q c) :
    (∀ i ∈ needed, K i) ∧ ∀ c ∈ cs, Q c := by
  induction cs generalizing ks with
  | nil =>
    rw [checkSpineBy,List.all_eq_true] at valid
    exact ⟨fun i hi => known i (List.contains_iff.mp (valid i hi)),by simp⟩
  | cons c cs ih =>
    rw [checkSpineBy,Option.any_eq_true] at valid
    obtain ⟨_,_,valid⟩ := valid
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp valid
    simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff] at here
    obtain ⟨observed,proof⟩ := step c List.mem_cons_self (fun i h =>
      known i (here.1.1.1.2 i h).1)
    obtain ⟨all,ps⟩ := ih rest (List.forall_mem_append.mpr ⟨known,observed⟩)
      (List.forall_mem_cons.mp step).2
    exact ⟨all,List.forall_mem_cons.mpr ⟨proof,ps⟩⟩

private theorem infer {q : OrderedPlan} {r : Clause} {s : Sub} {Q : Call → Prop}
    (member : q ∈ d.group.members) (clause : r ∈ q.clauses)
    (input : Inputs d (request s r.inputs))
    (step : ∀ c ∈ r.calls, Inputs d (request s c.inputs) → Value d (act s c.result) ∧ Q c) :
    Known (Value d) s r.params ∧ Value d (act s r.result) ∧ ∀ c ∈ r.calls, Q c := by
  obtain ⟨closed,coverage,_,grammar⟩ := d.profiles q member
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp closed).2 r clause
  simp only [constructorClause,Bool.and_eq_true,List.all_eq_true] at row
  have enter := rowForm_iff row.1.1 s
  have exit := form_act row.1.2 s
  rw [grammar] at enter exit
  have known : Known (Value d) s (learn r.inputs) := enter.mp input
  obtain ⟨done,proofs⟩ := walk (K:=fun i => Value d (s i)) (Q:=Q) (coversBy.calls coverage.pass clause) known (by
    intro c hc facts
    have args := rowForm_iff (row.2 c hc).1 s
    have out := form_act (row.2 c hc).2 s
    rw [grammar] at args out
    obtain ⟨value,result⟩ := step c hc (args.mpr facts)
    exact ⟨out.mp value,result⟩)
  obtain ⟨params,ready⟩ := List.forall_mem_append.mp done
  exact ⟨params,exit.mpr ready,proofs⟩

theorem parameter {r : Clause} {h i}
    (hit : r.slots[i]? = some (.param h)) : i ∈ r.params :=
  List.mem_filterMap.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩

-- A successful executable trace recovers a typed tree for every
-- parameter of this very proof, with the same visibility at each level.
theorem Trace.typed {f xs y t} (h : Trace d f xs y t) (input : Inputs d xs) :
    Value d y ∧ Grounded d f xs y t := by
  induction h with
  | @apply q r s a member owner order len params placed _ ih =>
    obtain ⟨known,value,proofs⟩ := infer (Q:=fun c => ∀ u, a[c.position]? = some (false,u) →
      Grounded d c.family (request s c.inputs) (act s c.result) u) member owner input (by
        intro c hc child
        obtain ⟨u,hit⟩ := placed c hc
        exact ⟨(ih c hc u hit child).1,fun v eq => (ih c hc v eq child).2⟩)
    refine ⟨value,.apply member owner order len ?_ placed proofs⟩
    intro i h hit
    obtain ⟨u,out,atIx⟩ := params i h hit
    obtain ⟨tree,eq,print⟩ := object (known i (parameter hit))
    exact ⟨u,⟨tree,eq,Option.some.inj (out.symm.trans print)⟩,atIx⟩

theorem Grounded.scheduled {f xs y t} (h : Grounded d f xs y t) :
    Group.Derives d.group f xs y := by
  induction h with
  | @apply q r s a member owner order len params placed _ ih =>
    refine .apply member owner ?_ ?_
    · intro i hi
      obtain ⟨⟨b,k⟩,hk,e⟩ := List.mem_filterMap.mp hi
      cases b <;> cases e
      obtain ⟨_,hit,_⟩ := params _ _ (List.mk_mem_zipIdx_iff_getElem?.mp hk)
      obtain ⟨x,eq,_⟩ := hit
      rw [eq]
      exact (tree_value d x).closed
    · intro c hc
      obtain ⟨t,hit⟩ := placed c hc
      exact ih c hc t hit

private theorem ground {f xs y} (proof : Group.Derives d.group f xs y) (input : Inputs d xs) :
    Value d y ∧ ∃ t, Grounded d f xs y t := by
  induction proof with
  | @apply q r s member owner _ _ ih =>
    obtain ⟨known,value,proofs⟩ := infer (Q:=fun c =>
      ∃ t, Grounded d c.family (request s c.inputs) (act s c.result) t) member owner input ih
    have each (i b) (hit : r.slots[i]? = some b) :
        ∃ arg, Placed d.group d.parameter anyClause q r s i b arg := by
      cases b with
      | param h =>
        obtain ⟨x,eq,_⟩ := object (known i (parameter hit))
        exact ⟨(h,encode x),rfl,x,eq,rfl⟩
      | premise name args result =>
        have mem : (⟨i,name,args,result⟩ : Call) ∈ r.calls :=
          List.mem_filterMap.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩
        obtain ⟨term,proof⟩ := proofs _ mem
        exact ⟨(false,term),rfl,proof⟩
    obtain ⟨a,len,placed⟩ := RuleTree.tabulate each
    exact ⟨value,_,Execution.fromSlots member owner trivial len placed⟩

def row (d : Checked) (ts : List (Tree d.sig)) :=
  (ts.map encode).map (Ground.quoteTerm d.names)

theorem given (d : Checked) (ts) : Inputs d (row d ts) := by
  intro x hit
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  exact tree_value d t

theorem adequate {f ts y} :
    Group.Derives d.group f (row d ts) y ↔ ∃ t, Grounded d f (row d ts) y t :=
  ⟨fun proof => (ground proof (given d ts)).2,fun ⟨_,h⟩ => h.scheduled⟩

theorem complete {q} (member : q ∈ d.group.members) (ts : List (Tree d.sig))
    (arity : ts.length = q.inputs.length) :
    ∃ y : Tree d.sig, ∃ t, Grounded d q.family (row d ts) (quoteTree d y) t := by
  obtain ⟨closed,_,_,sig⟩ := d.profiles q member
  have homogeneous := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp closed).1).1
  have canonical := form_input (p:=q.toPlan) (xs:=row d ts) homogeneous
    (by simpa [row] using arity) (by rw [sig]; exact given d ts)
  obtain ⟨_,derivation⟩ := Group.complete d.recursive member canonical
  obtain ⟨typed,t,done⟩ := ground derivation (given d ts)
  obtain ⟨y,eq,_⟩ := object typed
  exact ⟨y,t,eq ▸ done⟩

#print axioms parsed
#print axioms Trace.typed
#print axioms adequate
#print axioms complete

end No.Coverage.Schedule.Fold
