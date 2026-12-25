import ProjectedStep
import DemandPath

/- Describe an enabled case independently of the demand traversal.
   Only a saturated registered eliminator may lead to its subject.
   Constructor and operator slots are disjoint in a checked graph. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

inductive Operator where
  | simple (node : Nat) (d : DataBlock)
  | projected (node : Nat) (p : Projection)

namespace Operator

def slot : Operator → Nat
  | .simple _ d => d.caseSlot
  | .projected _ p => p.slot

def owner : Operator → DataBlock
  | .simple _ d => d
  | .projected _ p => p.owner

def fire : Operator → Raw → Option Raw
  | .simple _ d => d.fire
  | .projected _ p => p.fire

def Registered (s : Header) (g : Graph) : Operator → Prop
  | .simple j d => g.code j = some (.global d.caseSlot) ∧ d ∈ s.data
  | .projected j p => g.code j = some (.global p.slot) ∧ g.projection j = some p ∧ p.mode ∈ indexedModes

def mode : Operator → Rule
  | .simple _ _ => .simple
  | .projected _ p => p.mode

theorem fire_eq (op : Operator) :
    op.fire = stepBy (List.map indexKey) op.owner.family op.mode (objectKey op.slot) := by
  cases op <;> rfl

-- The syntax of a principal contraction, specified by constructor
-- membership and ordinal selection independently of the cursor.
def Principal (op : Operator) (lhs rhs : Raw) : Prop :=
  ∃ (i : Nat) (c : Nat × Raw) (p h : Raw) (xs is : List Raw),
    let d := op.owner
    let fn := apps (.atom (objectKey op.slot)) ([p] ++ is)
    let subject := apps (.atom c.1) xs
    d.family.ctors[i]? = some c ∧ xs.length = (telescope c.2).1.length ∧
    is.length = d.params.length ∧ is.map indexKey = (indicesAt c xs).map indexKey ∧
    lhs = .app (.app fn subject) h ∧
    rhs = apps (CaseFlow.choose h i d.ctors.length)
      (arguments op.mode d.family.id (objectKey op.slot) c p h xs)

theorem fire_iff {op : Operator} {lhs rhs} :
    op.fire lhs = some rhs ↔ op.Principal lhs rhs := by
  rw [fire_eq]
  constructor
  · intro hit
    obtain ⟨i,c,p,h,xs,method,is,slot,arity,rfl,count,same,_,pick,out,_⟩ :=
      checked_conversion op.owner.valid_products hit
    refine ⟨i,c,p,h,xs,is,slot,arity,count.trans op.owner.indexCount,same,?_,?_⟩
    · simp [apps,List.foldl_append]
    · rw [out,CaseFlow.projection pick]
      simp [DataBlock.family,dataFamily]
  · rintro ⟨i,c,p,h,xs,is,slot,arity,_,same,rfl,rfl⟩
    obtain ⟨method,pick,step⟩ := DataBlock.contract slot arity same op.mode (objectKey op.slot) p h
    have route : method = CaseFlow.choose h i op.owner.ctors.length := by
      simpa [DataBlock.family,dataFamily] using CaseFlow.projection pick
    rwa [route] at step

-- The eliminator and constructor use the same ordered application
-- path. Either prefix can pass through actual pair selections.
def Exposes (op : Operator) (before reached rhs : Raw) : Prop :=
  ∃ pre x h slot fields,
    let subject := apps (.atom (objectKey slot)) fields
    HeadPath op.slot before (pre ++ [x,h]) ∧ pre.length = op.owner.params.length+1 ∧
    HeadPath slot x fields ∧
    reached = .app (.app (apps (.atom (objectKey op.slot)) pre) subject) h ∧
    op.Principal reached rhs

theorem Exposes.principal {op before reached rhs} (rel : Exposes op before reached rhs) :
    op.Principal reached rhs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,step⟩ := rel
  exact step

theorem Exposes.forward {op before reached rhs} (rel : Exposes op before reached rhs)
    (env) : Forward env before reached := by
  obtain ⟨_,_,_,_,_,path,_,child,rfl,_⟩ := rel
  have step := path.forward env
  simp only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil] at step
  exact .trans step (.app (.app .refl (child.forward env)) .refl)

theorem Exposes.visit {op before reached rhs} (rel : Exposes op before reached rhs) :
    CaseVisit op.fire before reached ∧ CaseVisit op.fire before rhs := by
  obtain ⟨xs,x,h,slot,fields,path,_,child,rfl,fired⟩ := rel
  have app (z : Raw) : apps (.atom (objectKey op.slot)) (xs ++ [z,h]) =
      .app (.app (apps (.atom (objectKey op.slot)) xs) z) h := by
    simp [apps,List.foldl_append]
  have hit := fire_iff.mpr fired
  rw [← app] at hit
  exact ⟨⟨_,_,_,_,_,_,_,path,child,hit,.inl (app _).symm⟩,
    ⟨_,_,_,_,_,_,_,path,child,hit,.inr rfl⟩⟩

end Operator

namespace Demand

-- Each subject frame records a registered operator with a complete
-- prefix and a handler. No frame may select an unused operand.
inductive Route (s : Header) (g : Graph) : List Demand → Prop
  | direct : fs.all outer → Route s g fs
  | subject {op : Operator} {xs : List Raw} {fs inner : List Demand} {h : Raw} :
      op.Registered s g → xs.length = op.owner.params.length+1 → fs.all outer →
      Route s g inner → Route s g
        (fs ++ [.arg h,.subject (apps (.atom (objectKey op.slot)) xs)] ++ inner)

-- Observe the method before plugging its untouched context back in.
-- At dispatch itself the observation is the identity.
def FiredAt (s : Header) (g : Graph) (t reached u : Raw) (observe : Raw → Raw := id) : Prop :=
  ∃ op : Operator, ∃ fs a middle b, op.Registered s g ∧ Route s g fs ∧
    Path t fs a ∧ reached = plug fs middle ∧ u = plug fs (observe b) ∧ op.Exposes a middle b

-- Ordinary eliminators occupy their block's final slot. Projected
-- slots follow the entire original table. A constructor cannot name
-- either kind, even if its ordinal coincides in two different blocks.
private theorem separated {ds : List DataBlock} {a d : DataBlock} {i}
    (order : ds.Pairwise Before) (left : a ∈ ds) (right : d ∈ ds)
    (bound : i < d.ctors.length) : a.caseSlot ≠ d.first + i := by
  induction ds with
  | nil => contradiction
  | cons b ds ih =>
    obtain ⟨earlier,later⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp left with rfl | ha <;> rcases List.mem_cons.mp right with rfl | hd
    · unfold DataBlock.caseSlot; omega
    · have := (earlier _ hd).1
      unfold DataBlock.caseSlot at *
      omega
    · have := (earlier _ ha).1
      unfold DataBlock.caseSlot at *
      omega
    · exact ih later ha hd

private def NoConstructor (s : Header) (t : Raw) :=
  ∀ d ∈ s.data, ∀ (i : Nat) (c : Nat × Raw), d.family.ctors[i]? = some c → (spine t).1 ≠ .atom c.1

private theorem not_constructor {s g dag op} (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) :
    NoConstructor s (.atom (objectKey op.slot)) := by
  intro d mem i c slot
  obtain ⟨name,ty,hit,rfl⟩ := actual_slot slot
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  intro bad
  have eq := Raw.atom.inj (show Raw.atom (objectKey op.slot) =
    .atom (objectKey (d.first+i)) from bad)
  cases op with
  | simple j a =>
    have distinct := separated s.history.order reg.2 mem bound
    simp only [Operator.slot,objectKey] at eq
    omega
  | projected j p =>
    have beyond := (read_projection graph reg.2.1).2.2.1
    have index := (List.getElem?_eq_some_iff.mp ((s.history.slots d mem).ctorAt hit)).choose
    simp only [Operator.slot,objectKey] at eq
    omega

-- A pending case must stay distinct from both a constructor and a pair.
-- In particular, encountering a projection cannot expose a different
-- branch while the inner case is still waiting to fire.
private def Waiting (s : Header) (t : Raw) :=
  (∀ slot xs, HeadPath slot t xs → NoConstructor s (.atom (objectKey slot))) ∧
    ∀ a b, ¬ Selection t (.pair a b)

private theorem Waiting.pick {s x y} (wait : Waiting s y) (sel : Selection x y) : Waiting s x := by
  refine ⟨?_,fun a b pick => wait.2 a b (sel.residual pick (by simp))⟩
  intro slot xs path
  apply wait.1 slot xs
  cases path with
  | atom endAt => exact .atom (sel.residual endAt (by simp))
  | app endAt rest => exact .app (sel.residual endAt (by simp)) rest

private theorem Waiting.app {s f} (wait : Waiting s f) (x : Raw) : Waiting s (.app f x) := by
  refine ⟨?_,by intro a b pick; cases pick⟩
  intro slot xs path
  cases path with
  | atom sel => cases sel
  | app sel rest =>
    cases sel
    exact wait.1 _ _ rest

private theorem waiting_head {s g dag op t xs} (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (head : HeadPath op.slot t xs) : Waiting s t := by
  induction head with
  | atom sel =>
    apply Waiting.pick _ sel
    refine ⟨?_,by intro a b pick; cases pick⟩
    intro slot xs path
    cases path with
    | atom other =>
      have fixed {k y} (step : Selection (.atom k) y) : y = .atom k := by cases step; rfl
      rw [fixed other]
      exact not_constructor graph reg
    | app other => cases other
  | app sel _ ih => exact (ih.app _).pick sel

-- A subject frame cannot arise from an ordinary outer elimination.
-- Route supplies the registered operator at each such boundary.
private def Operators (s : Header) (g : Graph) (fs : List Demand) :=
  ∀ fn, Demand.subject fn ∈ fs → ∃ (op : Operator) (xs : List Raw), op.Registered s g ∧
    fn = apps (.atom (objectKey op.slot)) xs

private theorem Route.operators {s g fs} (path : Route s g fs) : Operators s g fs := by
  have ordinary {us : List Demand} (straight : us.all outer) (fn) (hit : Demand.subject fn ∈ us) :
      False := by
    have := List.all_eq_true.mp straight _ hit
    contradiction
  induction path with
  | direct straight => exact fun fn hit => (ordinary straight fn hit).elim
  | @subject op xs fs inner h reg _ straight _ ih =>
    intro fn hit
    rcases List.mem_append.mp hit with part | tail
    · rcases List.mem_append.mp part with early | here
      · exact (ordinary straight fn early).elim
      · exact ⟨op,xs,reg,by simpa using here⟩
    · exact ih fn tail

private theorem Path.waiting {s g dag src fs t} (origin : Path src fs t)
    (graph : readGraph s dag = some g) (guarded : Operators s g fs) (start : Waiting s t) :
    Waiting s src := by
  induction origin with
  | here => exact start
  | pick sel _ ih => exact (ih guarded start).pick sel
  | frame f _ ih =>
    have wait := ih (fun fn hit => guarded fn (List.mem_cons_of_mem _ hit)) start
    cases f with
    | arg x => exact wait.app x
    | proj side =>
      rename_i operand _ _ _
      have impossible {z} (chosen : Selection (.proj side operand) z)
          (final : ∀ l x, z ≠ .proj l x) : False := by
        cases chosen with
        | same => exact final _ _ rfl
        | left pair _ | right pair _ => exact wait.2 _ _ pair
      refine ⟨?_,fun _ _ chosen => impossible chosen (by simp)⟩
      intro slot xs path
      cases path with
      | atom sel | app sel => exact (impossible sel (by simp)).elim
    | cases l r =>
      refine ⟨?_,by intro a b pick; rw [fill] at pick; cases pick⟩
      intro slot xs path
      cases path with
      | atom sel | app sel => rw [fill] at sel; cases sel
    | subject fn =>
      obtain ⟨op,xs,reg,rfl⟩ := guarded _ (.head _)
      exact (waiting_head graph reg (.plain _ xs)).app _
  | subject head _ _ =>
    obtain ⟨op,xs,reg,eq⟩ := guarded _ (.head _)
    obtain ⟨rfl,rfl⟩ := HeadPath.inj eq
    exact (waiting_head graph reg head).app _

private theorem blocked {s g dag op x} (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (clear : NoConstructor s x) (fn h : Raw) :
    op.fire (.app (.app fn x) h) = none := by
  have mem : op.owner ∈ s.data := by
    cases op with
    | simple => exact reg.2
    | projected => exact (read_projection graph reg.2.1).2.1
  cases hit : op.fire (.app (.app fn x) h) with
  | none => rfl
  | some y =>
    obtain ⟨i,c,p,_,args,_,slot,_,_,_,eq,_⟩ := Operator.fire_iff.mp hit
    have same := (Raw.app.inj (Raw.app.inj eq).1).2
    exact (clear _ mem _ _ slot (by simp [same,spine_apps,spine])).elim

theorem Route.waits {s g dag op outer fs a middle b x slot fields} (path : Route s g fs)
    (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (redex : op.Exposes a middle b)
    (origin : Path x fs a) (waiting : Operator.Registered s g outer)
    (child : HeadPath slot x fields) (fn h : Raw) :
    outer.fire (.app (.app fn (apps (.atom (objectKey slot)) fields)) h) = none := by
  obtain ⟨_,_,_,_,_,head,_⟩ := redex
  have wait := origin.waiting graph path.operators (waiting_head graph reg head)
  apply blocked graph waiting _ fn h
  intro d mem i c pos eq
  apply wait.1 _ _ child d mem i c pos
  simpa [spine_apps,spine] using eq

private theorem Path.not_lam {src fs x t} (origin : Path src fs x) (inner : x ≠ .lam t) :
    src ≠ .lam t := by
  induction origin with
  | here => exact inner
  | pick sel _ ih => cases sel <;> first | exact ih inner | simp
  | frame f => cases f <;> simp [fill]
  | subject => simp

theorem FiredAt.not_lam {s g x reached y observe} (step : FiredAt s g x reached y observe) (t) : x ≠ .lam t := by
  obtain ⟨_,_,_,_,_,_,_,origin,_,_,_,_,_,_,_,head,_⟩ := step
  have rigid {slot x xs} (path : HeadPath slot x xs) : x ≠ .lam t := by
    cases path with
    | atom sel | app sel => cases sel <;> simp
  exact origin.not_lam (rigid head)

end Demand

#print axioms Operator.fire_iff
#print axioms Operator.Exposes.visit
#print axioms Operator.Exposes.forward
#print axioms Demand.Route.waits
end No.EventText
