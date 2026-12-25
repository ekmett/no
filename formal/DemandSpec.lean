import ProjectedStep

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

def FiredAt (s : Header) (g : Graph) (t u : Raw) : Prop :=
  ∃ op : Operator, ∃ fs a b, op.Registered s g ∧ Route s g fs ∧
    t = plug fs a ∧ u = plug fs b ∧ op.Principal a b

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
    (reg : Operator.Registered s g op) (xs : List Raw) (x h : Raw) :
    NoConstructor s (.app (.app (apps (.atom (objectKey op.slot)) xs) x) h) := by
  intro d mem i c slot
  obtain ⟨name,ty,hit,rfl⟩ := actual_slot slot
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  intro bad
  have eq := Raw.atom.inj (by simpa only [spine,spine_apps] using bad :
    Raw.atom (objectKey op.slot) = .atom (objectKey (d.first+i)))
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

private theorem NoConstructor.outer {s t fs} (clear : NoConstructor s t) (ok : List.all fs Demand.outer) :
    NoConstructor s (plug fs t) := by
  induction fs with
  | nil => exact clear
  | cons f fs ih =>
    obtain ⟨direct,more⟩ := Bool.and_eq_true_iff.mp ok
    cases f with
    | subject => contradiction
    | arg => exact ih more
    | proj | cases => intro d mem i c slot; simp [plug_cons,fill,spine]

private theorem Route.no_constructor {s g dag op fs a b} (path : Route s g fs)
    (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (fired : op.Principal a b) :
    NoConstructor s (plug fs a) := by
  cases path with
  | direct straight =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := fired
    exact (not_constructor graph reg _ _ _).outer straight
  | @subject next xs fs inner h valid _ straight _ =>
    simpa only [plug,List.foldr_append,List.foldr_cons,List.foldr_nil,fill] using
      (not_constructor graph valid xs (plug inner a) h).outer straight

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

theorem Route.waits {s g dag op outer fs a b} (path : Route s g fs)
    (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (redex : op.Principal a b)
    (waiting : Operator.Registered s g outer) (fn h : Raw) :
    outer.fire (.app (.app fn (plug fs a)) h) = none :=
  blocked graph waiting (path.no_constructor graph reg redex) fn h

theorem FiredAt.not_lam {s g x y} (step : FiredAt s g x y) (t) : x ≠ .lam t := by
  obtain ⟨_,fs,_,_,_,_,rfl,_,contract⟩ := step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := contract
  cases fs with
  | nil => intro eq; contradiction
  | cons f fs => cases f <;> simp [plug_cons,fill]

end Demand

#print axioms Operator.fire_iff
#print axioms Demand.Route.waits
end No.EventText
