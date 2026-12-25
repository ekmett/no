import AnswerInduction

/- The source checker supplies one closed set of mutually recursive
   families. Each member has its own full telescope and order. A child
   request carries the callee's identity and follows its coordinates. -/
namespace No.Coverage.Schedule.Group

abbrev Goal := OrderedPlan × Row

def resolve (g : Group) (c : Call) : Option OrderedPlan :=
  g.members.find? (fun q => q.family == c.family)

def width (g : Group) := (g.members.head?.map fun p => p.positions.length).getD 0

-- Select the measured subrow, preserving the declaration's order of
-- coordinates. Selection commutes with every clause substitution.
private def measured (p : OrderedPlan) (xs : Row) :=
  p.positions.filterMap fun i => xs[i]?

private theorem measured_request (p : OrderedPlan) (s : Sub) (xs : Row) :
    measured p (request s xs) = request s (measured p xs) := by
  simp only [measured,request,List.getElem?_map,List.map_filterMap]

def decreases (g : Group) (p q : OrderedPlan) (r : Clause) (c : Call) :=
  lexSmaller {r with inputs := measured p r.inputs} {c with inputs := measured q c.inputs}
    (List.range g.width)

private def fits (g : Group) (p : OrderedPlan) (r : Clause) (c : Call) (q : OrderedPlan) :=
  term q.names.length true (target q.toPlan c.inputs) && g.decreases p q r c

def ordered (g : Group) : Bool :=
  g.members.all fun p =>
    (p.positions.length == g.width && (vars p.output).all (· < p.inputs.length)) &&
    p.clauses.all fun r =>
      headFits p.toPlan r &&
      checkSpineBy g.resolve OrderedPlan.toPlan r (vars r.result)
        (fun _ c => g.fits p r c) (learn r.inputs) r.calls

def Calls (g : Group) (child parent : Goal) :=
  parent.1 ∈ g.members ∧ ∃ r ∈ parent.1.clauses, ∃ c ∈ r.calls,
    g.resolve c = some child.1 ∧ ∃ s,
      child.2 = request s c.inputs ∧ parent.2 = request s r.inputs

variable {g : Group} {p q : OrderedPlan} {r : Clause} {c : Call}

private def Descent (g : Group) :=
  ∀ p ∈ g.members, ∀ r ∈ p.clauses, ∀ c ∈ r.calls,
    ∃ q, g.resolve c = some q ∧ g.decreases p q r c = true

private theorem steps (ok : g.ordered = true) : g.Descent := by
  intro p mem r hr
  have rows := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)).2
  have calls := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows _ hr)).2
  exact checkSpineBy.each calls (fun _ _ q hit test => ⟨q,hit,(Bool.and_eq_true_iff.mp test).2⟩)

private theorem wellFounded (ok : g.Descent) : WellFounded g.Calls := by
  apply Subrelation.wf _ (invImage (fun goal : Goal => measured goal.1 goal.2)
    (lexOrder (List.range g.width))).wf
  rintro ⟨q,child⟩ ⟨p,parent⟩ ⟨mem,r,hr,c,hc,found,s,rfl,rfl⟩
  obtain ⟨other,eq,smaller⟩ := ok p mem r hr c hc
  obtain rfl := Option.some.inj (eq.symm.trans found)
  change (lexOrder _).rel (measured _ _) (measured _ _)
  rw [measured_request,measured_request]
  exact lexStrict smaller s

def checkTermination (text : String) : Option Group := do
  let g ← parseGroup text
  guard g.ordered
  return g

theorem checkedTermination {text} (ok : checkTermination text = some g) :
    WellFounded g.Calls := by
  simp [checkTermination,Option.bind_eq_some_iff,guard] at ok
  exact wellFounded (steps ok.2)

-- Re-entry needs identical constructor diagrams and result schemas,
-- even though the members' selected coordinates and clauses may differ.
deriving instance DecidableEq for Axis
deriving instance DecidableEq for Argument
deriving instance DecidableEq for Field

private structure Interface where
  symbols : Nat
  arity : Nat
  axes : List Axis
  fields : List Field
  output : P
  choices : List Choice
  deriving DecidableEq

private def view (p : OrderedPlan) : Interface :=
  ⟨p.names.length,p.inputs.length,p.axes,p.fields,p.output,p.choices⟩

private def uniform (g : Group) :=
  g.members.head?.any fun base => g.members.all fun p => decide (view p = view base)

private theorem same (ok : g.uniform = true) (hp : p ∈ g.members) (hq : q ∈ g.members) :
    view p = view q := by
  simp only [uniform,Option.any_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,fixed⟩ := ok
  exact (fixed _ hp).trans (fixed _ hq).symm

private theorem transfer (eq : view p = view q) {xs} (given : Input p.toPlan xs) :
    Input q.toPlan xs := by
  simp only [view,Interface.mk.injEq] at eq
  obtain ⟨symbols,len,axes,fields,_⟩ := eq
  have move {a x y} (tree : Canonical p.toPlan a x y) : Canonical q.toPlan a x y := by
    induction tree with
    | hyp h => contradiction
    | node member _ ih =>
      refine .node member ?_
      intro f mem ok
      rw [←fields] at mem
      simp only [direct,←symbols] at ok
      exact ih f mem ok
  refine ⟨given.1.trans len,given.2.1,?_⟩
  intro a mem
  rw [←axes] at mem
  exact move (given.2.2 _ mem)

private theorem result (eq : view p = view q) {xs} (y : Result q.toPlan xs) :
    Compatible p.toPlan (target p.toPlan xs) y.val := by
  simp only [view,Interface.mk.injEq] at eq
  obtain ⟨_,_,_,_,out,choices⟩ := eq
  unfold Compatible target
  rw [out,choices]
  exact y.property.2

-- Every recursive proof establishes the named premise, even when two
-- relations have identical input and output signatures.
inductive Derives (g : Group) : String → Row → P → Prop where
  | apply {p : OrderedPlan} {r : Clause} {s : Sub} : p ∈ g.members → r ∈ p.clauses →
      Filled s r.params →
      (∀ c ∈ r.calls, Derives g c.family (request s c.inputs) (act s c.result)) →
      Derives g p.family (request s r.inputs) (act s r.result)

private def covered (g : Group) (p : OrderedPlan) :=
  p.positions.length == g.width &&
    coversWith p.toPlan (fun r c => (g.resolve c).any (g.fits p r c))

def recursive (g : Group) :=
  g.uniform &&
    (g.members.all (fun p => closedRequests p.toPlan) ||
      g.members.all (fun p => constructorClosed p.toPlan)) &&
    g.members.all g.covered

-- The recursive checker can use the shared interface for inversion.
-- The same requests still pass descent with each callee looked up at
-- its own interface, as in the standalone termination checker.
private theorem ordered_of (shared : g.uniform = true)
    (ok : ∀ p ∈ g.members, g.covered p = true) : g.ordered = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨width,cov⟩ := Bool.and_eq_true_iff.mp (ok p hp)
  have scope := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cov).1).1
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨width,scope⟩,?_⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨head,calls⟩ := Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (coversWith.rule cov hr)).1
  refine Bool.and_eq_true_iff.mpr ⟨head,checkSpine.weakenBy calls
    (fun _ h => List.mem_append_right _ h) ?_⟩
  intro ks c _ check
  have target := (Bool.and_eq_true_iff.mp check).1
  rw [Option.any_eq_true] at target
  obtain ⟨q,found,hit⟩ := target
  have eq := same shared (List.mem_of_find?_eq_some found) hp
  exact ⟨q,found,congrArg Interface.arity eq,congrArg Interface.output eq,hit⟩

private theorem solve {good : OrderedPlan → P → Prop}
    (shared : g.uniform = true) (valid : ∀ p ∈ g.members, g.covered p = true)
    (laws : ∀ p ∈ g.members, shapes p.toPlan = true ∧ Reentry p.toPlan (good p))
    (transport : ∀ p q, view p = view q → good p = good q) :
    ∀ state : Goal, state.1 ∈ g.members → Input state.1.toPlan state.2 →
      AnswerFor state.1.toPlan (good state.1) (Derives g state.1.family) state.2 := by
  have dec := steps (ordered_of shared valid)
  intro state
  induction state using (wellFounded dec).induction
  rename_i state ih
  obtain ⟨p,xs⟩ := state
  intro member given
  obtain ⟨shape,law⟩ := laws p member
  have localOk := coversWith_covers (Bool.and_eq_true_iff.mp (valid p member)).2
  apply law.step (prove:=Derives g) localOk shape given
  · exact fun _ hr _ full => .apply member hr full
  intro r hr c hc s root input
  obtain ⟨q,found,_⟩ := dec p member r hr c hc
  have hq := List.mem_of_find?_eq_some found
  have family : q.family = c.family := by simpa using List.find?_some found
  have eq := same shared member hq
  obtain ⟨y,proof,safe⟩ := ih (q,request s c.inputs)
    ⟨member,r,hr,c,hc,found,s,rfl,root.symm⟩ hq (transfer eq input)
  refine ⟨⟨y.val,y.property.1,result eq y⟩,?_,?_⟩
  · rw [←family]
    exact proof
  · rw [transport p q eq]
    exact safe

theorem complete (ok : g.recursive = true) (member : p ∈ g.members)
    {xs} (given : Input p.toPlan xs) :
    ∃ y : Result p.toPlan xs, Derives g p.family xs y.val := by
  simp only [recursive,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨shared,laws⟩,valid⟩ := ok
  rcases laws with inherited | constructed
  · obtain ⟨y,h,_⟩ := solve (good := fun _ _ => True) shared valid
      (fun _ m => inherited_reentry (inherited _ m)) (fun _ _ _ => rfl) (p,xs) member given
    exact ⟨y,h⟩
  · have transfer : ∀ p q, view p = view q → signature p.toPlan = signature q.toPlan := by
      intro p q eq
      unfold signature
      rw [show p.choices = q.choices from congrArg Interface.choices eq]
    obtain ⟨y,h,_⟩ := solve (good := fun p x => Form (signature p.toPlan) x 0) shared valid
      (fun _ m => constructor_reentry (constructed _ m))
      (fun p q eq => by dsimp only; rw [transfer p q eq]) (p,xs) member given
    exact ⟨y,h⟩

def checkRecursive (text : String) : Option Group := do
  let g ← parseGroup text
  guard g.recursive
  return g

theorem termination_of_recursive {text} (ok : checkRecursive text = some g) :
    checkTermination text = some g := by
  simp [checkRecursive,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨parsed,valid⟩ := ok
  simp only [recursive,Bool.and_eq_true,List.all_eq_true] at valid
  simp [checkTermination,parsed,guard,ordered_of valid.1.1 valid.2]

theorem checkedRecursive {text} (ok : checkRecursive text = some g) :
    ∀ p ∈ g.members, ∀ xs, Input p.toPlan xs →
      ∃ y : Result p.toPlan xs, Derives g p.family xs y.val := by
  simp [checkRecursive,Option.bind_eq_some_iff,guard] at ok
  exact fun _ mem _ given => complete ok.2 mem given

#print axioms checkedTermination
#print axioms termination_of_recursive
#print axioms checkedRecursive
end No.Coverage.Schedule.Group
