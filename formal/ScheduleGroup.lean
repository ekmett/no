import AnswerInduction

/- The source checker supplies one closed set of mutually recursive
   families. Each member has its own full telescope and order. A child
   request carries the callee's identity and follows its coordinates. -/
namespace No.Coverage.Schedule.Group

abbrev Goal := OrderedPlan × Row

def resolve (g : Group) (c : Call) : Option OrderedPlan :=
  g.members.find? (fun q => q.family == c.family)

def dispatch (g : Group) : Callees := ⟨OrderedPlan,g.resolve,OrderedPlan.toPlan⟩

theorem resolved_name {g : Group} {c q} (found : g.dispatch.resolve c = some q) :
    (g.dispatch.plan q).family = c.family := by simpa using List.find?_some found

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
      checkSpineBy g.dispatch r (vars r.result)
        (fun _ c => g.fits p r c) (learn r.inputs) r.calls

def Calls (g : Group) (child parent : Goal) :=
  parent.1 ∈ g.members ∧ ∃ r ∈ parent.1.clauses, ∃ c ∈ r.calls,
    g.resolve c = some child.1 ∧ ∃ s,
      child.2 = request s c.inputs ∧ parent.2 = request s r.inputs

variable {g : Group} {p q : OrderedPlan}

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

theorem terminates (ok : g.ordered) : WellFounded g.Calls := wellFounded (steps ok)

def checkTermination (text : String) : Option Group := do
  let g ← parseGroup text
  guard g.ordered
  return g

theorem checkedTermination {text} (ok : checkTermination text = some g) :
    WellFounded g.Calls := by
  simp [checkTermination,Option.bind_eq_some_iff,guard] at ok
  exact wellFounded (steps ok.2)

-- Chaining answers into newly built arguments uses a common constructor
-- grammar. Directly inherited requests need no common output schema.
private def outputs (p : OrderedPlan) := (p.output,p.choices)

private def sharedOutputs (g : Group) :=
  g.members.head?.any fun base => g.members.all fun p => decide (outputs p = outputs base)

private theorem same (ok : g.sharedOutputs = true) (hp : p ∈ g.members) (hq : q ∈ g.members) :
    outputs p = outputs q := by
  simp only [sharedOutputs,Option.any_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,fixed⟩ := ok
  exact (fixed _ hp).trans (fixed _ hq).symm

-- Every recursive proof establishes the named premise, even when two
-- relations have identical input and output signatures.
inductive Derives (g : Group) : String → Row → P → Prop where
  | apply {p : OrderedPlan} {r : Clause} {s : Sub} : p ∈ g.members → r ∈ p.clauses →
      Filled s r.params →
      (∀ c ∈ r.calls, Derives g c.family (request s c.inputs) (act s c.result)) →
      Derives g p.family (request s r.inputs) (act s r.result)

def covered (g : Group) (p : OrderedPlan) :=
  p.positions.length == g.width && coversBy g.dispatch p.toPlan (g.fits p)

-- For a direct request, check the destination axes at the resolved
-- callee in the same traversal as descent and return inversion.
private def inherited (g : Group) (p : OrderedPlan) :=
  (p.world.isEmpty && shapes p.toPlan) && p.positions.length == g.width &&
    coversBy g.dispatch p.toPlan (fun r c q => g.fits p r c q &&
      directRequest p.toPlan (OrderedPlan.toPlan q) r c)

private def trees (g : Group) :=
  g.sharedOutputs && g.members.all (fun p => constructorClosed p.toPlan)

-- The replayable fragment uses the constructor-tree branch of recursive.
def folds (g : Group) := g.trees && g.members.all g.covered

def recursive (g : Group) :=
  if g.trees then g.members.all g.covered else g.members.all g.inherited

private theorem implied (ok : ∀ p ∈ g.members, g.inherited p = true) (m : OrderedPlan)
    (mem : m ∈ g.members) : g.covered m = true := by
  obtain ⟨prior,calls⟩ := Bool.and_eq_true_iff.mp (ok _ mem)
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp prior).2,
    coversBy.weaken calls (fun _ _ _ _ _ _ h => (Bool.and_eq_true_iff.mp h).1)⟩

private theorem inheritance (ok : ∀ p ∈ g.members, g.inherited p = true)
    (m : OrderedPlan) (mem : m ∈ g.members) :
    shapes m.toPlan = true ∧ Reentry m.toPlan (uniform fun _ => True) g.dispatch := by
  have ready (q) (hq : q ∈ g.members) : shapes q.toPlan = true := by
    have checked := ok q hq
    simp only [inherited,Bool.and_eq_true] at checked
    exact checked.1.1.2
  refine ⟨ready m mem,.direct ?_⟩
  intro r c s hr hc parent q found len ground
  have calls := coversBy.calls (Bool.and_eq_true_iff.mp (ok _ mem)).2 hr
  have checked : ∀ c ∈ r.calls, ∀ q, g.resolve c = some q →
      directRequest m.toPlan q.toPlan r c = true := by
    refine checkSpineBy.each calls ?_
    intro ks b resolved hit tests q edge
    obtain rfl := Option.some.inj (edge.symm.trans hit)
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tests).1).2
  exact direct_input (ready m mem) (ready _ (List.mem_of_find?_eq_some found))
    (checked c hc _ found) len parent ground

theorem shaped (ok : g.recursive = true) (member : p ∈ g.members) :
    shapes p.toPlan = true := by
  unfold recursive at ok
  split at ok
  · rename_i mode
    have closed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp mode).2 p member
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp closed).1).2
  · exact (inheritance (List.all_eq_true.mp ok) p member).1

-- The recursive checker and termination checker resolve the same
-- callee at each step. Forget the inversion and coverage obligations.
theorem ordered_of_coverage (ok : ∀ p ∈ g.members, g.covered p = true) :
    g.ordered = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨width,cov⟩ := Bool.and_eq_true_iff.mp (ok p hp)
  have scope := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cov).1).1
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨width,scope⟩,?_⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨head,calls⟩ := Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (coversBy.rule cov hr)).1
  exact Bool.and_eq_true_iff.mpr ⟨head,checkSpineBy.weaken calls
    (fun _ h => List.mem_append_right _ h)
    (fun _ _ _ _ _ check => (Bool.and_eq_true_iff.mp check).1)⟩

theorem coverage (valid : ∀ p ∈ g.members, g.covered p = true) (member : p ∈ g.members) :
    CoverageAt g.dispatch p.toPlan := by
  refine ⟨coversBy.weaken (Bool.and_eq_true_iff.mp (valid p member)).2
    (fun _ _ _ _ _ _ _ => rfl),?_⟩
  intro c q found
  have hq := List.mem_of_find?_eq_some found
  have checks := (Bool.and_eq_true_iff.mp (valid q hq)).2
  have inBounds := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1
  simpa [List.all_eq_true] using inBounds

theorem recursive_coverage (ok : g.recursive = true) (member : p ∈ g.members) :
    CoverageAt g.dispatch p.toPlan := by
  unfold recursive at ok
  split at ok
  · exact coverage (List.all_eq_true.mp ok) member
  · exact coverage (implied (List.all_eq_true.mp ok)) member

theorem folds_ok (ok : g.folds = true) :
    g.recursive = true ∧ ∀ p ∈ g.members, constructorClosed p.toPlan = true ∧
      CoverageAt g.dispatch p.toPlan := by
  obtain ⟨mode,valid⟩ := Bool.and_eq_true_iff.mp ok
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp mode).2
  exact ⟨by simp [recursive,mode,valid],fun p h => ⟨all p h,coverage (List.all_eq_true.mp valid) h⟩⟩

theorem solve {spec : Contract}
    (valid : ∀ p ∈ g.members, g.covered p = true)
    (laws : ∀ p ∈ g.members, shapes p.toPlan = true ∧ Reentry p.toPlan spec g.dispatch) :
    ∀ state : Goal, state.1 ∈ g.members → spec.inputs state.1.toPlan state.2 →
      AnswerFor state.1.toPlan spec (Derives g state.1.family) state.2 := by
  intro state
  induction state using (wellFounded (steps (ordered_of_coverage valid))).induction
  rename_i state ih
  obtain ⟨p,xs⟩ := state
  intro member given
  obtain ⟨shape,law⟩ := laws p member
  apply law.step (prove:=Derives g) (coverage valid member) shape given
  · exact fun _ hr _ full => .apply member hr full
  intro r hr c hc s q found root input
  have hq := List.mem_of_find?_eq_some found
  rw [←resolved_name found]
  exact ih (q,request s c.inputs) ⟨member,r,hr,c,hc,found,s,rfl,root.symm⟩ hq input

theorem complete (ok : g.recursive = true) (member : p ∈ g.members)
    {xs} (given : Input p.toPlan xs) :
    ∃ y : Result p.toPlan xs, Derives g p.family xs y.val := by
  unfold recursive at ok
  split at ok
  · rename_i trees
    obtain ⟨shared,closed⟩ := Bool.and_eq_true_iff.mp trees
    have constructed := List.all_eq_true.mp closed
    have valid := List.all_eq_true.mp ok
    have sig : ∀ p q, outputs p = outputs q → signature p.toPlan = signature q.toPlan := by
      intro p q eq
      unfold signature
      rw [(Prod.mk.inj eq).2]
    have laws (q) (hq : q ∈ g.members) := constructor_reentry (d:=g.dispatch) (constructed _ hq) (by
      intro c u found
      have hu := List.mem_of_find?_eq_some found
      have checks := (Bool.and_eq_true_iff.mp (constructed _ hu)).1
      exact ⟨(Bool.and_eq_true_iff.mp checks).1,sig _ _ (same shared hu hq)⟩)
    obtain ⟨y,h,_⟩ := solve (spec := uniform fun x => Form (signature p.toPlan) x 0) valid
      (fun q hq => by rw [sig p q (same shared member hq)]; exact laws q hq) (p,xs) member given
    exact ⟨y,h⟩
  · have inherited := List.all_eq_true.mp ok
    obtain ⟨y,h,_⟩ := solve (implied inherited) (inheritance inherited) (p,xs) member given
    exact ⟨y,h⟩

def checkRecursive (text : String) : Option Group := do
  let g ← parseGroup text
  guard g.recursive
  return g

theorem termination_of_recursive {text} (ok : checkRecursive text = some g) :
    checkTermination text = some g := by
  simp [checkRecursive,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨parsed,checks⟩ := ok
  unfold recursive at checks
  have covered : ∀ p ∈ g.members, g.covered p = true := by
    split at checks
    · exact List.all_eq_true.mp checks
    · exact implied (List.all_eq_true.mp checks)
  simp [checkTermination,parsed,guard,ordered_of_coverage covered]

theorem checkedRecursive {text} (ok : checkRecursive text = some g) :
    ∀ p ∈ g.members, ∀ xs, Input p.toPlan xs →
      ∃ y : Result p.toPlan xs, Derives g p.family xs y.val := by
  simp [checkRecursive,Option.bind_eq_some_iff,guard] at ok
  exact fun _ mem _ given => complete ok.2 mem given

#print axioms solve
#print axioms terminates
#print axioms checkedTermination
#print axioms termination_of_recursive
#print axioms checkedRecursive
end No.Coverage.Schedule.Group
