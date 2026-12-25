import ConstructorForm

/- A returned constructor tree can supply arguments of a later request.
   The recursive hypothesis gives a derivation and the full constructor
   invariant. Merely having a compatible outer constructor would not
   justify applying the same hypothesis again. -/
namespace No.Coverage.Schedule

def rowForm (p : Plan) (xs : Row) :=
  xs.all fun x => pattern (signature p) x 0

def constructorClause (p : Plan) (r : Clause) :=
  rowForm p r.inputs && pattern (signature p) r.result 0 &&
  r.calls.all fun c => rowForm p c.inputs && pattern (signature p) c.result 0

theorem rowForm_iff {p xs} (ok : rowForm p xs = true) (s : Sub) :
    (∀ x ∈ request s xs, Form (signature p) x 0) ↔
      Known (fun x => Form (signature p) x 0) s (learn xs) := by
  have all := List.all_eq_true.mp ok
  constructor
  · intro trees i hi
    obtain ⟨x,hx,hit⟩ := List.mem_flatMap.mp hi
    exact (form_act (all x hx) s).mp (trees _ (List.mem_map_of_mem hx)) i hit
  · intro known x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact (form_act (all u hu) s).mpr fun i hi =>
      known i (List.mem_flatMap.mpr ⟨u,hu,hi⟩)

def constructorClosed (p : Plan) :=
  homogeneous p && shapes p && p.clauses.all (constructorClause p)

-- The same substitution law reads a tree from the clause head or a
-- returned pattern and writes it into a new request or the conclusion.
theorem constructor_reentry {p : Plan} {d : Callees} (closed : constructorClosed p = true)
    (targets : ∀ c m, d.resolve c = some m → homogeneous (d.plan m) = true ∧
      signature (d.plan m) = signature p) :
    shapes p = true ∧ Reentry p (uniform fun x => Form (signature p) x 0) d := by
  simp only [constructorClosed,constructorClause,Bool.and_eq_true,List.all_eq_true] at closed
  obtain ⟨⟨grammar,shape⟩,rules⟩ := closed
  refine ⟨shape,?_⟩
  constructor
  · exact fun h => h
  · intro r s hr initial
    exact (rowForm_iff (rules r hr).1.1 s).mp (input_form grammar initial)
  · intro r c s hr hc _ m found length _ known
    obtain ⟨target,eq⟩ := targets c m found
    change Input _ _
    apply form_input target (by simpa [request] using length)
    rw [eq]
    exact (rowForm_iff ((rules r hr).2 c hc).1 s).mpr known
  · intro r c s hr hc _ _
    exact (form_act ((rules r hr).2 c hc).2 s).mp
  · intro r s hr
    exact (form_act (rules r hr).1.2 s).mpr

theorem constructor_complete {p : Plan} {xs}
    (valid : covers p = true) (closed : constructorClosed p = true)
    (wf : WellFounded (Calls p)) (given : Input p xs) :
    Answer p (fun x => Form (signature p) x 0) xs := by
  have grammar := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp closed).1).1
  obtain ⟨shape,law⟩ := constructor_reentry (d := .single p) closed (fun _ _ _ => ⟨grammar,rfl⟩)
  exact law.complete valid shape wf given

-- The two ways to establish closure under recursive requests have
-- the same conclusion. The coverage check needs a single traversal.
def recursiveInputs (p : Plan) := closedRequests p || constructorClosed p

def checkOrderedCoverage (text : String) : Option OrderedPlan := do
  let p ← parseOrdered text
  guard (coversWith p.toPlan (fun r c => lexSmaller r c p.positions))
  return p

-- Every schedule previously accepted for recursive use still checks.
theorem ordered_of_inherited {text p} (ok : checkText text = some p)
    (closed : closedRequests p = true) :
    checkOrderedCoverage text = some ⟨p,[]⟩ ∧ recursiveInputs p = true := by
  have order := checkTermination_of_checked ok
  simp [checkText,Option.bind_eq_some_iff,guard] at ok
  simp [checkTermination,Option.bind_eq_some_iff,guard] at order
  have both := coversWith_iff.mpr ⟨coversWith_covers (accepts_coversWith ok.2),order.2⟩
  simp [checkOrderedCoverage,order.1,guard,both,recursiveInputs,closed]

theorem ordered_complete {text p xs} (ok : checkOrderedCoverage text = some p)
    (closed : recursiveInputs p.toPlan = true) (given : Input p.toPlan xs) :
    ∃ y : Result p.toPlan xs, Derives p.toPlan xs y.val := by
  simp [checkOrderedCoverage,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨valid,order⟩ := coversWith_iff.mp ok.2
  have wf := terminating order
  rcases Bool.or_eq_true_iff.mp closed with inherited | constructed
  · exact inherited_complete valid inherited wf given
  · obtain ⟨y,proof,_⟩ := constructor_complete valid constructed wf given
    exact ⟨y,proof⟩

#print axioms constructor_complete
#print axioms ordered_of_inherited
#print axioms ordered_complete
end No.Coverage.Schedule
