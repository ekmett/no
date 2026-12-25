import Coverage

/- The producer supplies unsplit inputs, constructor axes and clause
   patterns. The verifier enumerates the product and independently builds
   a checked refinement certificate for every tuple. -/
namespace No.Coverage

structure Axis where
  input : P
  domain : P
  choices : List (P × P)

structure Matrix where
  inputs : Row
  axes : List Axis
  rules : List Row

def branches : List Axis → List Equations
  | [] => [[]]
  | a::axes =>
    let rest := branches axes
    a.choices.flatMap fun (term,ty) =>
      rest.map fun tail => (a.domain,ty)::(a.input,term)::tail

inductive Selection : List Axis → Equations → Prop where
  | nil : Selection [] []
  | pick {a : Axis} : (term,ty) ∈ a.choices → Selection axes es →
      Selection (a::axes) ((a.domain,ty)::(a.input,term)::es)

theorem branches_iff {axes es} : es ∈ branches axes ↔ Selection axes es := by
  constructor
  · intro h
    induction axes generalizing es with
    | nil => simp [branches] at h; subst es; exact .nil
    | cons a axes ih =>
      obtain ⟨⟨term,ty⟩,choice,more⟩ := List.mem_flatMap.mp h
      obtain ⟨tail,hit,rfl⟩ := List.mem_map.mp more
      exact .pick choice (ih hit)
  · intro h
    induction h with
    | nil => simp [branches]
    | pick choice _ ih =>
      exact List.mem_flatMap.mpr ⟨_,choice,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

private def bindings : P → P → List (Nat × P)
  | .var i,t => [(i,t)]
  | .app f x,.app g y => bindings f g ++ bindings x y
  | _,_ => []

-- A repeated variable uses its first candidate. The final checker
-- compares every occurrence, including those omitted by this heuristic.
def fit (input row : Row) : Option (List P) := do
  let pairs := (row.zip input).flatMap fun (p,t) => bindings p t
  let size : Nat := pairs.foldl (fun n b => max n (b.1+1)) 0
  guard (size ≤ 4096)
  let args := (List.range size).map fun i => (pairs.lookup i).getD (.var i)
  guard (row.map (act (assignment args)) = input)
  return args

theorem fit_ok {input row args} (ok : fit input row = some args) :
    row.map (act (assignment args)) = input := by
  simp [fit,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,eq,rfl⟩ := ok
  exact eq

private def choose (input : Row) (rules : List Row) : Option Certificate :=
  rules.zipIdx.findSome? fun (row,i) => (fit input row).map (.matchRow i)

private def cost : P → Nat
  | .app f x => 1 + cost f + cost x
  | _ => 1

private def proposal (rules : List Row) : Nat → Row → Equations → Option Certificate
  | 0,_,_ => none
  | _+1,input,[] => choose input rules
  | fuel+1,input,(x,y)::es => do
    if x = y then return .remove (← proposal rules fuel input es)
    match x,y with
    | .var i,t =>
      let size := input.foldl (fun n p => n + cost p) 0
      let total := es.foldl (fun n e => n + cost e.1 + cost e.2) size
      guard (total ≤ 8192 && total * cost t ≤ 131072)
      return .solve (← proposal rules fuel (input.map (act (bind i t))) (applyAll (bind i t) es))
    | _,.var _ => return .orient (← proposal rules fuel input ((y,x)::es))
    | .app f a,.app g b => return .decompose (← proposal rules fuel input ((f,g)::(a,b)::es))
    | _,_ => return .clash

def verified (m : Matrix) (es : Equations) : Bool :=
  match proposal m.rules 512 m.inputs es with
  | none => false
  | some c => check m.rules c m.inputs es

def validate (m : Matrix) : Bool :=
  !m.rules.isEmpty && m.axes.all (fun a => !a.choices.isEmpty) &&
    m.axes.length ≤ 16 && m.axes.foldl (fun n a => n * a.choices.length) 1 ≤ 4096 &&
    (branches m.axes).all (verified m)

theorem all_cases {m : Matrix} (ok : validate m = true) {eqs s}
    (chosen : Selection m.axes eqs) (sat : Satisfies s eqs) :
    ∃ row ∈ m.rules, ∃ t, row.map (act t) = m.inputs.map (act s) := by
  have proof := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 eqs (branches_iff.mpr chosen)
  unfold verified at proof
  split at proof
  · contradiction
  · exact sound proof sat

-- Matching both ways identifies a complete diagram up to renaming
-- local variables. Each direction must use a single substitution for
-- every column, including repeated occurrences and final results.
def matchesRow (schema actual : Row) :=
  validate ⟨schema,[],[actual]⟩ && validate ⟨actual,[],[schema]⟩

theorem instanceOf {schema actual} (h : matchesRow schema actual = true) (s : Sub) :
    ∃ u, actual.map (act u) = schema.map (act s) := by
  obtain ⟨row,mem,u,eq⟩ := all_cases (s:=s) (Bool.and_eq_true_iff.mp h).1 .nil (by simp [Satisfies])
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨u,eq⟩

-- The prefix of each output problem is a list of parameters already
-- known by the caller. The pattern must accept the returned value
-- without changing any of these parameters.
theorem output_coverage {m : Matrix} (known : List Nat) (answer required : P)
    (shape : m.inputs = known.map P.var ++ [answer])
    (rule : m.rules = [known.map P.var ++ [required]])
    (ok : validate m = true) {eqs s}
    (chosen : Selection m.axes eqs) (sat : Satisfies s eqs) :
    ∃ t, (∀ i ∈ known, t i = s i) ∧ act t required = act s answer := by
  obtain ⟨row,inRules,t,eq⟩ := all_cases ok chosen sat
  rw [rule,List.mem_singleton] at inRules
  subst row
  rw [shape,List.map_append,List.map_append,List.map_map,List.map_map] at eq
  refine ⟨t,?_⟩
  clear shape rule
  induction known with
  | nil => simpa using eq
  | cons i is ih =>
    simp only [List.map_cons,List.cons_append,List.cons.injEq,Function.comp_apply,act] at eq
    obtain ⟨rest,last⟩ := ih (by simpa only [Function.comp_def,act] using eq.2)
    exact ⟨List.forall_mem_cons.mpr ⟨eq.1,rest⟩,last⟩

#print axioms instanceOf
#print axioms output_coverage
#print axioms branches_iff
#print axioms all_cases
end No.Coverage
