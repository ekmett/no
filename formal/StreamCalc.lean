import ApplicationCalc
import Grouped

/- Table-backed evaluation. Group all visible observations before
   stepping through the shared definitions. The first failed observation
   stops its group and leaves the failed output unpublished. -/
namespace No.SharedCalc.Stream
open SignedText QueryRows

abbrev Use := Ref × Nat
abbrev Groups := Std.HashMap Nat (List Use)
abbrev Registers := Std.HashMap Nat Scalar

def group (rows : List Binding) (fields : List Ref) : Groups :=
  let outputs := Std.HashSet.ofList (rows.map Binding.out)
  (fields.zipIdx.filter fun p => outputs.contains p.1.input).groupByKey fun p => p.1.input

def uses (g : Groups) (out : Nat) := g[out]?.getD []

-- Filtering the original zip preserves every repeated position and
-- their order. An internal result with no exposed uses reads [].
theorem lookup {rows : List Binding} {b} (mem : b ∈ rows) (fields) :
    uses (group rows fields) b.out =
      fields.zipIdx.filter (fun p => p.1.input == b.out) := by
  rw [uses,group,No.Grouped.lookup,List.filter_filter]
  apply List.filter_congr
  intro p _
  by_cases hit : p.1.input = b.out
  · have output : b.out ∈ rows.map Binding.out := List.mem_map_of_mem mem
    simp [hit,output]
  · simp [hit]

private def literals (xs : List (Scalar × Nat)) :=
  xs.foldr (fun p m => m.insert p.2 p.1) (∅ : Registers)

private theorem literal_at (xs : List (Scalar × Nat)) (i : Nat) :
    (literals xs)[i]? = (xs.find? (fun e => e.2 == i)).map Prod.fst := by
  induction xs with
  | nil => simp [literals]
  | cons x xs ih =>
    change ((literals xs).insert x.2 x.1)[i]? = _
    rw [Std.HashMap.getElem?_insert,List.find?_cons,ih]
    cases x.2 == i <;> rfl

def install (source : Nat → Scalar) (m : Registers) (xs : List Nat) :=
  xs.foldl (fun t i => t.insert i (source i)) m

private theorem installed (source : Nat → Scalar) (m : Registers) (xs : List Nat) (i : Nat) :
    (install source m xs)[i]? = if i ∈ xs then some (source i) else m[i]? := by
  induction xs generalizing m with
  | nil => simp [install]
  | cons j xs ih =>
    rw [install,List.foldl_cons,← install,ih,Std.HashMap.getElem?_insert]
    by_cases eq : i = j
    · simp [eq]
    · simp [eq,Ne.symm eq]

-- Load just the resolved original operands and the literal addresses.
-- The specification allows a value at every unused source coordinate.
def seed (ids : List Nat) (source : Nat → Scalar) (s : Builder) :=
  install source (literals s.literals.toList) ids

private def Agrees (rows : List Binding) (m : Registers) (model : Memory) :=
  ∀ b ∈ rows, ∀ i, i = b.left.input ∨ i = b.right.input → m[i]? = model i

private theorem seeded (count : Nat) (source : Nat → Scalar) (xs : Array Calc)
    (ok : ∀ x ∈ xs, x.supported count) :
    let s := (xs.toList.foldl field ([],{next:=count})).2
    Agrees s.bindings.reverse (seed (resolve count s.bindings.reverse) source s) (load count source s) := by
  intro s b mem i operand
  rw [seed,installed,literal_at,load]
  by_cases low : i < count
  · have hit : i ∈ resolve count s.bindings.reverse :=
      (resolve_input _ _ ok low).1.mpr ⟨b,mem,operand.imp Eq.symm Eq.symm⟩
    simp [hit,low]
  · have skip : i ∉ resolve count s.bindings.reverse := by simp [resolve,low]
    simp [skip,low]

inductive Failure where
  | left (input : Nat)
  | right (input : Nat)
  | operation
  | result (field : Nat)
  deriving DecidableEq, Repr

def reject (check : Check) (value : Scalar) (p : Use) :=
  !(coerce p.1.wrapped.isSome (some value)).any (check p.2)

def missing (b : Binding) (x y : Option Scalar) : Failure :=
  if x.isNone then .left b.left.input
  else if y.isNone then .right b.right.input
  else .operation

def observe (g : Groups) (check : Check) (b : Binding)
    (x y result : Option Scalar) : Except Failure Scalar :=
  match result with
  | none => .error (missing b x y)
  | some value =>
    match (uses g b.out).find? (reject check value) with
    | some p => .error (.result p.2)
    | none => .ok value

def inspect (g : Groups) (check : Check) (m : Memory) (b : Binding) : Except Failure Scalar :=
  let x := read m b.left
  let y := read m b.right
  observe g check b x y (calculate b.name x y)

-- Earlier checks for the same result all passed. A later bad use
-- cannot shadow this one or cause the same definition to run twice.
theorem mismatch (g check m b i) :
    inspect g check m b = .error (.result i) ↔
      ∃ value prior r later, calculate b.name (read m b.left) (read m b.right) = some value ∧
        uses g b.out = prior ++ (r,i)::later ∧
        (∀ u ∈ prior, reject check value u = false) ∧ reject check value (r,i) = true := by
  constructor
  · intro failed
    unfold inspect observe at failed
    dsimp only at failed
    split at failed
    · unfold missing at failed
      split at failed
      · cases failed
      · split at failed <;> cases failed
    · next value found =>
      split at failed
      · next p bad =>
        cases failed
        obtain ⟨hit,xs,ys,eq,all⟩ := List.find?_eq_some_iff_append.mp bad
        exact ⟨value,xs,p.1,ys,found,eq,by simpa using all,hit⟩
      · contradiction
  · rintro ⟨value,xs,r,ys,found,eq,all,hit⟩
    have bad : (uses g b.out).find? (reject check value) = some (r,i) :=
      List.find?_eq_some_iff_append.mpr ⟨hit,xs,ys,eq,by simpa using all⟩
    simp [inspect,observe,found,bad]

structure Report where
  memory : Registers
  failure : Option (Nat × Failure)

def scan (g : Groups) (check : Check) : List Binding → Registers → Report
  | [],m => ⟨m,none⟩
  | b::bs,m =>
    match inspect g check (fun i => m[i]?) b with
    | .error why => ⟨m,some (b.out,why)⟩
    | .ok value => scan g check bs (m.insert b.out value)

theorem append {g check xs start m} (ok : scan g check xs start = ⟨m,none⟩) (ys) :
    scan g check (xs ++ ys) start = scan g check ys m := by
  induction xs generalizing start with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [scan] at ok
    split at ok
    · cases ok
    · next v read =>
      rw [List.cons_append,scan,read]
      exact ih ok

-- On failure the retained table is exactly the result of the strict
-- prefix. Every extension beginning at this row fails in the same way.
theorem stopped (g check rows start out i reason) :
    scan g check rows start = ⟨out,some (i,reason)⟩ ↔
      ∃ earlier b later, rows = earlier ++ b::later ∧ b.out = i ∧
        scan g check earlier start = ⟨out,none⟩ ∧
        inspect g check (fun j => out[j]?) b = .error reason := by
  constructor
  · intro bad
    induction rows generalizing start with
    | nil => cases bad
    | cons b bs ih =>
      rw [scan] at bad
      split at bad
      · next why hit =>
        cases bad
        exact ⟨[],b,bs,rfl,rfl,rfl,hit⟩
      · next value hit =>
        obtain ⟨before,row,after,rfl,slot,prior,failed⟩ := ih _ bad
        exact ⟨b::before,row,after,rfl,slot,by rw [scan,hit]; exact prior,failed⟩
  · rintro ⟨xs,b,ys,rfl,rfl,ok,bad⟩
    rw [append ok,scan,bad]

private theorem no_rejection {g fields} {b : Binding} (correct : uses g b.out =
    List.filter (fun p : Use => p.1.input == b.out) (List.zipIdx fields)) (check v) :
    (uses g b.out).find? (reject check v) = none ↔ demands fields check b.out v = true := by
  rw [correct,List.find?_eq_none,demands,List.all_eq_true]
  constructor
  · rintro good ⟨r,i⟩ mem
    dsimp only
    split
    · next h =>
      have yes := good (r,i) (List.mem_filter.mpr ⟨mem,by simp [h]⟩)
      simpa [reject] using yes
    · rfl
  · rintro all ⟨r,i⟩ hit
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hit
    have atI : r.input = b.out := beq_iff_eq.mp eq
    simpa [reject,atI] using all (r,i) mem

private theorem simulate {g fields check bs m model}
    (groups : ∀ b ∈ bs, uses g b.out = List.filter (fun p : Use => p.1.input == b.out)
      (List.zipIdx fields))
    (ok : Agrees bs m model) :
    (scan g check bs m).failure.isNone =
      (bs.foldlM (step (demands fields check)) model).isSome := by
  induction bs generalizing m model with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨grouped,later⟩ := List.forall_mem_cons.mp groups
    obtain ⟨reads,rest⟩ := List.forall_mem_cons.mp ok
    have left : read (fun i => m[i]?) b.left = read model b.left := by
      rw [read,read,reads _ (.inl rfl)]
    have right : read (fun i => m[i]?) b.right = read model b.right := by
      rw [read,read,reads _ (.inr rfl)]
    rw [scan,inspect,left,right,observe.eq_def,List.foldlM_cons,step]
    cases result : calculate b.name (read model b.left) (read model b.right) with
    | none => rfl
    | some v =>
      have yes := no_rejection (b:=b) grouped check v
      cases miss : (uses g b.out).find? (reject check v) with
      | none =>
        have passes := yes.mp miss
        have same : Agrees bs (m.insert b.out v) (write model b.out (some v)) := by
          intro x member i use
          by_cases eq : i = b.out
          · simp [eq,write]
          · simp [Std.HashMap.getElem?_insert,write,eq,Ne.symm eq,rest x member i use]
        simpa [guard,passes,miss] using ih later same
      | some p =>
        have fails : demands fields check b.out v = false := by
          rw [Bool.eq_false_iff,Ne,← yes,miss]
          simp
        simp [guard,fails,miss,show (failure : Option Unit) = none by rfl]

def execute (n : Nat) (xs : Array Calc) (f : Nat → Bool) (a : Array Int) (check : Check) :=
  let (fields,s) := xs.toList.foldl field ([],{next:=n})
  let groups := group s.bindings.reverse fields.reverse
  scan groups check s.bindings.reverse (seed (resolve n s.bindings.reverse) (inputs f a) s)

theorem execute_eq {n xs} (ok : ∀ x ∈ xs, Calc.supported n x) (f a check) :
    (execute n xs f a check).failure.isNone = walk n xs f a check := by
  unfold execute walk
  dsimp only
  exact simulate (fun _ mem => lookup mem _) (seeded n (inputs f a) xs ok)

private theorem untouched {g check rows start out}
    (done : scan g check rows start = ⟨out,none⟩) (i)
    (earlier : ∀ b ∈ rows, b.out < i) : out[i]? = start[i]? := by
  induction rows generalizing start with
  | nil => cases done; rfl
  | cons b bs ih =>
    obtain ⟨lo,prev⟩ := List.forall_mem_cons.mp earlier
    rw [scan] at done
    split at done
    · cases done
    · rw [ih done prev,Std.HashMap.getElem?_insert,if_neg]
      exact fun eq => Nat.ne_of_lt lo (beq_iff_eq.mp eq)

-- At the first failure even the failing destination is still
-- absent. No later result can be mistaken for an earlier value.
theorem unpublished {n xs f a check i why} (terms : ∀ x ∈ xs, Calc.supported n x)
    (scope : ∀ x ∈ xs, ∀ j ∈ x.variables, j < n)
    (bad : (execute n xs f a check).failure = some (i,why)) :
    ∀ b ∈ (layout n xs).2.1, i ≤ b.out → (execute n xs f a check).memory[b.out]? = none := by
  let t := xs.toList.foldl field ([],{next:=n})
  let rows := t.2.bindings.reverse
  let g := group rows t.1.reverse
  let start := seed (resolve n rows) (inputs f a) t.2
  have failed : scan g check rows start =
      ⟨(execute n xs f a check).memory,some (i,why)⟩ := by rw [← bad]; rfl
  obtain ⟨earlier,row,later,split,slot,done,_⟩ := (stopped ..).mp failed
  have sorted : rows.Pairwise (fun x y => x.out < y.out) := (generated terms scope).1
  rw [split,List.pairwise_append] at sorted
  intro b mem bound
  have lower (prev) (m : prev ∈ earlier) : Binding.out prev < b.out :=
    Nat.lt_of_lt_of_le (sorted.2.2 _ m row List.mem_cons_self) (by rw [slot]; exact bound)
  rw [untouched done _ lower]
  obtain ⟨fresh,empty⟩ := (generated terms scope).2 b mem
  have skip : b.out ∉ resolve n rows := by simp [resolve,Nat.not_lt_of_ge fresh]
  unfold start
  rw [seed,installed,if_neg skip,literal_at]
  simpa only [load,if_neg (Nat.not_lt_of_ge fresh)] using empty (inputs f a)

structure Program where
  groups : Groups
  check : Check
  rows : List Binding
  seed : Registers

-- Compile the source independently of its proposed assignment.
-- The logical and physical initializers share these slot identities.
structure Template where
  groups : Groups
  rows : List Binding
  count : Nat
  names : List Nat
  constants : Registers

def compile (d : Application) : Option Template := do
  let (xs,count) ← Calc.fields d.family
  let (fields,s) := xs.toList.foldl field ([],{next:=count})
  let rows := s.bindings.reverse
  return ⟨group rows fields.reverse,rows,count,resolve count rows,literals s.literals.toList⟩

def Template.source (t : Template) (d : Application) (vs : Array Int) :=
  let (kinds,values) := positioned d t.names t.count vs
  inputs kinds values

def Template.program (t : Template) (d : Application) (vs : Array Int) : Program :=
  ⟨t.groups,demand d vs,t.rows,install (t.source d vs) t.constants t.names⟩

def prepare (d : Application) (vs : Array Int) : Option Program :=
  (compile d).map (·.program d vs)

theorem compiled {source all d} (parsed : Application.parse source all = some d) :
    ∃ t, compile d = some t ∧
      d.args.size = d.arity + t.names.length ∧ t.names.Nodup ∧ ∀ i ∈ t.names, i < t.count := by
  obtain ⟨_,_,xs,count,read,_,_⟩ := Application.parsed parsed
  obtain ⟨terms,size,_⟩ := Application.input_order parsed read
  rw [compile,read]
  refine ⟨_,rfl,size,?_⟩
  let ids := resolve count (layout count xs).2.1
  change ids.Nodup ∧ ∀ i ∈ ids, i < count
  rw [show ids = _ from resolve_eq count xs terms]
  exact ⟨List.nodup_range.filter _,fun i h => List.mem_range.mp (List.mem_filter.mp h).1⟩

def replay (d : Application) (vs : Array Int) : Option Report :=
  (prepare d vs).map fun p => scan p.groups p.check p.rows p.seed

theorem prepared {source all d} (parsed : Application.parse source all = some d) (vs) :
    (prepare d vs).isSome = true := by
  obtain ⟨_,_,xs,count,read,_,_⟩ := Application.parsed parsed
  rw [prepare,compile,read]
  rfl

theorem replay_eq {source all d} (parsed : Application.parse source all = some d) (vs) :
    (replay d vs).any (fun r => r.failure.isNone) = computations d vs := by
  obtain ⟨_,_,xs,count,read,_,_⟩ := Application.parsed parsed
  rw [replay,prepare,compile,computations,read]
  exact execute_eq (Application.input_order parsed read).1 _ _ _

-- The first row computes an internal operand. The second has two
-- observations, of which only the second is stale. The last row is
-- independent and must not be published past the mismatch.
#guard Id.run do
  let x := Calc.var 0
  let y := Calc.var 1
  let sum := Calc.bin .add false x y
  let product := Calc.bin .mul false sum y
  let fields := #[product,product,.bin .sub true x y]
  let (_, [a,b,c],_) := layout 2 fields | return false
  let result := execute 2 fields (fun _ => true) #[2,3] fun i v =>
    if i == 1 then v.1 == 14 else if i == 0 then v.1 == 15 else v.1 == -1
  return result.failure == some (b.out,.result 1) &&
    result.memory[a.out]? == some (5,true) &&
    result.memory[b.out]?.isNone && result.memory[c.out]?.isNone

#print axioms lookup
#print axioms mismatch
#print axioms append
#print axioms stopped
#print axioms unpublished
#print axioms execute_eq
#print axioms prepared
#print axioms replay_eq
end No.SharedCalc.Stream
