import ScheduleBlock
import ScheduleSource

/- Open payloads of a first-order schedule. Fit complete blocks
   to the context before inspecting an object. Ambient slots use de
   Bruijn order; declaration and clause slots retain their own levels. -/
namespace No.Coverage.Schedule.Data.Live

-- This checker requires just a typed table, with one explicit input.
-- It makes no appeal to ground coverage of an arbitrary local object.
def eligible (d : Checked) : Bool :=
  match d.group.members with
  | [p] =>
    !p.world.isEmpty && p.world.all (supported d) &&
    (d.family p.family).params.length == 1 &&
    matchesInputs d.sig (d.family p.family).params p.toPlan &&
    clauses d.sig d.family d.bindings d.group
  | _ => false

-- The observation retains the label, erased prefix length, field grades
-- and the actual domain addresses in the frozen declaration graph.
def fieldTag (q : Kernel.Grade) (slot : Nat) :=
  let grade := match q with
    | .zero => "0" | .one => "1" | .many => "many"
  grade ++ " " ++ toString slot

private def blockLine (g : Source.Rows) (d : Checked) (b : Schema) : Option String := do
  let terms ← b.telescope.mapM fun t => do
    return fieldTag t.grade (← Source.patternAt g d.names t.level t.domain)
  return String.intercalate " " ("block" :: b.name :: toString b.parameters :: terms)

def worldRows (g : Source.Rows) (d : Checked) :=
  (d.group.members.flatMap (·.world)).mapM (blockLine g d)

theorem block_slot {g d headers p b} (read : worldRows g d = some headers)
    (member : p ∈ d.group.members) (localBlock : b ∈ p.world)
    {i : Nat} {t} (pos : b.telescope[i]? = some t) :
    ∃ j : Nat, ∃ terms : List String, ∃ slot,
      headers[j]? = some (String.intercalate " " ("block" :: b.name :: toString b.parameters :: terms)) ∧
      terms[i]? = some (fieldTag t.grade slot) ∧ Source.Pattern g d.names i t.domain slot := by
  have here : b ∈ d.group.members.flatMap (·.world) := List.mem_flatMap.mpr ⟨p,member,localBlock⟩
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp here
  obtain ⟨line,lineAt,header⟩ := EventText.mapped_slot read hit
  unfold blockLine at lineAt
  obtain ⟨terms,entries,done⟩ := Option.bind_eq_some_iff.mp lineAt
  cases done
  obtain ⟨text,resolve,textAt⟩ := EventText.mapped_slot entries pos
  simp [Option.bind_eq_some_iff,b.levels i t pos] at resolve
  obtain ⟨slot,found,rfl⟩ := resolve
  exact ⟨j,terms,slot,header,textAt,Source.pattern_ok found⟩

def check (metadata headers : List String) (frozen plan : String) : Option Checked := do
  let d ← declarationsAt plan
  let g ← EventText.tableBody "NO-LF-1" frozen 1048576
  guard (Source.link metadata g d && eligible d && worldRows g d == some headers && balancedGroup d)
  return d

def typed (d : Checked) (ctx : Context) (f : String) (x y : P) :=
  argumentsAt d.sig (env ctx) (d.family f).params [x] &&
    has d.sig (env ctx) y (act (assignment [x]) (d.family f).result)

-- Input and answer are used as standalone live objects. The occurrence
-- of either in a relation type alone incurs no such read.
def execute (d : Checked) (ctx : Context) (bits : Usage.Env) (x : P) :=
  let gs := ctx.map Prod.fst
  Levels.exec gs (trace d.sig x) (Levels.live (Levels.keys gs) bits)

-- A prefix of length i reads the ith binder of the constructor itself.
-- The graph includes implicit binders, so visibility cannot move
-- an argument to a neighboring grade.
theorem declared_grade {metadata g d} (aligned : Source.Aligned metadata g d)
    {k t} (entry : d.sig.lookup k = some t) {xs : Row} {p}
    (field : t.params[xs.length]? = some p) :
    grade d.sig (xs.foldl P.app (.symbol k)) = some p.grade ∧
      ∃ label, d.names[k/2]? = some label ∧
        Source.Found g d.names label (t.params.map Source.parameter) (.pattern t.result) ∧
        Source.At g d.names xs.length (Source.parameter p) := by
  have member : (k,t) ∈ d.sig := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp entry
    simp [eq]
  obtain ⟨label,name,declared⟩ := aligned.signature.constructors _ _ member
  have even := (d.labels k t entry).1
  have scope {f : P} (args : Row) :
      head (args.foldl P.app f) = head f ∧ arity (args.foldl P.app f) = arity f + args.length := by
    induction args generalizing f with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨h,n⟩ := ih (f:=.app f x)
      exact ⟨h,by rw [List.foldl_cons,n,arity,List.length_cons]; omega⟩
  constructor
  · obtain ⟨key,len⟩ := scope (f:=.symbol k) xs
    simp [grade,key,len,head,even,arity,entry,field]
  · refine ⟨label,by simpa [Source.labelAt,even,guard] using name,declared,?_⟩
    obtain ⟨_,_,_,_,_,body⟩ := declared
    simpa using body.slot (i:=xs.length) (b:=Source.parameter p) (by simp [field])

theorem linked {metadata headers frozen plan d} (built : check metadata headers frozen plan = some d)
    {ctx p parameters policy x y proof} {bits : Usage.Env} (member : p ∈ d.group.members)
    (world : admits d ctx p) (size : bits.length ≤ (Levels.keys (ctx.map Prod.fst)).length)
    (instanceOK : typed d ctx p.family x y)
    (derivation : Fold.Execution d.group parameters policy p.family [x] y proof) :
    (∃ g, EventText.tableBody "NO-LF-1" frozen 1048576 = some g ∧
      Source.Aligned metadata g d ∧ worldRows g d = some headers) ∧
    p.world.all (supported d) ∧ Worlds.Extends (blocks d ctx p.world) 0 ctx.length ∧
    argumentsAt d.sig (env ctx) (d.family p.family).params [x] ∧
    has d.sig (env ctx) y (act (assignment [x]) (d.family p.family).result) ∧
    execute d ctx bits x = execute d ctx bits y := by
  simp [check,guard,Option.bind_eq_some_iff] at built
  obtain ⟨d,_,g,read,⟨active,table,auth,balanced⟩,rfl⟩ := built
  have schemas : p.world.all (supported d) := by
    unfold eligible at table
    split at table
    case h_2 => cases table
    next q same =>
      rw [same,List.mem_singleton] at member
      subst p
      simp only [Bool.and_eq_true] at table
      exact table.1.1.1.2
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp instanceOK
  exact ⟨⟨g,read,Source.aligned active,auth⟩,schemas,(admits_iff ..).mp world,l,r,
    transport balanced derivation _ _ size⟩

#print axioms admits_iff
#print axioms block_slot
#print axioms declared_grade
#print axioms linked
end No.Coverage.Schedule.Data.Live
