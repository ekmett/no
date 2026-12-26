import Source
import NaturalBody
import PlanText
import SignedQuery

/- Reconstruct wire annotations from the exported plan. The checker
   subsequently compares all syntax, addresses and gate coverage.
   This reader handles one transparent scalar family and one query. -/
namespace No.SourceText
open No.Scalar No.Index No.FindText No.LFSyntax

private def header : List String → Option (Nat × List String)
  | "nat" :: "->" :: rest => do
    let (n,tail) ← header rest
    return (n+1,tail)
  | "type" :: rest => some (0,rest)
  | _ => none

private def inputs (words : List String) : Option (List Ix × Record.Slots) := do
  let mut args : Array Ix := #[]
  let mut slots : Array (Option Nat) := #[]
  let mut names : List (String × Nat) := []
  for word in words do
    if word == "_" then
      args := args.push (.var slots.size)
      slots := slots.push none
    else if variableName word then
      match names.lookup word with
      | some i => args := args.push (.var i)
      | none =>
        names := (word, slots.size) :: names
        args := args.push (.var slots.size)
        slots := slots.push none
    else
      let n ← word.toNat?
      if !slots.contains (some n) then slots := slots.push (some n)
      args := args.push (.lit n)
  return (args.toList,slots.toList)

open SignedText (Calc)

-- Source ordinals are allocated in lexical order. Physical slots are
-- assigned in definition order and include intermediate results.
abbrev Positions := Std.HashMap Nat Nat

def natural (slots : Positions) : Calc → Option Ix
  | .var i => return .var (← slots[i]?)
  | .lit (.ofNat n) true => some (.lit n)
  | .bin .add false x y => return .add (← natural slots x) (← natural slots y)
  | .bin .mul false x y => return .mul (← natural slots x) (← natural slots y)
  | _ => none

def allocate (ports : List SignedText.QueryRows.Ref)
    (rows : List SignedText.QueryRows.Binding) : Positions × Record.Slots := Id.run do
  -- Graph.goal visits a definition's left port, fresh output and right
  -- port in that order, then the final call visits any direct inputs.
  let refs := rows.flatMap (fun b => [b.left,SignedText.QueryRows.ref b.out,b.right]) ++ ports
  let mut seen : Positions := {}
  let mut slots := #[]
  for r in refs do
    unless seen.contains r.index do
      seen := seen.insert r.index slots.size
      slots := slots.push r.text.toNat?
  return (seen,slots.toList)

def computed (arity : Nat) (words : List String) :
    Option (List Ix × Record.Slots × List Nat) := do
  let (fields,n) ← Calc.fields ⟨"",Array.replicate arity true,#[],words⟩
  let (ports,rows,_) := SignedText.QueryRows.layout n fields
  let (seen,slots) := allocate ports rows
  let args ← fields.toList.mapM (natural seen)
  let hidden ← (SignedText.QueryRows.resolve n rows).mapM fun i => seen[i]?
  return (args,slots,hidden)

private theorem natural_ok {slots : Positions} {t : Calc} {u : Ix}
    (hit : natural slots t = some u) : ∃ ids, t.require true = some ids := by
  induction t generalizing u with
  | var i => exact ⟨[i],rfl⟩
  | lit z kind =>
    cases z <;> cases kind <;> simp [natural,Calc.require] at hit ⊢
  | widen => contradiction
  | bin op force x y l r =>
    cases force <;> cases op <;> simp [natural,Option.bind_eq_some_iff] at hit
    all_goals
      obtain ⟨a,ha,b,hb,_⟩ := hit
      obtain ⟨_,sx⟩ := l ha
      obtain ⟨_,sy⟩ := r hb
      simp [Calc.require,sx,sy,guard]

-- The hidden suffix lists every variable used under an arithmetic
-- operation exactly once, in lexical order. A direct occurrence of
-- that same variable shares its address with the hidden occurrence.
theorem computed_order {arity words args slots hidden}
    (ok : computed arity words = some (args,slots,hidden)) :
    args.length = arity ∧ ∃ fields n,
      Calc.fields ⟨"",Array.replicate arity true,#[],words⟩ = some (fields,n) ∧
      let (ports,rows,_) := SignedText.QueryRows.layout n fields
      let (seen,prefixSlots) := allocate ports rows
      prefixSlots = slots ∧ fields.toList.mapM (natural seen) = some args ∧
      ((List.range n).filter (fields.toList.flatMap Calc.computedVars).contains).mapM
        (fun i => seen[i]?) = some hidden := by
  simp [computed,Option.bind_eq_some_iff] at ok
  obtain ⟨fields,n,src,params,translated,posts,route,rfl,rfl,rfl⟩ := ok
  have visit {seen : Positions} {ts : List Calc} {xs}
      (h : ts.mapM (natural seen) = some xs) :
      xs.length = ts.length ∧ ∀ t ∈ ts, ∃ ids, t.require true = some ids := by
    induction ts generalizing xs with
    | nil => simp at h; simp [← h]
    | cons t ts ih =>
      simp [Option.bind_eq_some_iff] at h
      obtain ⟨x,hx,ys,hy,rfl⟩ := h
      exact ⟨by simp [(ih hy).1],List.forall_mem_cons.mpr ⟨natural_ok hx,(ih hy).2⟩⟩
  obtain ⟨len,good⟩ := visit translated
  have support : ∀ t ∈ fields, t.supported n := by
    intro t mem
    refine ⟨⟨true,good t (by simpa using mem)⟩,?_⟩
    have bound := Calc.fields_bound src t mem
    intro i used
    apply bound
    unfold Calc.computedVars at used
    split at used
    · exact used
    · contradiction
  refine ⟨by simpa [SignedText.Application.fields_size src] using len,fields,n,src,rfl,translated,?_⟩
  rwa [← SignedText.QueryRows.resolve_eq n fields support]

def parse (src : String) : Option (String × Source.Query × Record.Slots × List Nat) := do
  let name :: ":" :: hs := LocalLayout.tokens src | failure
  guard (constantName name)
  let (arity, rest) ← header hs
  guard (0 < arity)
  let (vars,body) ← familyBody name arity rest
  let (ty,goal) ← if body.contains "let" || body.contains "where" then do
    guard (src.utf8ByteSize ≤ 262144)
    let parts ← LocalLayout.body body
    let lhs := match rest with
      | ";" :: _ :: first :: _ => first != "="
      | _ => false
    pure (← NaturalBody.read vars lhs parts,parts.goal)
  else do
    let (value,";"::goal) ← formula (positions vars) (body.length*3+4) body | failure
    pure (value,goal)
  let "%query" :: relation :: args := goal | failure
  guard (relation ≠ "all" ∧ name = relation)
  if args.contains "(" then
    let (params,slots,hidden) ← computed arity args
    return (name,⟨ty,params⟩,slots,hidden)
  guard (args.length = arity+1 ∧ args.getLast? = some ";")
  let (params,slots) ← inputs (args.take arity)
  return (name,⟨ty,params⟩,slots,[])

-- Same ordered arguments, slots and proposition in each spelling.
#guard Id.run do
  let head := "triple : nat -> nat -> nat -> type"
  let body := "
  not (lt a 1) & not (lt 24 a) &
  not (lt b 1) & not (lt 24 b) &
  lt a b & not (ne (add (mul a a) (mul b b)) (mul c c))
%query triple _ _ 25"
  let view := fun sep => parse (head ++ sep ++ body)
  let some (name,q,slots,hidden) := view " = a b c =>" | return false
  return ["\n# aligned equation\ntriple a b c =", "\ntriple = a b c =>"].all fun sep =>
    match view sep with
    | some (n,r,ss,hs) => n == name && decide (r.body = q.body) && r.args == q.args &&
        ss == slots && hs == hidden
    | none => false

#guard (parse "p : nat -> type\n%query p 1").isNone
#guard ["q x =", "p =", "p x y =", "p : nat -> type", "other : type\np x =",
        "p x = let y = y in", "p x = lt x 1 where\n  y ="].all fun line =>
  (parse ("p : nat -> type\n" ++ line ++ " lt x 2\n%query p 1")).isNone

-- A forward reference captures the outer x, even though the helper
-- takes its own x. The two declarations in the let are mutually visible.
#guard Id.run do
  let read := fun body => parse ("p : nat -> nat -> type\np x y = " ++ body ++ "\n%query p _ _")
  let some (_,plain,slots,_) := read "lt (add (mul y x) x) 20" | return false
  let some (_,localQuery,other,_) := read "let
    total = f 3 y operand
    operand = x
  in lt total 20
  where
    f : nat -> nat -> nat -> nat
    f x a b = add (mul a b) saved
    saved = x
    unused : nat = 3" | return false
  return decide (plain.body = localQuery.body) && plain.args == localQuery.args && slots == other

-- Unused bindings still undergo expansion and type checking. Where
-- sees the equation head, while let also sees a right-hand lambda.
#guard Id.run do
  let read := fun rhs => parse ("p : nat -> type\n" ++ rhs ++ "\n%query p _")
  return (read "p = x => let y = x in lt y 2").isSome &&
    ["p = x => lt y 2 where y = x",
     "p x = lt x 2 where x = x",
     "p x = lt x 2 where bad = missing",
     "p x = lt x 2 where bad = lt x 1",
     "p x = lt x 2 where\n  a = b\n  b = a",
     "p x = lt x 2 where f : nat -> nat = y => let z = f y in x",
     "p x = lt x 2 where f : nat -> nat = y => add y",
     "p x = lt (add x 1) 2 where add = x",
     "p x = lt x 2 where lt = x",
     "p nat = lt nat 2 where bad : nat = 3",
     "p x = lt x 2 where\n  nat = x\n  bad : nat = 3"].all fun line => (read line).isNone

private def output (p : Record.Plan) (mul : Bool) (a b : Nat) : Option Nat :=
  p.gates.findSome? fun gate =>
    match gate with
    | .add x y z => if !mul && x=a && y=b then some z else none
    | .mul x y z => if mul && x=a && y=b then some z else none
    | _ => none

def annotate (p : Record.Plan) : Ix → Option Expr
  | .var i => some (.arg i)
  | .lit k => do
    let i := p.slots.idxOf (some k)
    guard (i < p.slots.length)
    return .literal i k
  | .add x y => do
    let a ← annotate p x
    let b ← annotate p y
    return .add (← output p false (wire a) (wire b)) a b
  | .mul x y => do
    let a ← annotate p x
    let b ← annotate p y
    return .mul (← output p true (wire a) (wire b)) a b

def resolve (p : Record.Plan) : Index.Ty → Option Formula
  | .lt x y => return .atom .lt (← annotate p x) (← annotate p y)
  | .ne x y => return .atom .ne (← annotate p x) (← annotate p y)
  | .neg (.lt x y) => return .atom .notLT (← annotate p x) (← annotate p y)
  | .neg (.ne x y) => return .atom .notNE (← annotate p x) (← annotate p y)
  | .both a b => return .both (← resolve p a) (← resolve p b)
  | _ => none

structure Problem where
  name : String
  query : Source.Query
  plan : Record.Plan
  formula : Formula
  inputs : List Nat
  hidden : List Nat

def problemWith (src planText : String) (values : List Nat) : Option Problem := do
  let (name,q,slots,hidden) ← parse src
  let plan ← TextRecord.decodePlan planText
  guard (plan.slots.take slots.length = slots)
  -- Substituting into the family can erase an unused parameter. Its
  -- calculation must still be backed by actual gates in this plan.
  guard (q.args.all fun a => (annotate plan a).isSome)
  let p ← resolve plan (Source.target q)
  return ⟨name,q,plan,p,values,hidden⟩

theorem problemWith_inputs {src planText values d}
    (ok : problemWith src planText values = some d) : d.inputs = values := by
  simp [problemWith,Option.bind_eq_some_iff] at ok
  grind

theorem problemWith_replace {src planText values d}
    (ok : problemWith src planText values = some d) (xs : List Nat) :
    problemWith src planText xs = some {d with inputs := xs} := by
  simp [problemWith,guard,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨name,q,slots,hidden,read,plan,decoded,pre,owned,p,linked,rfl⟩ := ok
  exact ⟨name,q,slots,hidden,read,plan,decoded,pre,owned,p,linked,by simp⟩

def problem (src planText record : String) : Option Problem := do
  let [line] := TextRecord.lines record | failure
  problemWith src planText (← TextRecord.decodeValues line)

def readback (d : Problem) (values : List Nat) : Option (List Nat × List Nat) := do
  let answer ← Source.certify d.query d.plan d.formula values
  let cells ← Record.prepare d.plan values
  return (answer.val,d.hidden.map (Record.values cells))

def render (name : String) (answer hidden : List Nat) : String :=
  let claim := "%check decide : (" ++ String.intercalate " " (name::answer.map toString) ++ ")"
  if hidden.isEmpty then claim
  else claim ++ "\n%inputs " ++ String.intercalate " " (hidden.map toString)

def validate (src planText record : String) : Option String := do
  let d ← problem src planText record
  let (answer,hidden) ← readback d d.inputs
  return render d.name answer hidden

-- A candidate supplies the entire answer in source order. Run the definitions
-- of the annotated formula in dependency order, even for a rescheduled plan.
-- A shared slot may be visited more than once but must have a single value.
private def assign (cells : Array (Option Nat)) (limit i n : Nat) :
    Option (Array (Option Nat)) := do
  guard (n < limit)
  if h : i < cells.size then
    if let some old := cells[i] then guard (old = n)
    return cells.set i (some n)
  else failure

private def propose (d : Problem) (shown privateInputs : List Nat) : Option (List Nat) := do
  let limit := 2 ^ d.plan.width
  let mut cells := d.plan.slots.toArray
  for arg in d.query.args, n in shown do
    if let .var i := arg then cells ← assign cells limit i n
  for i in d.hidden, n in privateInputs do
    cells ← assign cells limit i n
  for g in Scalar.gates d.formula do
    match g with
    | .add x y z | .mul x y z =>
      let some a ← cells[x]? | failure
      let some b ← cells[y]? | failure
      let n := match g with | .add .. => a + b | _ => a * b
      cells ← assign cells limit z n
    | _ => pure ()
  let mut values := #[]
  for slot in d.plan.slots, cell in cells do
    if slot.isNone then values := values.push (← cell)
  return values.toList

def reconstruct (d : Problem) (shown privateInputs : List Nat) : Option (List Nat) := do
  let values ← propose d shown privateInputs
  guard (readback d values = some (shown,privateInputs))
  return values

theorem reconstructed {d shown privateInputs values}
    (ok : reconstruct d shown privateInputs = some values) :
    readback d values = some (shown,privateInputs) := by
  simp [reconstruct,Option.bind_eq_some_iff,guard] at ok
  grind

-- Reconstruction is untrusted. Check the resulting record and compare the
-- certified answer, including public arguments, with what was supplied.
def relationValues (src planText answer : String) : Option (List Nat) := do
  let d ← problem src planText answer
  reconstruct d (d.inputs.take d.query.args.length) (d.inputs.drop d.query.args.length)

theorem readback_ok {d values answer hidden}
    (ok : readback d values = some (answer,hidden)) :
    Source.certified d.query d.plan d.formula = true ∧ Record.check d.plan values = true ∧
      (∃ cells, Record.prepare d.plan values = some cells ∧
        Source.answer d.query cells = answer ∧ d.hidden.map (Record.values cells) = hidden) ∧
      ∀ v R, Index.holds v R (Record.values answer) d.query.body := by
  simp [readback,Option.bind_eq_some_iff] at ok
  obtain ⟨_,h,cells,ready,rfl,rfl⟩ := ok
  obtain ⟨truth,checked⟩ := Option.unattach_eq_some_iff.mp h
  obtain ⟨well,valid⟩ := (Source.certificate_exists d.query d.plan d.formula values).mp
    (by simp [checked])
  refine ⟨well,valid,⟨cells,ready,?_,rfl⟩,truth⟩
  simp [Source.certify,well,valid] at checked
  split at checked <;> simp_all

theorem relationValues_ok {src planText answer values}
    (ok : relationValues src planText answer = some values) :
    ∃ d, problem src planText answer = some d ∧
      Source.certified d.query d.plan d.formula = true ∧ Record.check d.plan values = true ∧
      (∃ cells, Record.prepare d.plan values = some cells ∧
        Source.answer d.query cells = d.inputs.take d.query.args.length ∧
        d.hidden.map (Record.values cells) = d.inputs.drop d.query.args.length) ∧
      ∀ v R, Index.holds v R (Record.values (d.inputs.take d.query.args.length)) d.query.body := by
  obtain ⟨d,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨d,parsed,readback_ok (reconstructed ok)⟩

#print axioms computed_order
#print axioms readback_ok
#print axioms relationValues_ok
end No.SourceText
