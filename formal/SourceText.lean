import Source
import NaturalBody
import PlanText
import SignedQuery
import QueryMarks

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

private def headParams (rest : List String) : Bool :=
  match rest with
  | ";" :: _ :: first :: _ => first != "="
  | _ => false

private def family (src : String) (vars rest body : List String) :
    Option ((Ty × NaturalBody.Names) × List String) := do
  if body.contains "let" || body.contains "where" then
    guard (src.utf8ByteSize ≤ 262144)
    let parts ← LocalLayout.body body
    return (← NaturalBody.readNamed vars (headParams rest) parts,parts.goal)
  let (value,";"::goal) ← formula (positions vars) (body.length*3+4) body | failure
  return ((value,[]),goal)

def parseNamed (src : String) :
    Option (String × Source.Query × Record.Slots × List Nat × List Nat × NaturalBody.Names) := do
  let name :: ":" :: hs := LocalLayout.tokens src | failure
  guard (constantName name)
  let (arity, rest) ← header hs
  guard (0 < arity)
  let (vars,body) ← familyBody name arity rest
  let ((ty,names),goal) ← family src vars rest body
  let "%query" :: relation :: args := goal | failure
  guard (relation ≠ "all" ∧ name = relation)
  let (args,marks) ← QueryMarks.read arity args
  let (params,slots,hidden) ← (if args.contains "(" then computed arity args else do
    guard (args.length = arity+1 ∧ args.getLast? = some ";")
    let (params,slots) ← inputs (args.take arity)
    pure (params,slots,[]))
  guard (params.length = arity)
  return (name,⟨ty,params⟩,slots,hidden,marks,names)

section
variable {src name q slots hidden marks names label x}

-- The two displays have different identities. Argument positions
-- follow the query, and named values follow their where declarations.
theorem named_order (ok : parseNamed src = some (name,q,slots,hidden,marks,names)) :
    ∃ hs rest vars body,
      LocalLayout.tokens src = name :: ":" :: hs ∧
      header hs = some (q.args.length,rest) ∧
      familyBody name q.args.length rest = some (vars,body) ∧
      (((body.contains "let" || body.contains "where") = false ∧ names = []) ∨
       ∃ parts, LocalLayout.body body = some parts ∧
         NaturalBody.readNamed vars (headParams rest) parts = some (q.body,names) ∧
         names.map Prod.fst = (parts.bindings.filter (·.published)).map LocalLayout.Binding.name) := by
  unfold parseNamed at ok
  split at ok <;> try contradiction
  rename_i n hs toks
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨arity,rest⟩,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨vars,body⟩,form,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨⟨ty,ns⟩,goal⟩,fam,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨params,_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,size,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  simp [guard] at size
  subst arity
  refine ⟨hs,rest,vars,body,toks,head,form,?_⟩
  unfold family at fam
  split at fam
  · obtain ⟨_,_,fam⟩ := Option.bind_eq_some_iff.mp fam
    obtain ⟨parts,got,fam⟩ := Option.bind_eq_some_iff.mp fam
    obtain ⟨_,seen,done⟩ := Option.bind_eq_some_iff.mp fam
    have e := congrArg Prod.fst (Option.some.inj done)
    dsimp only at e
    cases e
    exact .inr ⟨parts,got,seen,NaturalBody.order seen⟩
  · rename_i absent
    obtain ⟨_,_,fam⟩ := Option.bind_eq_some_iff.mp fam
    dsimp only at fam
    obtain ⟨_,_,fam⟩ := Option.bind_eq_some_iff.mp fam
    split at fam <;> try contradiction
    have e := congrArg (fun p : (Ty × NaturalBody.Names) × List String => p.1.2) (Option.some.inj fam)
    dsimp only at e
    subst names
    exact .inl ⟨by simpa using absent,rfl⟩

theorem named_binding (ok : parseNamed src = some (name,q,slots,hidden,marks,names))
    (hit : (label,x) ∈ names) :
    x.fits q.args.length ∧
    ∃ vars lhs parts f, NaturalBody.readNamed vars lhs parts = some (q.body,names) ∧
      NaturalBody.Defines vars lhs parts label f ∧ f.arity = 0 ∧ x = f.body ∧
      ∀ ρ, Index.eval ρ (Index.replace (Source.arguments q) x) =
        Index.eval (Index.eval ρ ∘ Source.arguments q) f.body := by
  obtain ⟨_,_,_,_,_,_,form,found⟩ := named_order ok
  rcases found with ⟨_,rfl⟩ | ⟨parts,_,read,_⟩
  · contradiction
  obtain ⟨fit,f,decl,zero,app⟩ := NaturalBody.binding read hit
  have eq := NaturalBody.scalar app
  rw [(familyBody_exact form).1] at fit
  exact ⟨fit,_,_,parts,f,read,decl,zero,eq,fun ρ => by rw [Index.eval_replace,eq]⟩

-- Query specialization may resolve by name once, independently of
-- the order or multiplicity of the binding's use sites.
theorem named_unique {y} (ok : parseNamed src = some (name,q,slots,hidden,marks,names))
    (first : (label,x) ∈ names) (second : (label,y) ∈ names) : x = y := by
  obtain ⟨_,_,_,_,_,_,_,found⟩ := named_order ok
  rcases found with ⟨_,rfl⟩ | ⟨_,_,read,_⟩
  · contradiction
  obtain ⟨_,f,left,_,a⟩ := NaturalBody.binding read first
  obtain ⟨_,g,right,_,b⟩ := NaturalBody.binding read second
  rw [NaturalBody.scalar a,NaturalBody.scalar b,left.unique right]

theorem named_fits (ok : parseNamed src = some (name,q,slots,hidden,marks,names))
    (hit : (label,x) ∈ names) : x.fits q.args.length :=
  (named_binding ok hit).1

end

def parseMarked (src : String) :
    Option (String × Source.Query × Record.Slots × List Nat × List Nat) := do
  let (name,q,slots,hidden,marks,_) ← parseNamed src
  return (name,q,slots,hidden,marks)

def named (src : String) : Option NaturalBody.Names := do
  let (_,_,_,_,_,names) ← parseNamed src
  return names

-- Exact replay receives a complete assignment. Statement readers must
-- check both positional and local declarations with namedProblemWith.
def parse (src : String) : Option (String × Source.Query × Record.Slots × List Nat) := do
  let (name,q,slots,hidden,_) ← parseMarked src
  return (name,q,slots,hidden)

theorem parse_iff {src name q slots hidden} :
    parse src = some (name,q,slots,hidden) ↔
      ∃ marks, parseMarked src = some (name,q,slots,hidden,marks) := by
  simp [parse,Option.bind_eq_some_iff]
  grind

theorem parseNamed_iff {src name q slots hidden} :
    parse src = some (name,q,slots,hidden) ↔
      ∃ marks names, parseNamed src = some (name,q,slots,hidden,marks,names) := by
  rw [parse_iff]
  simp [parseMarked,Option.bind_eq_some_iff]
  grind

-- Grouping, aliasing and physical addresses are independent of marks.
#guard Id.run do
  let read := fun suffix => parseMarked
    ("p : nat -> nat -> nat -> type\np a b c = lt a c & lt b c\n%query p " ++ suffix)
  let some (_,q,s,h,[]) := read "X (X*X) X" | return false
  let some (_,q',s',h',[0,1]) := read "public X public (X*X) X" | return false
  return q.args == q'.args && s == s' && h == h' && h == [0] &&
    ["public public X Y Z","X (Y*public Z) X","(public X) Y Z",
      "X Y Z public","X Y public","public {X} Y Z"].all (fun bad => (read bad).isNone)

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

@[simp] private def finishProblem (name : String) (q : Source.Query) (slots : Record.Slots)
    (hidden : List Nat) (planText : String) (values : List Nat) : Option Problem := do
  let plan ← TextRecord.decodePlan planText
  guard (plan.slots.take slots.length = slots)
  -- Substituting into the family can erase an unused parameter. Its
  -- calculation must still be backed by actual gates in this plan.
  guard (q.args.all fun a => (annotate plan a).isSome)
  let p ← resolve plan (Source.target q)
  return ⟨name,q,plan,p,values,hidden⟩

def problemWith (src planText : String) (values : List Nat) : Option Problem := do
  let (name,q,slots,hidden) ← parse src
  finishProblem name q slots hidden planText values

def markedProblemWith (src planText : String) (values : List Nat) :
    Option (Problem × List Nat) := do
  let (name,q,slots,hidden,marks) ← parseMarked src
  return (← finishProblem name q slots hidden planText values,marks)

theorem markedProblemWith_iff {src planText values d marks} :
    markedProblemWith src planText values = some (d,marks) ↔
      problemWith src planText values = some d ∧
      ∃ slots, parseMarked src = some (d.name,d.query,slots,d.hidden,marks) := by
  constructor
  · intro got
    obtain ⟨⟨n,q,ss,hs,ms⟩,read,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨v,ok,got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    refine ⟨?_,ss,?_⟩
    · rw [problemWith,parse_iff.mpr ⟨_,read⟩]
      exact ok
    · simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
      exact read
  · rintro ⟨got,ss,read⟩
    rw [problemWith,parse_iff.mpr ⟨_,read⟩] at got
    rw [markedProblemWith,read]
    exact Option.bind_eq_some_iff.mpr ⟨_,rfl,Option.bind_eq_some_iff.mpr ⟨_,got,rfl⟩⟩

def namedProblemWith (src planText : String) (values : List Nat) :
    Option (Problem × List Nat × NaturalBody.Names) := do
  let (name,q,slots,hidden,marks,names) ← parseNamed src
  return (← finishProblem name q slots hidden planText values,marks,names)

theorem namedProblemWith_iff {src planText values d marks names} :
    namedProblemWith src planText values = some (d,marks,names) ↔
      markedProblemWith src planText values = some (d,marks) ∧ named src = some names := by
  simp only [namedProblemWith,markedProblemWith,parseMarked,named]
  cases parseNamed src with
  | none => simp
  | some tuple =>
    obtain ⟨n,q,ss,hs,ms,ns⟩ := tuple
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases finishProblem n q ss hs planText values <;> simp [and_assoc]

theorem namedProblemWith_parse {src planText values d marks names} :
    namedProblemWith src planText values = some (d,marks,names) ↔
      problemWith src planText values = some d ∧
      ∃ slots, parseNamed src = some (d.name,d.query,slots,d.hidden,marks,names) := by
  rw [namedProblemWith_iff,markedProblemWith_iff]
  simp only [parseMarked,named]
  cases parseNamed src with
  | none => simp
  | some tuple =>
    obtain ⟨n,q,ss,hs,ms,ns⟩ := tuple
    simp
    grind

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

-- A private let may hide the visible spelling. The declaration keeps
-- its own definition, including forward helper references. Neither
-- repeated calls nor the shadowing parameter add another named slot.
#guard Id.run do
  let src := "p : nat -> nat -> type
p x y = let square = y in lt square total
  where
    public total = add square square
    public square : nat
    square = sq saved
    sq : nat -> nat
    sq square = mul square square
    saved = x
%query p (Y + 1) public Z"
  let some (_,q,_,_,marks,names) := parseNamed src | return false
  let sq := Ix.mul (.var 0) (.var 0)
  let sum := Ix.add sq sq
  return marks == [1] && names == [("total",sum),("square",sq)] &&
    decide (q.body = Ty.lt (.var 1) sum) &&
    Index.eval (fun _ => 2) (Index.replace (Source.arguments q) sq) == 9

#guard Id.run do
  let read := fun body => named ("p : nat -> type\np x = " ++ body ++ "\n%query p X")
  return (named "p : nat -> type\np = x => lt x 5 where public x = 2\n%query p X").isNone &&
    read "lt x 5 where public = x" == some [] &&
    read "lt x 5 where public result : nat = mul x x" ==
      some [("result",Ix.mul (.var 0) (.var 0))] &&
    ["lt x 5 where public x = 2",
     "lt x 5 where public y : nat -> nat = z => z",
     "lt x 5\n  where\n    public y : nat\n    public y = x",
     "lt x 5\n  where\n    public y = x\n    y = x",
     "lt x 5 where public y = y",
     "lt x 5 where public y = bad",
     "lt x 5 where public y = lt x 2",
     "let public y = x in lt y 5",
     "lt (let public y = x in y) 5"].all fun body => (read body).isNone

#print axioms named_order
#print axioms named_unique
#print axioms named_binding
#print axioms named_fits
#print axioms parseNamed_iff
#print axioms namedProblemWith_iff
#print axioms namedProblemWith_parse
#print axioms parse_iff
#print axioms markedProblemWith_iff
#print axioms computed_order
#print axioms readback_ok
#print axioms relationValues_ok
end No.SourceText
