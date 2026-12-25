import Schedule

/- The schedule is a projection, supplied by the verifier. The same
   symbol table names the input axes, output choices and all clauses.
   Constructor fields are local to each result choice. -/
namespace No.Coverage.Schedule

def number (w : String) : Option Nat := do
  guard (w.length ≤ 4)
  let n ← w.toNat?
  guard (n < 4096 ∧ toString n = w)
  return n

private def name (w : String) : Bool :=
  let parts := w.splitOn "::"
  parts.length ≤ 2 && parts.all fun x => !x.isEmpty &&
    (x.front.isAlpha || x.front == '_') && x.toList.all fun c =>
      c.isAlphanum || c == '_' || c == '\''

private def readClause (caller : Option String) (lines : List String) : Option Clause := do
  let first :: rest := lines | failure
  let ["clause",id] := first.splitOn " " | failure
  let "end" :: result :: args :: params := rest.reverse | failure
  let "head" :: inputs := args.splitOn " " | failure
  let "return" :: answer := result.splitOn " " | failure
  let [y] ← readTerms answer | failure
  let mut slots : Array Slot := #[]
  let mut pending : Option (String × Row) := none
  for line in params.reverse do
    match pending,line.splitOn " " with
    | none,[kind,i] =>
      guard ((kind = "implicit" ∨ kind = "named") ∧ (← number i) = slots.size)
      slots := slots.push (.param (kind == "implicit"))
    | none,"call"::i::xs =>
      guard ((← number i) = slots.size)
      -- Only a singleton schedule can omit the callee.
      let family :: args := caller.toList ++ xs | failure
      pending := some (family,← readTerms args)
    | some (family,xs),"match"::ws =>
      let [pattern] ← readTerms ws | failure
      slots := slots.push (.premise family xs pattern)
      pending := none
    | _,_ => failure
  guard pending.isNone
  return ⟨id,slots.toList,← readTerms inputs,y⟩

def grade : String → Option Kernel.Grade
  | "0" => some .zero
  | "1" => some .one
  | "many" => some .many
  | _ => none

private def readArgument (tag line : String) : Option Argument := do
  let kind :: j :: q :: xs := line.splitOn " " | failure
  guard (kind = tag)
  let [ty] ← readTerms xs | failure
  return ⟨← number j,← grade q,ty⟩

private def readSchema : List String → Option Schema
  | [] => none
  | hdr :: rows => do
    let "world" :: label :: count :: xs := hdr.splitOn " " | failure
    guard (name label ∧ rows.length ≤ 256)
    let fields ← rows.mapM (readArgument "local")
    let n ← number count
    guard (n < fields.length)
    if h : fields.zipIdx.all fun (slot,i) => slot.level == i &&
        (i ≥ n || decide (slot.grade = .zero)) && (vars slot.domain).all (· < i) then
      return ⟨label,← readTerms xs,n,fields,by
        intro i x hit
        have checked := List.all_eq_true.mp h (x,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
        simp only [Bool.and_eq_true,beq_iff_eq] at checked
        exact checked.1.1⟩
    else failure

private def readField (lines : List String) : Option Field := do
  let first :: rest := lines | failure
  let "field"::i::g::visibility := first.splitOn " " | failure
  guard (visibility.isEmpty || visibility == ["implicit"])
  let last :: args := rest.reverse | failure
  let "domain" :: terms := last.splitOn " " | failure
  let [out] ← readTerms terms | failure
  let binders ← args.reverse.mapM (readArgument "arg")
  return ⟨← number i,← grade g,binders,out,!visibility.isEmpty⟩

-- Variable-headed applications can occur in a request such as db v dv.
-- Only rigid applications may be decomposed to learn new parameters.
def term (count : Nat) (rigid : Bool) : P → Bool
  | .symbol i => i % 2 == 1 || i / 2 < count
  | .var _ => true
  | .app f x =>
    let invertible := match f with | .var _ => false | _ => true
    (!rigid || invertible) && term count rigid f && term count rigid x

def head : P → Option Nat
  | .symbol i => if i % 2 = 0 then some i else none
  | .var _ => none
  | .app f _ => head f

private def constructors (count : Nat) (ty : P) (qs : List (P × P)) :=
  (head ty).isSome && term count true ty &&
  decide (qs.map fun q => head q.1).Nodup &&
  qs.all fun q =>
    let args := vars q.1
    (head q.1).isSome && head q.2 == head ty &&
    term count true q.1 && term count true q.2 && decide args.Nodup &&
    (vars q.2).all args.contains

private def fieldOK (p : Plan) (f : Field) : Bool :=
  let locals := f.args.map Argument.level
  let fields := p.axes.flatMap fun a => a.choices.flatMap fun q => vars q.1
  let inScope := fun ty (ks : List Nat) => term p.names.length false ty &&
    (vars ty).all (fun i => i ∈ ks)
  decide locals.Nodup &&
  locals.all (fun i => i ≥ p.inputs.length && !fields.contains i) &&
  p.axes.any fun axis => axis.choices.any fun q =>
    let earlier := (vars q.1).filter (· < f.level)
    (vars q.1).contains f.level && head f.domain == head axis.domain &&
    inScope f.domain (earlier ++ locals) &&
    f.args.zipIdx.all fun (arg,i) => inScope arg.domain (earlier ++ locals.take i)

private def wellFormed (p : Plan) (grouped : Bool) : Bool :=
  -- A group checks labels once across all members. Its result-domain
  -- term checks must wait for the callee's own output schema.
  let labels := p.names ++ p.clauses.map Clause.name ++ p.world.map Schema.name
  -- A self-reference is legal only as an actual block hypothesis.
  let selfOK := match p.relation with
    | none => !labels.contains p.family
    | some n => p.world.any fun b => b.telescope.any fun f => head f.domain == some n
  let count := p.names.length
  let fields := p.axes.flatMap fun axis => axis.choices.flatMap fun q => vars q.1
  let calls := (p.clauses.map fun r => r.calls.length).sum
  calls ≤ 512 && calls * p.choices.length ≤ 4096 && fields.length ≤ 4096 &&
    (if grouped then p.world.isEmpty else
      name p.family && selfOK && labels.all name && decide labels.Nodup) &&
    (p.world.all fun b => b.indices.all (term count true) &&
      b.telescope.all fun arg => term count true arg.domain) &&
    decide (p.inputs = (List.range p.inputs.length).map P.var) &&
    decide (p.axes.map Axis.input).Nodup &&
    decide ((List.range p.inputs.length ++ fields).Nodup) &&
    (p.axes.all fun a => (vars a.domain).all (· < p.inputs.length) &&
      constructors count a.domain a.choices) &&
    !p.choices.isEmpty && constructors count p.output p.choices &&
    decide (p.fields.map Field.level).Nodup && p.fields.all (fieldOK p) &&
    p.clauses.all fun r =>
      r.inputs.all (term count true) && term count true r.result &&
      r.calls.all fun c => c.inputs.all (term count false) && term count true c.result &&
        (grouped || term count true (target p c.inputs))

-- Keep the primary coordinate used by the single-rank transport
-- proofs and the rest of the lexicographic order in declaration order.
structure OrderedPlan extends Plan where
  secondary : List Nat

def OrderedPlan.positions (p : OrderedPlan) := p.order :: p.secondary

private def readBody (grouped : Bool) (names : List String) (family pos : String)
    (rest rows : List String) : Option OrderedPlan := do
  let (axes,tail) := rows.span (fun l => !l.startsWith "output ")
  let input ← decode (String.intercalate "\n" axes)
  guard (input.rules.isEmpty && rest.length < input.axes.length)
  let secondary ← rest.mapM number
  let out :: tail := tail | failure
  let "output" :: schema := out.splitOn " " | failure
  let [y] ← readTerms schema | failure
  let (choices,rest) := tail.span (·.startsWith "choice ")
  let mut options := []
  for line in choices do
    let "choice" :: ws := line.splitOn " " | failure
    let [x,ty] ← readTerms ws | failure
    options := (x,ty) :: options
  let (world,rest) := rest.span (fun l => l.startsWith "world " || l.startsWith "local ")
  let schemas := world.splitBy (fun _ l => !l.startsWith "world ")
  let (signatures,rest) := rest.span (fun l => !l.startsWith "clause ")
  let fields := signatures.splitBy (fun _ l => !l.startsWith "field ")
  guard (fields.length ≤ 4096)
  let blocks := rest.splitBy (fun l _ => l != "end")
  guard (names.length + blocks.length + choices.length + schemas.length ≤ 4096)
  let caller := if grouped then none else some family
  let plan := Plan.mk family names (← number pos) input.inputs input.axes y
    options.reverse (← blocks.mapM (readClause caller)) (← fields.mapM readField) (← schemas.mapM readSchema)
    (if names.contains family then some (2 * names.idxOf family) else none)
  let ordered := OrderedPlan.mk plan secondary
  guard (wellFormed plan grouped && decide ordered.positions.Nodup &&
    ordered.positions.all fun i => (plan.axes.map Axis.input).contains (.var i))
  return ordered

-- Ground replay also reads the type declarations. Descent and coverage
-- use just the framed schedule and retain their original obligations.
def splitSignature : List String → Option (List String × List String)
  | "signature" :: lines => do
    let (decls,rest) := lines.span (· != "end-signature")
    let "end-signature" :: body := rest | failure
    guard (!decls.isEmpty && decls.length ≤ 4096 && decls.all fun line =>
      ["sort ","constructor ","relation ","rule ","bind "].any line.startsWith)
    return (decls,body)
  | lines => some ([],lines)

def parseOrdered (text : String) : Option OrderedPlan := do
  guard (text.utf8ByteSize ≤ 1048576)
  let hdr :: symbols :: rows := text.trim.splitOn "\n" | failure
  let "NO-SCHEDULE-2" :: family :: pos :: rest := hdr.splitOn " " | failure
  let "symbols" :: names := symbols.splitOn " " | failure
  let (_,rows) ← splitSignature rows
  readBody false names family pos rest rows

-- Member clauses use their own lexical levels. All members share one
-- symbol table, so passing an argument across families retains every
-- constructor identity. Grouped schedules currently require empty worlds.
structure Group where
  root : String
  members : List OrderedPlan
  selected : ∃ p ∈ members, p.family = root

def parseGroup (text : String) : Option Group := do
  guard (text.utf8ByteSize ≤ 1048576)
  let hdr :: symbols :: rows := text.trim.splitOn "\n" | failure
  let ["NO-SCHEDULE-GROUP-1",root] := hdr.splitOn " " | failure
  let "symbols" :: names := symbols.splitOn " " | failure
  let (_,rows) ← splitSignature rows
  let sections := rows.splitBy (fun _ l => !l.startsWith "member ")
  guard (sections.length ≥ 2 ∧ names.length + sections.length ≤ 4096)
  let members ← sections.mapM fun part => do
    let line :: body := part | failure
    let "member" :: family :: pos :: rest := line.splitOn " " | failure
    readBody true names family pos rest body
  let families := members.map fun p => p.family
  let labels := names ++ families ++ members.flatMap fun p => p.clauses.map Clause.name
  guard (labels.length ≤ 4096 && labels.all name && decide labels.Nodup)
  if inst : families.contains root then
    return ⟨root,members,List.mem_map.mp (List.contains_iff_mem.mp inst)⟩
  else failure

def parse (text : String) : Option Plan := do
  let ⟨p,[]⟩ ← parseOrdered text | failure
  return p

def checkText (text : String) : Option Plan := do
  let p ← parse text
  guard (accepts p)
  return p

theorem checked {text p eqs s} (ok : checkText text = some p) (chosen : Selection p.axes eqs)
    (sat : Satisfies s eqs) (given : ∀ x ∈ request s p.inputs, Closed x) :
    Covered p (request s p.inputs) := by
  simp [checkText,Option.bind_eq_some_iff,guard] at ok
  exact covered ok.2 chosen sat given

#print axioms checked
end No.Coverage.Schedule
