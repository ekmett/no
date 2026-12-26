import EventText

/- One unary class over an ordinary data signature. Method types are
   open in the carrier at index zero. The instance keeps the equation
   binders separate from the body tokens until the definition reader
   checks them in the preceding data context. -/
namespace No.EventText.Classes

structure Arm where
  name : String
  vars : List String
  body : List String

structure CaseBody where
  subject : String
  arms : List Arm

structure Field where
  args : List String
  body : List String
  caseBody : Option CaseBody := none

structure Instance where
  carrier : String
  fields : List Field

structure Helper where
  name : String
  result : Form
  rhs : Field

structure Probe where
  header : Header
  name : String
  param : String
  methods : List (String × Form)
  helpers : List Helper
  instances : List Instance

-- A class block fixes the order of the fields. An instance may supply
-- those fields in any order, but must supply exactly one of each.
private def block {α : Type} (entry : List String → Option (α × List String))
    (tokens : List String) : Option (List (String × α) × List String) := do
  let mut seen : Std.HashSet String := ∅
  let mut fields := []
  let mut input := tokens
  for _ in [:256] do
    if input.head? == some "<dedent>" then break
    let name :: rhs := input | failure
    guard (LFSyntax.constantName name && !seen.contains name)
    let (value,tail) ← entry rhs
    seen := seen.insert name
    fields := (name,value) :: fields
    input := tail
  let "<dedent>" :: ";" :: tail := input | failure
  guard (!fields.isEmpty)
  return (fields.reverse,tail)

private def signature (h : Header) (param : String) (resolve : String → Option String)
    (tokens : List String) :
    Option (Form × List String) := do
  let ":" :: fields := tokens | failure
  classField h param fields resolve

-- The lexer emits these delimiters only at checked layout boundaries.
-- A qualified constructor has already been joined by ModuleSource.
private def constructorName (token : String) : Bool :=
  match token.splitOn "::" with
  | [name] => LFSyntax.constantName name
  | [owner,name] => LFSyntax.identifier owner && LFSyntax.constantName name
  | _ => false

private def operand (token : String) : Bool :=
  LFSyntax.identifier token || token.isNat || ["(",")","{","}"].contains token ||
    constructorName token

private def terminal (args tokens : List String) : Option CaseBody := do
  let "case" :: subject :: "of" :: "<arms>" :: more := tokens | failure
  guard (subject ∈ args ∧ "_" ∉ args)
  let mut seen : Std.HashSet String := ∅
  let mut arms := []
  let mut input := more
  for _ in [:4096] do
    let name :: pattern := input | failure
    guard (constructorName name && !seen.contains name)
    let (vars,"=>" :: rhs) := pattern.span LFSyntax.identifier | failure
    guard (vars.length < 256 ∧ vars.Nodup ∧ "_" ∉ vars)
    let (body,stop :: rest) := rhs.span fun x => x != "<arm>" && x != "<endcase>" | failure
    guard (!body.isEmpty && body.all operand)
    arms := Arm.mk name vars body :: arms
    if stop == "<endcase>" then
      guard rest.isEmpty
      return ⟨subject,arms.reverse⟩
    seen := seen.insert name
    input := rest
  failure

private def equation (allowCase : Bool) (tokens : List String) :
    Option (Field × List String) := do
  let (args,"=" :: rhs) := tokens.span LFSyntax.identifier | failure
  guard (args.length < 256 ∧ args.Nodup)
  let (body,";" :: rest) := rhs.span (· != ";") | failure
  if allowCase && body.head? == some "case" then
    return (⟨args,[],some (← terminal args body)⟩,rest)
  guard (!body.isEmpty && !body.contains "=" && !body.contains "case")
  return (⟨args,body,none⟩,rest)

-- One erased carrier followed immediately by its unrestricted class
-- constraint. A comma inside the braces shares them. A comma between
-- two braced groups needs a period after the second group.
private def constrained (owner : String) (tokens : List String) :
    Option (String × String × List String) := do
  let "{" :: "0" :: a :: ":" :: "type" :: more := tokens | failure
  let (period,tail) ← match more with
    | "," :: tail | "}" :: "->" :: "{" :: tail => pure (false,tail)
    | "}" :: "," :: "{" :: tail => pure (true,tail)
    | _ => failure
  let "w" :: d :: ":" :: cls :: ty :: "}" :: stop :: result := tail | failure
  guard (LFSyntax.identifier a && LFSyntax.identifier d && a != "_" && d != "_" &&
    a != d && a != owner && cls == owner && ty == a && (stop == "." || (!period && stop == "->")))
  return (a,d,result)

-- Beyond the two hidden binders the helper fragment uses ordinary
-- object arrows and additive products. No further implicit arguments
-- are inserted, and every visible lambda binds a proof variable.
def ordinary : Form → Bool
  | .bound _ | .atom (_+2) => true
  | .arr _ .one a b | .arr _ .many a b | .both a b => ordinary a && ordinary b
  | _ => false

private def helper (h : Header) (owner name : String) (resolve : String → Option String)
    (tokens : List String) :
    Option (Helper × List String) := do
  let (a,d,result) ← constrained owner tokens
  let (sig,more) := result.span (fun x => x != ";" && x != "=")
  guard (!sig.contains d)
  let (ty,[]) ← classField h a (sig ++ [";"]) resolve | failure
  guard (ordinary ty)
  let (rhs,after) ← match more with
    | "=" :: ts => do
      let (args,"=>" :: rest) := ts.span LFSyntax.identifier | failure
      let (body,";" :: tail) := rest.span (· != ";") | failure
      pure (Field.mk args body none,tail)
    | ";" :: who :: ts => do
      guard (who == name)
      equation false ts
    | _ => failure
  guard (2 ≤ rhs.args.length ∧ rhs.args.length < 256 ∧ rhs.args.Nodup ∧
    "_" ∉ rhs.args ∧ !rhs.body.isEmpty)
  return (⟨name,ty,rhs⟩,after)

-- Keep the short labels for matching instance equations. Object slots
-- and helper calls use the canonical names from the defining scope.
structure ClassDecl where
  name : String
  param : String
  labels : List String
  methods : List (String × Form)
  helpers : List Helper
  names : List String

-- Read one class and its optional constrained helpers. The enclosing
-- reader accounts for the other declarations in the unit and its opens.
def readClass (h : Header) (tokens : List String) (pre : String)
    (resolve : String → Option String) (body : Field → Option Field) (budget : Nat) :
    Option (ClassDecl × Nat × List String) := do
  let "%class" :: name :: param :: "where" :: members := tokens | failure
  guard (LFSyntax.constantName name && LFSyntax.identifier param && param != "_")
  let (methods,tail) ← block (signature h param resolve) members
  let labels := methods.map Prod.fst
  guard (name ∉ labels)
  let mut left := budget
  for (_,ty) in methods do
    left ← remaining 256 ty left
  let mut helpers := []
  let mut used := Std.HashSet.ofList (name::labels)
  let mut input := tail
  for _ in [:4096] do
    let who :: ":" :: more := input | break
    guard (used.size < 4096 && LFSyntax.constantName who && !used.contains who)
    let (item,after) ← helper h name who resolve more
    left ← remaining 256 item.result left
    helpers := { item with name := pre ++ who, rhs := ← body item.rhs } :: helpers
    used := used.insert who
    input := after
  let slots := methods.map fun (label,ty) => (pre ++ label,ty)
  return (⟨pre ++ name,param,labels,slots,helpers.reverse,used.toList⟩,left,input)

theorem readClass_methods {h tokens pre resolve body budget decl left tail}
    (ok : readClass h tokens pre resolve body budget = some (decl,left,tail)) :
    decl.methods.map Prod.fst = decl.labels.map (pre ++ ·) := by
  unfold readClass at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := ok
  cases eq
  simp [Function.comp_def]

structure WrittenInstance where
  owner : String
  carrier : String
  rows : List (String × Field)

def instanceBlocks (tokens : List String) : Option (List WrittenInstance × List String) := do
  let mut blocks := []
  let mut input := tokens
  for _ in [:4096] do
    if input.head? != some "%instance" then break
    let "%instance" :: owner :: carrier :: "where" :: more := input | failure
    let (rows,after) ← block (equation true) more
    blocks := (⟨owner,carrier,rows⟩ : WrittenInstance) :: blocks
    input := after
  guard (input.head? != some "%instance")
  return (blocks.reverse,input)

private def instanceAt (h : Header) (decl : ClassDecl) (resolve : String → Option String)
    (body : Field → Option Field) (written : WrittenInstance) : Option Instance := do
  guard (resolve written.owner = some decl.name)
  let carrier ← resolve written.carrier
  guard (h.data.any fun d => d.name == carrier && d.params.isEmpty)
  guard (written.rows.length = decl.labels.length)
  let fields ← decl.labels.mapM fun label => do body (← written.rows.lookup label)
  return ⟨carrier,fields⟩

-- A provider has no source-level name for the dictionary. Resolve its
-- head and equations in that unit, even for instances absent from a graph.
def readInstances (h : Header) (decl : ClassDecl) (tokens : List String)
    (resolve : String → Option String) (body : Field → Option Field) :
    Option (List Instance × List String) := do
  let (blocks,rest) ← instanceBlocks tokens
  let instances ← blocks.mapM (instanceAt h decl resolve body)
  guard (instances.map Instance.carrier).Nodup
  return (instances,rest)

theorem mapped_origin {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {b : β}
    (ok : xs.mapM f = some ys) (hit : b ∈ ys) : ∃ a ∈ xs, f a = some b := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨y,first,_,rest,rfl⟩ := ok
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨x,List.mem_cons_self,first⟩
    obtain ⟨a,mem,h⟩ := ih rest later
    exact ⟨a,List.mem_cons_of_mem _ mem,h⟩

-- A short label in the original class position selects the equation
-- in that same position of the checked dictionary, in any written order.
theorem readInstances_fields {h decl tokens resolve body instances rest inst}
    (ok : readInstances h decl tokens resolve body = some (instances,rest))
    (mem : inst ∈ instances) :
    ∃ blocks written, instanceBlocks tokens = some (blocks,rest) ∧ written ∈ blocks ∧
      resolve written.owner = some decl.name ∧ resolve written.carrier = some inst.carrier ∧
      (∃ d ∈ h.data, d.name = inst.carrier ∧ d.params = []) ∧
      ∀ (i : Nat) label, decl.labels[i]? = some label →
        ∃ rhs field, written.rows.lookup label = some rhs ∧ body rhs = some field ∧
          inst.fields[i]? = some field := by
  simp [readInstances,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,blocks,_,rows,_,rfl,rfl⟩ := ok
  obtain ⟨written,member,hit⟩ := mapped_origin rows mem
  simp [instanceAt,guard,Option.bind_eq_some_iff,List.any_eq_true] at hit
  obtain ⟨owner,_,carrier,data,_,_,fields,rfl⟩ := hit
  refine ⟨_,written,blocks,member,owner,carrier,data,?_⟩
  intro i label atLabel
  obtain ⟨field,read,slot⟩ := mapped_slot fields atLabel
  obtain ⟨rhs,lookup,qualified⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨rhs,field,lookup,qualified,slot⟩

theorem readInstances_ok {h decl tokens resolve body instances rest inst}
    (ok : readInstances h decl tokens resolve body = some (instances,rest))
    (mem : inst ∈ instances) :
    ∃ cls carrier, resolve cls = some decl.name ∧ resolve carrier = some inst.carrier ∧
      ∃ d ∈ h.data, d.name = inst.carrier ∧ d.params = [] := by
  obtain ⟨_,_,_,_,owner,carrier,data,_⟩ := readInstances_fields ok mem
  exact ⟨_,_,owner,carrier,data⟩

#print axioms readClass_methods
#print axioms readInstances_fields
#print axioms readInstances_ok

-- The single-file reader uses the identity scope. Both readers consume
-- complete token blocks from the shared scanner without re-lexing.
def read (src : String) : Option Probe := do
  guard (src.utf8ByteSize ≤ 262144)
  let tokens := LFSyntax.tokens src
  guard (!tokens.contains "<invalid>")
  let (prior,rest) := tokens.span (· != "%class")
  let (members,goal) := rest.span (· != "%synth")
  guard (prior.getLast? == some ";" && goal.head? == some "%synth")
  let (h,names,left) ← dataGoal (prior ++ goal)
  let (decl,_,tail) ← readClass h members "" some some left
  guard (names.size + decl.names.length ≤ 4096 ∧ ∀ n ∈ decl.names, n ∉ names)
  let (instances,[]) ← readInstances h decl tail some some | failure
  guard (!instances.isEmpty)
  return ⟨h,decl.name,decl.param,decl.methods,decl.helpers,instances⟩

-- The second instance reverses its labels. Both records must align with
-- the class, and the carrier must shift under the method's linear binder.
#guard Id.run do
  let src := "%data hue : type where red : hue
%data flag : type where yes : flag
%class actions a where
  seed : a
  next : a -o a
%instance actions hue where
  seed = red
  next x = x
%instance actions flag where
  next = x => x
  seed = yes
%synth use : flag"
  let some p := read src | return false
  let [hue,flag] := p.instances | return false
  let [seed,next] := flag.fields | return false
  return decide (p.methods = [("seed",.bound 0),("next",.arr false .one (.bound 0) (.bound 1))]) &&
    hue.carrier == "hue" && flag.carrier == "flag" && seed.body == ["yes"] &&
    next.args.isEmpty && next.body == ["x","=>","x"] &&
    [("seed : a","red : a"),("next : a","seed : a"),("next x =","next x x ="),
     ("seed = yes","next = yes"),("actions flag","actions hue"),("actions hue","actions nat"),
     ("seed = red",""),("seed : a","seed : b"),("use : flag","use : actions flag"),
     ("%class","axiom : hue\n%class"),("%class","abstract : type\n%class")].all
      fun (fromText,toText) => (read (src.replace fromText toText)).isNone

-- The end of the case may precede another field of this instance.
-- A second arrow on an indented continuation cannot start an arm.
#guard Id.run do
  let src := "%data hue : type where
  red : hue
  blue : hue
%class actions a where
  next : a -o a
  seed : a
%instance actions hue where
  next x = case x of
    red => blue
    blue => red
  seed = red
%synth use : hue"
  let some p := read src | return false
  let [inst] := p.instances | return false
  let [step,seed] := inst.fields | return false
  let some c := step.caseBody | return false
  return c.subject == "x" && step.args == ["x"] && step.body.isEmpty &&
    (c.arms.map Arm.name) == ["red","blue"] && seed.body == ["red"] &&
    [("case x of","case red of"),("case x of","case x return hue of"),
     ("blue => red","red => red"),("blue => red","blue x x => red"),
     ("blue => red","blue => case x of"),("blue => red","blue =>"),
     ("    blue =>","     blue =>"),("    blue =>","  blue =>")].all fun (fromText,toText) =>
      (read (src.replace fromText toText)).isNone

#print axioms read
end No.EventText.Classes
