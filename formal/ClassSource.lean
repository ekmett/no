import EventText

/- One unary class over an ordinary data signature. Method types are
   open in the carrier at index zero. The instance keeps the equation
   binders separate from the body tokens until the definition reader
   checks them in the preceding data context. -/
namespace No.EventText.Classes

structure Field where
  args : List String
  body : List String

structure Instance where
  carrier : String
  fields : List Field

structure Probe where
  header : Header
  name : String
  param : String
  methods : List (String × Form)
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

private def signature (h : Header) (param : String) (tokens : List String) :
    Option (Form × List String) := do
  let ":" :: fields := tokens | failure
  classField h param fields

private def equation (tokens : List String) : Option (Field × List String) := do
  let (args,"=" :: rhs) := tokens.span LFSyntax.identifier | failure
  guard (args.length < 256 ∧ args.Nodup)
  let (body,";" :: rest) := rhs.span (· != ";") | failure
  guard (!body.isEmpty && !body.contains "=")
  return (⟨args,body⟩,rest)

-- Strip only the class and instance blocks before reading the ordinary
-- data declarations and final synthesis goal. There is no re-lexing.
def read (src : String) : Option Probe := do
  guard (src.utf8ByteSize ≤ 262144)
  let tokens := LFSyntax.tokens src
  guard (!tokens.contains "<invalid>")
  let (prior,"%class" :: name :: param :: "where" :: rest) :=
    tokens.span (· != "%class") | failure
  guard (LFSyntax.constantName name && LFSyntax.identifier param && param != "_")
  let (members,goal) := rest.span (· != "%synth")
  guard (prior.getLast? == some ";" && goal.head? == some "%synth")
  let (h,names,left) ← dataGoal (prior ++ goal)
  let (methods,tail) ← block (signature h param) members
  guard (names.size + 1 + methods.length ≤ 4096 ∧ name ∉ names)
  let mut budget := left
  for (label,ty) in methods do
    guard (label ≠ name ∧ label ∉ names)
    budget ← remaining 256 ty budget
  let mut instances := []
  let mut seen : Std.HashSet String := ∅
  let mut input := tail
  for _ in [:4096] do
    if input.isEmpty then break
    let "%instance" :: owner :: carrier :: "where" :: more := input | failure
    guard (owner == name && !seen.contains carrier)
    guard (h.data.any fun d => d.name == carrier && d.params.isEmpty)
    let (rows,after) ← block equation more
    guard (rows.length = methods.length)
    let fields ← methods.mapM fun m => rows.lookup m.1
    instances := (⟨carrier,fields⟩ : Instance) :: instances
    seen := seen.insert carrier
    input := after
  guard (input.isEmpty && !instances.isEmpty)
  return ⟨h,name,param,methods,instances.reverse⟩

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

#print axioms read
end No.EventText.Classes
