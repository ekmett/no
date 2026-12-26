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

-- Carry the existing name checks through the two loops. Only the
-- hash set and the reversed rows survive proof erasure.
private structure Collected {α : Type} (label : α → String) (pre : String)
    (prior : List String) where
  used : Std.HashSet String
  rev : List α
  lexical : ∀ x ∈ used, LFSyntax.constantName x = true
  source : ∀ n ∈ prior ++ rev.reverse.map label, ∃ x ∈ used, n = pre ++ x
  unique : (prior ++ rev.reverse.map label).Nodup

private theorem cancel_name {pre x y : String} (eq : pre ++ x = pre ++ y) : x = y := by
  have h := congrArg String.toList eq
  cases x; cases y; simpa using h

private def Collected.push {α : Type} {label : α → String} {pre : String} {prior : List String}
    (acc : Collected label pre prior) (x : String) (row : α)
    (legal : LFSyntax.constantName x = true) (free : x ∉ acc.used)
    (name : label row = pre ++ x) : Collected label pre prior :=
  ⟨acc.used.insert x,row::acc.rev,by
    intro y hit
    rcases Std.HashSet.mem_insert.mp hit with eq|old
    · exact eq_of_beq eq ▸ legal
    · exact acc.lexical _ old,by
    rw [List.reverse_cons,List.map_append,← List.append_assoc,List.forall_mem_append]
    constructor
    · intro n hit
      obtain ⟨y,inSet,eq⟩ := acc.source _ hit
      exact ⟨y,Std.HashSet.mem_insert.mpr (.inr inSet),eq⟩
    · intro n hit
      cases List.mem_singleton.mp hit
      exact ⟨x,by simp,name⟩,by
    rw [List.reverse_cons,List.map_append,← List.append_assoc]
    refine List.nodup_append.mpr ⟨acc.unique,by simp,?_⟩
    intro n hit m last eq
    obtain ⟨y,inSet,atName⟩ := acc.source _ hit
    cases List.mem_singleton.mp last
    exact free (cancel_name (atName.symm.trans (eq.trans name)) ▸ inSet)⟩

-- A class block fixes the order of the fields. An instance may supply
-- those fields in any order, but must supply exactly one of each.
private def block {α : Type} (entry : List String → Option (α × List String))
    (tokens : List String) :
    Option ({xs : List (String × α) // (xs.map Prod.fst).Nodup ∧
      ∀ n ∈ xs.map Prod.fst, LFSyntax.constantName n = true} × List String) := do
  let mut fields : Collected (α:=String × α) Prod.fst "" [] :=
    ⟨∅,[],by simp,by simp,by simp⟩
  let mut input := tokens
  for _ in [:256] do
    if input.head? == some "<dedent>" then break
    let name :: rhs := input | failure
    let ⟨_,ok⟩ ← (guard (LFSyntax.constantName name && !fields.used.contains name) : Option Unit).attach
    have good : LFSyntax.constantName name ∧ name ∉ fields.used := by simpa [guard] using ok
    let (value,tail) ← entry rhs
    fields := fields.push name (name,value) good.1 good.2 (by simp)
    input := tail
  let "<dedent>" :: ";" :: tail := input | failure
  guard (!fields.rev.isEmpty)
  return (⟨fields.rev.reverse,fields.unique,by
    intro n h
    obtain ⟨x,seen,eq⟩ := fields.source n h
    simpa [eq] using fields.lexical _ seen⟩,tail)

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
  let body ← LFSyntax.lambdaBody body
  if allowCase && body.head? == some "case" then
    return (⟨args,[],some (← terminal args body)⟩,rest)
  guard (!body.isEmpty && !body.contains "=" && !body.contains "case")
  return (⟨args,body,none⟩,rest)

-- A written type parameter binds the first argument of the equation.
-- Otherwise the uppercase carrier is generalized over the signature.
private def telescopeStart (tokens : List String) :
    Option (Option String × List String) := do
  let telescope := fun ts => match ts with
    | "Π" :: rest => rest
    | _ => ts
  match telescope tokens with
    | "{" :: "0" :: name :: ":" :: "type" :: "}" :: sep :: rest => do
      -- A comma continues this telescope. A nested one can have
      -- its own Π, but a marked group cannot end in an arrow.
      if sep == "," then pure (some name,rest)
      else do
        guard (sep == "." || (sep == "->" && tokens.head? != some "Π"))
        pure (some name,telescope rest)
    | ts => pure (none,ts)

private def carrierName (written : Option String) (a : String) : Option Unit := do
  guard (LFSyntax.identifier a && a != "_")
  match written with
  | some name => guard (a == name)
  | none => guard a.front.isUpper

-- Beyond the hidden binders the helper fragment uses ordinary
-- object arrows and additive products. No further implicit arguments
-- are inserted, and every visible lambda binds a proof variable.
def ordinary : Form → Bool
  | .bound _ | .atom (_+2) => true
  | .arr _ .one a b | .arr _ .many a b | .both a b => ordinary a && ordinary b
  | _ => false

private def helperBody (h : Header) (name a : String) (written : Bool) (count : Nat)
    (resolve : String → Option String) (result more : List String) :
    Option (Helper × List String) := do
  let (ty,[]) ← classField h a (result ++ [";"]) resolve | failure
  guard (ordinary ty)
  let (rhs,after) ← match more with
    | "=" :: _ => equation false more
    | ";" :: who :: ts => do
      guard (who == name)
      equation false ts
    | _ => failure
  let (args,body) ← match rhs.body.span LFSyntax.identifier with
    | (xs,"=>" :: rest) => do
      guard (!xs.isEmpty)
      pure (rhs.args ++ xs,rest)
    | _ => pure (rhs.args,rhs.body)
  guard (args.length < 256 && args.Nodup && !args.contains "_" && !body.isEmpty)
  let visible ← if written then do
      let carrier :: tail := args | failure
      guard (!body.contains carrier)
      pure tail
    else pure args
  guard (visible.length + 1 + count < 256)
  return (⟨name,ty,⟨visible,body,none⟩⟩,after)

private def helper (h : Header) (owner name : String) (resolve : String → Option String)
    (tokens : List String) : Option (Helper × List String) := do
  let (sig,more) := tokens.span (fun x => x != ";" && x != "=")
  let (written,tail) ← telescopeStart sig
  let "[" :: cls :: a :: "]" :: "." :: result := tail | failure
  guard (cls == owner && a != owner)
  carrierName written a
  helperBody h name a written.isSome 1 resolve result more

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
    (resolve : String → Option String) (body : Field → Option Field) (budget : Nat)
    (withHelpers : Bool := true) :
    Option (ClassDecl × Nat × List String) := do
  let "%class" :: name :: param :: "where" :: members := tokens | failure
  let ⟨_,ok⟩ ← (guard (LFSyntax.constantName name && LFSyntax.identifier param && param != "_")
    : Option Unit).attach
  have className : LFSyntax.constantName name := by
    simp [guard] at ok
    exact ok.1
  let (rows,tail) ← block (signature h param resolve) members
  let methods := rows.val
  let labels := methods.map Prod.fst
  guard (name ∉ labels)
  let mut left := budget
  for (_,ty) in methods do
    left ← remaining 256 ty left
  let mut helpers : Collected Helper.name pre (labels.map (pre ++ ·)) :=
    ⟨Std.HashSet.ofList (name::labels),[],by
      intro x hit
      simp only [Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_cons] at hit
      exact hit.elim (fun eq => eq ▸ className) (rows.property.2 x),by
      simp only [List.reverse_nil,List.map_nil,List.append_nil]
      intro n hit
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
      exact ⟨x,by simp [Std.HashSet.mem_ofList,hx],rfl⟩,by
      simp only [List.reverse_nil,List.map_nil,List.append_nil]
      exact List.pairwise_map.mpr (rows.property.1.imp (fun ne eq => ne (cancel_name eq)))⟩
  let mut input := tail
  for _ in [:(if withHelpers then 4096 else 0)] do
    let who :: ":" :: more := input | break
    let ⟨_,fresh⟩ ← (guard (helpers.used.size < 4096 && LFSyntax.constantName who &&
      !helpers.used.contains who) : Option Unit).attach
    have good : helpers.used.size < 4096 ∧ LFSyntax.constantName who ∧ who ∉ helpers.used := by
      simpa [guard,and_assoc] using fresh
    let (item,after) ← helper h name who resolve more
    left ← remaining 256 item.result left
    let rhs ← body item.rhs
    helpers := helpers.push who { item with name := pre ++ who, rhs } good.2.1 good.2.2 rfl
    input := after
  let slots := methods.map fun (label,ty) => (pre ++ label,ty)
  return (⟨pre ++ name,param,labels,slots,helpers.rev.reverse,helpers.used.toList⟩,left,input)

private theorem readClass_checked {h tokens pre resolve body budget decl left tail withHelpers}
    (ok : readClass h tokens pre resolve body budget withHelpers = some (decl,left,tail)) :
    decl.methods.map Prod.fst = decl.labels.map (pre ++ ·) ∧
    (decl.methods.map Prod.fst ++ decl.helpers.map Helper.name).Nodup ∧
    (∀ x ∈ decl.names, LFSyntax.constantName x = true) ∧
    (∀ n ∈ decl.methods.map Prod.fst ++ decl.helpers.map Helper.name,
      ∃ x, LFSyntax.constantName x = true ∧ n = pre ++ x) := by
  unfold readClass at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,final,_,eq⟩ := ok
  cases eq
  have nd := final.fst.unique
  have origin := final.fst.source
  simp only [List.map_map,Function.comp_def,Std.HashSet.mem_toList] at nd origin ⊢
  refine ⟨trivial,nd,final.fst.lexical,?_⟩
  intro n hit
  obtain ⟨x,mem,name⟩ := origin n hit
  exact ⟨x,final.fst.lexical _ mem,name⟩

theorem readClass_methods {h tokens pre resolve body budget decl left tail}
    (ok : readClass h tokens pre resolve body budget = some (decl,left,tail)) :
    decl.methods.map Prod.fst = decl.labels.map (pre ++ ·) :=
  (readClass_checked ok).1

theorem readClass_nodup {h tokens pre resolve body budget decl left tail}
    (ok : readClass h tokens pre resolve body budget = some (decl,left,tail)) :
    (decl.methods.map Prod.fst ++ decl.helpers.map Helper.name).Nodup :=
  (readClass_checked ok).2.1

theorem readClass_names {h tokens pre resolve body budget decl left tail}
    (ok : readClass h tokens pre resolve body budget = some (decl,left,tail)) :
    (∀ x ∈ decl.names, LFSyntax.constantName x = true) ∧
    (∀ n ∈ decl.methods.map Prod.fst ++ decl.helpers.map Helper.name,
      ∃ x, LFSyntax.constantName x = true ∧ n = pre ++ x) :=
  (readClass_checked ok).2.2

structure WrittenInstance where
  owner : String
  carrier : String
  rows : List (String × Field)

def instanceBlock (tokens : List String) : Option (WrittenInstance × List String) := do
  let "%instance" :: owner :: carrier :: "where" :: more := tokens | failure
  let (rows,after) ← block (equation true) more
  return (⟨owner,carrier,rows.val⟩,after)

def instanceBlocks (tokens : List String) : Option (List WrittenInstance × List String) := do
  let mut blocks := []
  let mut input := tokens
  for _ in [:4096] do
    if input.head? != some "%instance" then break
    let (item,after) ← instanceBlock input
    blocks := item :: blocks
    input := after
  guard (input.head? != some "%instance")
  return (blocks.reverse,input)

def instanceAt (h : Header) (decl : ClassDecl) (resolve : String → Option String)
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
#print axioms readClass_nodup
#print axioms readClass_names
#print axioms readInstances_fields
#print axioms readInstances_ok

-- The single-file reader uses the identity scope. Both readers consume
-- complete token blocks from the shared scanner without re-lexing.
def readTokens (tokens : List String) : Option Probe := do
  let (prior,rest) := tokens.span (· != "%class")
  let (members,goal) := rest.span (· != "%synth")
  guard (prior.getLast? == some ";" && goal.head? == some "%synth")
  let (h,names,left) ← dataGoal (prior ++ goal)
  let (decl,_,tail) ← readClass h members "" some some left
  guard (names.size + decl.names.length ≤ 4096 ∧ ∀ n ∈ decl.names, n ∉ names)
  let (instances,[]) ← readInstances h decl tail some some | failure
  guard (!instances.isEmpty)
  return ⟨h,decl.name,decl.param,decl.methods,decl.helpers,instances⟩

def read (src : String) : Option Probe := do
  guard (src.utf8ByteSize ≤ 262144)
  let tokens := LFSyntax.tokens src
  guard (!tokens.contains "<invalid>")
  readTokens tokens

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

namespace Grouped

structure Given where
  owners : List String
  helper : Helper

structure Provider where
  owner : String
  inst : Instance
  context : SignaturePrefix

-- Each declaration starts at the preceding one's unconsumed suffix
-- and inherits its remaining type budget.
-- The counters track remaining Form nodes and occupied declaration
-- slots. A dictionary domain (class applied to the carrier) uses three
-- nodes, plus one for its arrow. The shared carrier costs one more.
abbrev Cursor := List String × Nat × Nat

inductive Sequence {α σ : Type} (step : σ → Option (α × σ)) :
    σ → List α → σ → Prop where
  | nil : Sequence step input [] input
  | cons : step input = some (row,next) → Sequence step next rows rest →
      Sequence step input (row :: rows) rest

def collect {α σ : Type} (step : σ → Option (α × σ))
    (more : σ → Bool) (start : σ) :
    Option {r : List α × σ // Sequence step start r.1 r.2} := do
  let mut acc : {r : List α × σ // ∀ (tail : List α) stop,
      Sequence step r.2 tail stop → Sequence step start (r.1.reverse ++ tail) stop} :=
    ⟨([],start),by simp⟩
  for _ in [:4096] do
    if !more acc.val.2 then break
    let ⟨(row,next),ok⟩ ← (step acc.val.2).attach
    acc := ⟨(row :: acc.val.1,next),by
      intro tail stop rest
      simpa using acc.property _ _ (.cons ok rest)⟩
  return ⟨(acc.val.1.reverse,acc.val.2),by simpa using acc.property [] _ .nil⟩

def classAtIn (h : Header) (pre : String) (resolve : String → Option String)
    (input : Cursor) : Option (ClassDecl × Cursor) := do
  let (decl,left,tail) ← readClass h input.1 pre resolve some input.2.1 false
  guard decl.helpers.isEmpty
  -- Class, constructor, case operator, unpacker, then one accessor
  -- per method. Registration has the other three generated types.
  let used := input.2.2 + 4 + decl.labels.length
  let hidden := 5 * decl.labels.length
  guard (used ≤ 4096 ∧ hidden ≤ left)
  return (decl,tail,left - hidden,used)

-- A comma can continue this bracket or start a sibling group in
-- the same dotted telescope. Both use one carrier and binder budget.
private def constraints (a : String) (ts : List String) :
    Option (List String × List String) := do
  let mut owners := []
  let mut input := ts
  for _ in [:254] do
    let cls :: arg :: more := input | failure
    guard (arg == a && cls != a)
    owners := cls :: owners
    match more with
    | "," :: rest | "]" :: "," :: "[" :: rest => input := rest
    | "]" :: "." :: result => return (owners.reverse,result)
    | _ => failure
  failure

def helperAtIn (h : Header) (resolve : String → Option String) (input : Cursor) : Option (Given × Cursor) := do
  guard (input.2.2 < 4096)
  let name :: ":" :: ts := input.1 | failure
  guard (LFSyntax.constantName name)
  let (sig,more) := ts.span (fun x => x != ";" && x != "=")
  let (written,"[" :: tail) ← telescopeStart sig | failure
  let _ :: a :: _ := tail | failure
  carrierName written a
  let (owners,result) ← constraints a tail
  let (item,rest) ← helperBody h name a written.isSome owners.length resolve result more
  let hidden := 1 + 4 * owners.length
  guard (hidden ≤ input.2.1)
  let left ← remaining (255 - owners.length) item.result (input.2.1 - hidden)
  return (⟨owners,item⟩,rest,left,input.2.2 + 1)

theorem classAtIn_names {h pre resolve input d rest}
    (ok : classAtIn h pre resolve input = some (d,rest)) :
    ∀ x ∈ d.names, LFSyntax.constantName x = true := by
  simp only [classAtIn,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨⟨_,_,_⟩,read,_,_,_,_,eq⟩ := ok
  cases eq
  exact (readClass_checked read).2.2.1

private theorem helper_name {h name a written count resolve result more item tail}
    (ok : helperBody h name a written count resolve result more = some (item,tail)) :
    item.name = name := by
  simp only [helperBody,Option.bind_eq_bind] at ok
  repeat' first
    | rw [Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,ok⟩ := ok
    | split at ok
    | contradiction
    | cases ok; rfl

theorem helperAtIn_name {h resolve input d rest}
    (ok : helperAtIn h resolve input = some (d,rest)) :
    LFSyntax.constantName d.helper.name = true := by
  unfold helperAtIn at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,name,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,_,_,⟨_,_⟩,body,_,_,_,_,eq⟩ := ok
  cases eq
  simpa [helper_name body] using (show LFSyntax.constantName _ = true by simpa [guard] using name)

#print axioms classAtIn_names
#print axioms helperAtIn_name
#print axioms classAtIn
#print axioms helperAtIn
end Grouped
end No.EventText.Classes
