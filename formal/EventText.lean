import CheckEvents
import LFSyntax
import LFReference
import GraphRows
import DataOrder
import CaseProjection

/- Decode public declarations and evidence before checking events. -/
namespace No.EventText
open Core CheckEvents
open Kernel (Grade)

-- Resolve a common source and graph before assigning a typed
-- interpretation. Merely declaring an unused family changes no judgment.
structure Header where
  atoms : List String
  families : Families
  objects : List (String × Form)
  name : String
  target : Form
  data : List DataBlock
  history : History objects data

-- The ordinary operator occupies a source slot. The other modes
-- share the checked projection of a natural-indexed motive.
def indexedModes : List Eliminators.Rule := [.dependent,.induction]

def operatorSuffix : Eliminators.Rule → String
  | .simple => "_case"
  | .dependent => "_caseDep"
  | .induction => "_ind"

def DataBlock.operatorName (d : DataBlock) (m : Eliminators.Rule) :=
  d.name ++ operatorSuffix m

def Header.indexed (s : Header) :=
  s.target.indexed || s.objects.any (·.2.indexed)

structure Signature where
  header : Header
  objects : List Checked
  target : Checked

def Signature.globals (s : Signature) := s.objects.map Checked.ty

private def literal (token : String) : Option Nat := do
  guard (token.length ≤ 78)
  let n ← token.toNat?
  guard (token == toString n && n < 2^256)
  return n

private theorem literal_bound {token n} (ok : literal token = some n) :
    n < 2^256 := by
  simp [literal,guard,Option.bind_eq_some_iff] at ok
  exact ok.2.2.2

private def quantity : String → Option Grade
  | "1" => some .one
  | "w" => some .many
  | _ => none

-- Resolve the nearest local before any global atom or family. A local
-- of the wrong role blocks the global too. Anonymous arrows still count
-- towards the raw index. Builtins can be shadowed too.
-- A kind parameter occupies one lexical slot. Its arity comes from
-- the declaration. Arity zero is a plain type variable.
private inductive NameRole where
  | index
  | proof
  | parameter (arity : Nat)
  deriving DecidableEq

private abbrev Names := List (String × NameRole)

-- Keep the requested order and first-use order separately. Both lists
-- run from the innermost binder out, as in the final lexical telescope.
private structure Discovery where
  listed : List String
  found : Names := []
  -- Top-level positions of braced recursive children, before
  -- prepending any inferred natural or type parameters.
  children : List Nat := []

private abbrev Parse := StateT (Option Discovery) Option

private def inferred (x : String) : Parse Bool := do
  return (← get).any (fun d => !(x.contains ':') && (x.front.isUpper || d.listed.contains x))

private def unbound (names : Names) (x : String) : Parse Bool := do
  return (names.lookup x).isNone && !(← inferred x)

private def discover (x : String) (k : NameRole) : Parse Unit := do
  let some d ← get | failure
  guard (LFSyntax.identifier x)
  if let some found := d.found.lookup x then
    guard (k = found)
  else
    guard (d.found.length < 256)
    set (some { d with found := (x,k)::d.found })

-- Products bind more tightly than sums. Both associate to the left.
-- Expand sums exactly as the LF parser does before comparing graph types.
private def chain (next : List String → Parse (Form × List String))
    (op : String) (join : Form → Form → Form) (input : List String) :
    Parse (Form × List String) := do
  let (first,rest) ← next input
  let mut a := first
  let mut more := rest
  for _ in [:256] do
    let symbol :: tail := more | break
    if symbol != op then break
    let (b,after) ← next tail
    a := join a b
    more := after
  return (a,more)

-- Only first-order, saturated family applications are object types.
-- A natural parameter has grade w in a kind and a type parameter grade 0.
-- Parentheses may group a single parameter or a complete kind.
-- The only products here are still anonymous arrows.
private def field : List String → Option (Parameter × List String)
  | "nat" :: rest => some (.nat,rest)
  | "type" :: rest => some (.ty,rest)
  | _ => none

private def kind : Nat → List String → Option (List Parameter × List String)
  | 0,_ => none
  | n+1,xs => do
    match LFSyntax.grouped field (n+1) xs with
    | some (p,"->"::rest) =>
      let (ps,tail) ← kind n rest
      return (p::ps,tail)
    | some (.ty,tail) => return ([],tail)
    | _ =>
      let "("::more := xs | failure
      let (ps,")"::tail) ← kind n more | failure
      return (ps,tail)

-- Ordinary local families take only natural arguments. A motive
-- inferred from its uses would make a missing argument undetectable.
private def erasedDomain (xs : List String) :
    Option (Nat × List String) := do
  let (params,tail) ← LFSyntax.grouped (kind 256) 256 xs <|> kind 256 xs
  guard (params.all (· == .nat))
  return (params.length,tail)

private def bindKind (hidden : Bool) : Nat → Form → Form
  | 0 => Form.all hidden
  | n+1 => Form.allMotive hidden (n+1)

private def indexAtom (names : Names) : Nat → List String → Parse (Index.Ix × List String)
  | 0,_ | _,[] => failure
  | n+1, "(" :: op :: rest => do
    if (op == "add" || op == "mul") && (← unbound names op) then
      let (a,more) ← indexAtom names n rest
      let (b,")"::tail) ← indexAtom names n more | failure
      return (if op == "add" then .add a b else .mul a b,tail)
    let (a,")"::tail) ← indexAtom names n (op::rest) | failure
    return (a,tail)
  | _+1, x::rest => do
    let slots := names.map Prod.fst
    if x ∈ slots then
      let i := slots.idxOf x
      guard ((names[i]?).map Prod.snd = some .index)
      return (.var i,rest)
    if ← inferred x then
      discover x .index
      return (.var names.length,rest)
    return (.lit (← literal x),rest)

-- Only a constructor in the subject certificate supplies an owner.
-- In particular a grade-zero proof is never parsed as an index.
def fieldAllowed (owner : Option (Form × Nat)) (q : Grade) (a : Form) : Bool :=
  decide (q ≠ .zero ∨ a = .atom 0) ||
    owner.any fun (head,n) => (natSpine head a).any fun xs => xs.length == n

theorem ordinary_field (q a) :
    fieldAllowed none q a ↔ q ≠ .zero ∨ a = .atom 0 := by simp [fieldAllowed]

theorem DataBlock.erased_child {d : DataBlock} {a : Form} (proof : a ≠ .atom 0)
    (ok : fieldAllowed (some (d.head,d.params.length)) .zero a) :
    ∃ xs : List Index.Ix, a = xs.foldl Form.natArg d.head ∧ xs.length = d.params.length ∧
      Eliminators.direct d.family.id a.dataRaw = some (xs.map indexRaw) := by
  simp [fieldAllowed,proof,Option.any_eq_true] at ok
  obtain ⟨xs,hit,len⟩ := ok
  refine ⟨xs,natSpine_eq hit,len,?_⟩
  simp [natSpine_raw d.checkedCase.1 hit,Eliminators.direct,Eliminators.spine_apps,Eliminators.spine]

-- The module reader resolves only free names. The lexical binder lookup
-- below still takes priority, even when the binder shadows an open name.
private structure GlobalNames where
  names : List String
  resolve : String → Option String := some
  allowErased : Bool

-- Slots 0 and 1 are the built-in natural and integer types. An erased
-- object slot cannot supply a family parameter or a natural index.
private def objectAtom : Form → Bool
  | .atom (_+2) => true
  | _ => false

mutual
private def leaf (owner : Option (Form × Nat)) (atoms : GlobalNames) (families : Families) (names : Names) :
    Nat → List String → Parse (Form × List String)
  | 0, _ | _, [] => failure
  | n+1, "(" :: rest => do
    let (a,")" :: tail) ← form owner atoms families names n rest | failure
    return (a,tail)
  | n+1, s :: rest => do
    let i := (names.map Prod.fst).idxOf s
    if let some (_,role) := names[i]? then
      let .parameter arity := role | failure
      if arity == 0 then return (.bound i,rest)
      let mut args := []
      let mut tail := rest
      for _ in [:arity] do
        let (x,more) ← indexAtom names n tail
        args := x :: args
        tail := more
      return (.motive i args.reverse,tail)
    if ← inferred s then
      discover s (.parameter 0)
      return (.bound names.length,rest)
    let some s := atoms.resolve s | failure
    let key := (families.map Prod.fst).idxOf s
    if let some (_,params) := families[key]? then
      let mut app := Form.head key
      let mut tail := rest
      for param in params do
        match param with
        | .nat =>
          let (x,more) ← indexAtom names n tail
          app := .natArg app x
          tail := more
        | .ty =>
          -- An applied family in argument position needs parentheses.
          let hd :: _ := tail | failure
          let localHead := names.lookup hd
          if let some (.parameter (_+1)) := localHead then failure
          if localHead.isNone && (atoms.resolve hd).any (families.map Prod.fst).contains then
            guard (← inferred hd)
          let (t,more) ← leaf none atoms families names n tail
          app := .tyArg app t
          tail := more
      return (app,tail)
    guard (s ∈ atoms.names)
    return (.atom (atoms.names.idxOf s), rest)

private def form (owner : Option (Form × Nat)) (atoms : GlobalNames) (families : Families) (scope : Names)
    (fuel : Nat) (tokens : List String) : Parse (Form × List String) := do
  let some input := LFSyntax.telescope tokens | failure
  formCore owner atoms families scope fuel input

private def formCore (owner : Option (Form × Nat)) (atoms : GlobalNames) (families : Families) (scope : Names) :
    Nat → List String → Parse (Form × List String)
  | 0, _ => failure
  | n+1, "{" :: "0" :: rest => do
    let names := rest.takeWhile (· != ":")
    let ":" :: fields := rest.drop names.length | failure
    -- Retain the written visibility separately. The generated arm
    -- exposes every implicit constructor argument as a named field.
    let natural := (LFSyntax.natDomain fields).bind LFSyntax.implicitTail
    if owner.isSome && natural.isNone && (erasedDomain fields).isNone then
      guard (!names.isEmpty && names.length ≤ 256 && names.all LFSyntax.identifier)
      let (a,more) ← form none atoms families scope n fields
      let tail ← LFSyntax.implicitTail more
      guard (a ≠ .atom 0 ∧ fieldAllowed owner .zero a)
      let left ← remaining 256 a 32768
      guard (names.length * (32768-left) ≤ 32768)
      if let some d ← get then
        set (some { d with children := List.range' scope.length names.length ++ d.children })
      let locals := names.reverse.map (·,NameRole.proof)
      let (b,after) ← form owner atoms families (locals ++ scope) n tail
      let t := (List.range names.length).foldr (fun k t =>
        Form.arr true .zero (if k = 0 then a else a.lift k 0) t) b
      return (t,after)
    let (role,bind,tail) ← match natural with
      | some tail => do
        guard (← unbound scope "nat")
        pure (NameRole.index, Form.implicitNat,tail)
      | none => do
        let (arity,more) ← erasedDomain fields
        if arity > 0 then guard (← unbound scope "nat")
        let tail ← LFSyntax.implicitTail more
        pure (NameRole.parameter arity,bindKind true arity,tail)
    guard (!names.isEmpty && names.length ≤ 256 && names.all LFSyntax.identifier)
    let (b,after) ← form owner atoms families (names.reverse.map (·,role) ++ scope) n tail
    return (names.foldl (fun v _ => bind v) b,after)
  | n+1, input => do
    if let some (stop,q,names,fields) := LFSyntax.namedBinder input then
      guard (scope.length + names.length ≤ 256)
      if let some (arity,tail) := erasedDomain fields then
        guard (q = .zero)
        if arity > 0 then guard (← unbound scope "nat")
        let body ← LFSyntax.binderTail stop tail
        let locals := names.reverse.map (·,NameRole.parameter arity)
        let (b,after) ← form owner atoms families (locals ++ scope) n body
        return (names.foldl (fun v _ => bindKind false arity v) b,after)
      let (a,more) ← form none atoms families scope n fields
      let tail ← LFSyntax.binderTail stop more
      guard (fieldAllowed owner q a || (atoms.allowErased && owner.isNone && objectAtom a))
      let role := if a = .atom 0 then NameRole.index else .proof
      let locals := names.reverse.map (·,role)
      let left ← remaining 256 a 32768
      guard (names.length * (32768-left) ≤ 32768)
      let (b,after) ← form owner atoms families (locals ++ scope) n tail
      let t := (List.range names.length).foldr (fun k t =>
        Form.arr true q (if k = 0 then a else a.lift k 0) t) b
      return (t,after)
    let product := chain (leaf owner atoms families scope n) "&" .both
    let (a,more) ← chain product "+" (fun x y => .neg (.both (.neg x) (.neg y))) input
    match more with
    | op :: tail =>
      if op == "->" || op == "-o" then
        let (b,after) ← form owner atoms families (("",.proof)::scope) n tail
        return (.arr false (if op == "-o" then .one else .many) a b, after)
      return (a,more)
    | [] => failure
end

-- Resolve a type inside an existing mixed telescope, nearest name
-- first. Natural binders can occur in indices. Object binders shadow
-- globals and still count towards every raw de Bruijn offset.
def openForm (h : Header) (locals : List (String × Bool)) (tokens : List String) :
    Option (Form × List String) := do
  let names := locals.map fun (x,index) => (x,if index then NameRole.index else NameRole.proof)
  let (result,_) ← (form none ⟨h.atoms,some,false⟩ h.families names 260 tokens).run none
  return result

-- Only a declaration's leading {x y} -> groups prescribe an order.
-- A listed lowercase name shadows a global, even in argument position.
private def leading (input : List String) : Option (List String × List String) := do
  let mut listed := []
  let mut rest := input
  for _ in [:256] do
    let "{" :: more := rest | break
    let names := more.takeWhile LFSyntax.identifier
    let "}" :: "->" :: tail := more.drop names.length | break
    guard (!names.isEmpty && listed.length + names.length ≤ 256)
    for x in names do
      guard (x != "_" && !(listed.contains x))
      listed := x :: listed
    rest := tail
  return (listed,rest)

-- Only independent nat and type parameters are inferred. Require each
-- listed parameter to occur and append unlisted names by first use.
-- Replay with the complete telescope to obtain actual de Bruijn indices.
private def signatureForm (atoms : GlobalNames) (families : Families)
    (infer : Bool) (ty : List String) (owner : Option (Form × Nat) := none)
    (definitions : Bool := false) :
    Option (Form × List String × List Nat) := do
  let (listed,body) ← if infer then leading ty else some ([],ty)
  let ((a,tail),found) ← (form owner atoms families [] 260 body).run
    (if infer then some { listed } else none)
  guard (tail.head? == some ";" || (definitions && tail.head? == some "="))
  let some d := found | return (a,tail,[])
  let ordered ← listed.mapM fun x => do return (x,← d.found.lookup x)
  let params := d.found.filter (fun entry => !listed.contains entry.1) ++ ordered
  if params.isEmpty then return (a,tail,d.children)
  let _ ← remaining 256 a 32768
  let ((b,rest),_) ← (form owner atoms families params 260 body).run none
  let closed := params.foldl (fun body slot =>
    if slot.2 = .index then Form.implicitNat body else Form.all true body) b
  return (closed,rest,d.children.map (params.length + ·))

private def dataBlock (name : String) (head : Form) (params : List Parameter)
    (ctors : List (String × Form)) : Option DataBlock :=
  match h : simpleCase head params (ctors.map Prod.snd) with
  | none => none
  | some t => some {name,head,params,ctors,caseType := t,checked := h}

private abbrev Marks := List (Nat × List Nat)

-- The slot is assigned before declaring this name. Keep the written
-- body separate from the header's type and declaration history.
structure SourceBody where
  slot : Nat
  name : String
  tokens : List String

-- Keep the source budget and the generated data history across files.
-- Names and written bodies below belong to the current file only.
structure SignaturePrefix where
  atoms : List String := ["int","nat"]
  families : Families := []
  registry : Registry := Registry.empty
  budget : Nat := 32768
  count : Nat := 0

def SignaturePrefix.header (p : SignaturePrefix) (name : String) (goal : Form) : Header :=
  ⟨p.atoms.reverse,p.families.reverse,p.registry.objects.reverse,name,goal,
    p.registry.blocks.reverse,p.registry.history⟩

structure Segment where
  state : SignaturePrefix
  names : Std.HashSet String
  defs : List SourceBody
  marks : List (Nat × List Nat)
  target : Option (String × Form)

-- The source reader already checks every declaration as a local
-- constant. Keep those facts through the two loops for name readback.
private abbrev FileNames := {ns : Std.HashSet String //
  ∀ x ∈ ns, LFSyntax.constantName x = true}

private def FileNames.add (names : FileNames) (x : String)
    (ok : LFSyntax.constantName x = true) : FileNames :=
  ⟨names.val.insert x,by
    intro y hit
    rcases Std.HashSet.mem_insert.mp hit with new|old
    · exact beq_iff_eq.mp new ▸ ok
    · exact names.property y old⟩

@[inline] private def localName (count : Nat) (names : FileNames) (x : String) :
    Option (PLift (LFSyntax.constantName x = true)) := do
  guard (count + names.val.size < 4096)
  if h : LFSyntax.constantName x then
    guard (!names.val.contains x)
    return ⟨h⟩
  failure

private theorem generatedName {x : String} (ok : LFSyntax.constantName x = true)
    (mode : Eliminators.Rule) : LFSyntax.constantName (x ++ operatorSuffix mode) = true := by
  obtain ⟨a,b,c⟩ := LFReference.generated ok
  cases mode <;> assumption

private def NamedTarget (qualifier : String) (target : Option (String × Form)) :=
  ∀ x t, target = some (x,t) → ∃ y, LFSyntax.constantName y = true ∧ x = qualifier ++ y

private def scanSegment (subject definitions dataOnly : Bool) (tokens : List String)
    (prior : SignaturePrefix) (qualifier : String) (resolve : String → Option String)
    (allowErased : Bool := false) :
    Option {r : Segment // (∀ x ∈ r.names, LFSyntax.constantName x = true) ∧
      NamedTarget qualifier r.target} := do
  let mut target : {t : Option (String × Form) // NamedTarget qualifier t} := ⟨none,by simp [NamedTarget]⟩
  let mut marks : Marks := []
  let mut bodies := []
  let mut input := tokens
  let mut names : FileNames := ⟨∅,by simp⟩
  let mut atoms := prior.atoms
  let mut registry := prior.registry
  let mut families := prior.families
  let mut budget := prior.budget
  for _ in [:4096] do
    let s :: rest := input | break
    let goal := s == "%synth"
    let block := s == "%data"
    guard (!dataOnly || block || goal)
    let short :: ":" :: ty := if goal || block then rest else input | failure
    let ⟨shortOK⟩ ← localName prior.count names short
    names := names.add short shortOK
    let name := qualifier ++ short
    if let some (params,sep :: tail) := kind 256 ty then
      guard (sep = if block then "where" else ";")
      guard (!goal)
      let head := if params.isEmpty then Form.atom atoms.length else Form.head families.length
      if params.isEmpty then atoms := name :: atoms
      else families := (name,params) :: families
      input := tail
      if block then
        -- Reserve all three names. The ordinary product is a source
        -- object. Only a checked use can activate a projected case.
        for mode in Eliminators.Rule.simple :: indexedModes do
          let generated := short ++ operatorSuffix mode
          guard (prior.count + names.val.size < 4096 ∧ generated ∉ names.val)
          names := names.add generated (generatedName shortOK mode)
        let mut ctors := []
        for _ in [:256] do
          if input.head? == some "<dedent>" then break
          let ctor :: ":" :: fields := input | failure
          let ⟨ctorOK⟩ ← localName prior.count names ctor
          names := names.add ctor ctorOK
          let owner := if subject then some (head,params.length) else none
          let (t,";" :: after,hidden) ← signatureForm ⟨atoms.reverse,resolve,false⟩ families.reverse true fields owner | failure
          if !hidden.isEmpty then
            marks := (registry.objects.length + ctors.length,hidden) :: marks
          budget ← remaining 256 t budget
          ctors := (qualifier ++ ctor,t) :: ctors
          input := after
        let "<dedent>" :: ";" :: after := input | failure
        let d ← dataBlock name head params ctors.reverse
        budget ← remaining 256 d.caseType budget
        registry ← registry.install d
        input := after
    else
      guard (!block)
      let (a,tail,_) ← signatureForm ⟨atoms.reverse,resolve,allowErased⟩ families.reverse (!goal && !definitions) ty
        (definitions:=definitions && !goal)
      budget ← remaining 256 a budget
      if goal then
        guard (tail == [";"])
        target := ⟨some (name,a),by
          intro x t found
          cases found
          exact ⟨short,shortOK,rfl⟩⟩
        input := []
        break
      match tail with
      | "=" :: rhs =>
        guard definitions
        let tokens := rhs.takeWhile (· != ";")
        let ";" :: after := rhs.drop tokens.length | failure
        guard (!tokens.isEmpty && !tokens.contains "=")
        bodies := ⟨registry.objects.length,name,tokens⟩ :: bodies
        input := after
      | ";" :: after => input := after
      | _ => failure
      registry := registry.declare name a
  guard input.isEmpty
  return ⟨⟨⟨atoms,families,registry,budget,prior.count+names.val.size⟩,names.val,bodies.reverse,
    marks,target.val⟩,names.property,target.property⟩

def readSegment (subject definitions dataOnly : Bool) (tokens : List String)
    (prior : SignaturePrefix := {}) (qualifier : String := "")
    (resolve : String → Option String := some) : Option Segment :=
  (scanSegment subject definitions dataOnly tokens prior qualifier resolve).map Subtype.val

theorem readSegment_names {subject definitions dataOnly tokens prior qualifier resolve r}
    (hit : readSegment subject definitions dataOnly tokens prior qualifier resolve = some r) :
    (∀ x ∈ r.names, LFSyntax.constantName x = true) ∧
    ∀ x t, r.target = some (x,t) → ∃ y, LFSyntax.constantName y = true ∧ x = qualifier ++ y := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact p.property

#print axioms readSegment_names

private theorem scanSegment_empty {subject definitions dataOnly allowErased : Bool} {prior : SignaturePrefix}
    {qualifier : String} {resolve : String → Option String} :
    (scanSegment subject definitions dataOnly [] prior qualifier resolve allowErased).map Subtype.val =
      some ⟨prior,∅,[],[],none⟩ := by
  unfold scanSegment
  dsimp only
  rw [Std.Range.forIn_eq_forIn_range']
  rfl

theorem readSegment_empty {subject definitions dataOnly : Bool} {prior : SignaturePrefix}
    {qualifier : String} {resolve : String → Option String} :
    readSegment subject definitions dataOnly [] prior qualifier resolve =
      some ⟨prior,∅,[],[],none⟩ := scanSegment_empty

private def declarations (subject definitions dataOnly : Bool) (tokens : List String) :
    Option ((Header × Marks × List SourceBody) × Std.HashSet String × Nat) := do
  -- Keep all constructor and subject declarations on their existing
  -- owner checks, including ordinary declarations in a mixed file.
  let allowErased := !subject && !definitions && !dataOnly && !tokens.contains "%data"
  let r ← (scanSegment subject definitions dataOnly tokens {} "" some allowErased).map Subtype.val
  let some (name,goal) := r.target | failure
  return ((r.state.header name goal,r.marks,r.defs),r.names,r.state.budget)

private def parseHeader (subject definitions : Bool) (src : String) :
    Option (Header × Marks × List SourceBody) := do
  guard (src.utf8ByteSize ≤ 262144)
  return (← declarations subject definitions false (LFSyntax.tokens src)).1

-- Reuse the ordinary data and goal reader, including the generated
-- operator names and the budget already charged for their types.
def dataGoal (tokens : List String) : Option (Header × Std.HashSet String × Nat) := do
  let ((h,_,_),names,budget) ← declarations false false true tokens
  return (h,names,budget)

-- A method signature is open in exactly one type variable. This is
-- the same domain reader as for declarations, without generalization.
def classField (h : Header) (param : String) (tokens : List String)
    (resolve : String → Option String := some) :
    Option (Form × List String) := do
  let ((t,";" :: rest),_) ←
    (form none ⟨h.atoms,resolve,false⟩ h.families [(param,.parameter 0)] 260 tokens).run none | failure
  return (t,rest)

def header (src : String) : Option Header := (parseHeader false false src).map Prod.fst

-- Scanning an empty file cannot supply a target, independently of
-- which ordinary object binders the reader admits.
theorem header_empty : header "" = none := by
  have empty : LFSyntax.tokens "" = [] := rfl
  simp only [header,parseHeader,empty,declarations,scanSegment_empty]
  rfl

def definedHeader (src : String) : Option (Header × List SourceBody) := do
  let (h,_,bodies) ← parseHeader false true src
  return (h,bodies)

-- In a full LF graph the constructor type distinguishes an implicit
-- object from a named erased one. Validate each recorded offset at
-- the corresponding source slot after inference and registration.
def Marked (h : Header) (slot i : Nat) : Prop :=
  ∃ d ∈ h.data, ∃ j name f a xs, slot = d.first+j ∧
    d.ctors[j]? = some (name,f) ∧ h.objects[slot]? = some (name,f) ∧
    (Eliminators.telescope f.dataRaw).1[i]? = some (.zero,a) ∧
    Eliminators.direct d.family.id a = some xs

private def marked (h : Header) (slot i : Nat) : Bool :=
  h.data.any fun d =>
    let j := slot - d.first
    decide (d.first ≤ slot) && d.ctors[j]?.any fun ctor =>
      (Eliminators.telescope ctor.2.dataRaw).1[i]?.any fun b =>
        b.1 == .zero && (Eliminators.direct d.family.id b.2).isSome

private theorem marked_ok {h slot i} (ok : marked h slot i) : Marked h slot i := by
  simp only [marked,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,
    beq_iff_eq,Option.isSome_iff_exists] at ok
  obtain ⟨d,mem,bound,⟨name,f⟩,hit,⟨q,a⟩,field,grade,xs,ready⟩ := ok
  have entry := (h.history.slots _ mem).ctorAt hit
  rw [Nat.add_sub_cancel' bound] at entry
  change q = .zero at grade
  subst q
  exact ⟨d,mem,_,name,f,a,xs,(Nat.add_sub_cancel' bound).symm,hit,entry,field,ready⟩

structure SubjectHeader extends Header where
  children : List (Nat × List Nat)
  valid : ∀ r ∈ children, ∀ i ∈ r.2, Marked toHeader r.1 i

def SubjectHeader.implicitAt (h : SubjectHeader) (slot : Nat) :=
  ((h.children.find? (·.1 == slot)).map Prod.snd).getD []

theorem SubjectHeader.at_slot {h : SubjectHeader} {slot i}
    (hit : i ∈ h.implicitAt slot) : Marked h.toHeader slot i := by
  unfold implicitAt at hit
  cases eq : h.children.find? (·.1 == slot) with
  | none => simp [eq] at hit
  | some e =>
    have bound : e.1 = slot := by simpa using List.find?_some eq
    exact bound ▸ h.valid e (List.mem_of_find?_eq_some eq) i (by simpa [eq] using hit)

def subjectHeader (src : String) : Option SubjectHeader := do
  let (h,marks,_) ← parseHeader true false src
  if ok : marks.all (fun r => r.2.all (marked h r.1)) then
    return ⟨h,marks,fun r atRow i atField =>
      marked_ok (List.all_eq_true.mp (List.all_eq_true.mp ok r atRow) i atField)⟩
  failure

#print axioms SubjectHeader.at_slot
#print axioms ordinary_field
#print axioms DataBlock.erased_child

private def checked (a : Form) : Option Checked :=
  match h : a.raw.bind (Explicit.readTy []) with
  | none => none
  | some t => some ⟨a,t,h⟩

def core (s : Header) : Option Signature := do
  guard (!s.indexed)
  return ⟨s,← s.objects.mapM fun p => checked p.2,← checked s.target⟩

def signature (src : String) := (header src).bind core

theorem core_slot {s sig} {i : Nat} {obj : String × Form} {t} (ok : core s = some sig)
    (atObj : s.objects[i]? = some obj) (atTy : sig.globals[i]? = some t) :
    obj.2.raw.bind (Explicit.readTy []) = some t := by
  simp [core,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,done,_,_,rfl⟩ := ok
  obtain ⟨c,read,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ atTy)
  obtain ⟨_,hit,same⟩ := mapped_slot done atObj
  obtain rfl := Option.some.inj (same.symm.trans read)
  unfold checked at hit
  split at hit <;> cases hit
  assumption

-- A graph supplies a full dependent product. The source must independently
-- generate both that product and the event interpretation of its motive.
structure Projection where
  owner : DataBlock
  mode : Eliminators.Rule
  slot : Nat
  raw : Explicit.Raw
  form : Form
  exact : raw = Eliminators.generated owner.family mode
  checked : owner.projected mode = some form

private def Header.operators (s : Header) :=
  s.data.flatMap fun d => indexedModes.map (d,·)

private theorem Header.operator_mem {s : Header} {d m} :
    (d,m) ∈ s.operators ↔ d ∈ s.data ∧ m ∈ indexedModes := by
  simp [operators]

def Header.projections (s : Header) : Objects :=
  s.operators.filterMap fun (d,m) => (d.projected m).map fun t => (d.operatorName m,t)

theorem Header.projection_owner {s : Header} {entry} (hit : entry ∈ s.projections) :
    ∃ d ∈ s.data, ∃ m ∈ indexedModes, ∃ t,
      d.projected m = some t ∧ entry = (d.operatorName m,t) := by
  obtain ⟨⟨d,m⟩,op,found⟩ := List.mem_filterMap.mp hit
  obtain ⟨mem,active⟩ := operator_mem.mp op
  obtain ⟨t,actual,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨d,mem,m,active,t,actual,rfl⟩

private def Header.certify (s : Header) (name : String) (raw : Explicit.Raw)
    (form : Form) : Option Projection := do
  let (d,m) ← s.operators.find? fun (d,m) => d.operatorName m == name
  if valid : raw = Eliminators.generated d.family m ∧ d.projected m = some form then
    let i ← s.projections.idxOf? (name,form)
    return ⟨d,m,s.objects.length+i,raw,form,valid.1,valid.2⟩
  else failure

-- The subject is the final, erased argument of the motive. Count
-- each preceding natural as the kind is rebuilt from right to left.
private inductive Piece where
  | motive (arity : Nat) (domain : Form)
  | product (raw : Explicit.Raw) (form : Form)

-- Keep the two facts needed across views of a cell. The proof fields
-- erase when compiled and impose no additional checks on input.
protected inductive Decl where
  | universe
  | piece (part : Piece) (ordinary : Option Form)
  | projected (p : Projection)
  | kind (params : List Parameter)
  | pending (f : Form) (params : List Parameter)
  | operator (add : Bool)
  | operand (add : Bool) (x : Index.Ix)
  | natural (x : Index.Ix) (bound : ∀ n, x = .lit n → n < 2^256)
  | ty (t : Form)
  | code (node : Node)
  | ambiguous (node : Node) (candidate : Form) (app : ∃ i j, node = .app i j)

open No.EventText (Decl)

structure Cell where
  decl : Decl
  refs : List Nat := []
  size : Nat := 1
  depth : Nat := 1

-- A variable applied to another variable can denote a unary motive,
-- or a nullary case motive applied to its erased subject. Preserve the
-- ordinary interpretation through surrounding products and pairs too.
def Cell.ordinary (c : Cell) :=
  match c.decl with
  | .piece _ (some f) => Decl.ty f
  | d => d

private def Cell.form : Cell → Option Form
  | ⟨.ty t,_,_,_⟩ | ⟨.ambiguous _ t _,_,_,_⟩ | ⟨.piece _ (some t),_,_,_⟩ => some t
  | ⟨.code (.var i),_,_,_⟩ => some (.bound i)
  | _ => none

private def Cell.index : Cell → Option Index.Ix
  | ⟨.natural x _,_,_,_⟩ => some x
  | ⟨.code (.var i),_,_,_⟩ => some (.var i)
  | _ => none

def Cell.term : Cell → Bool
  | ⟨.code _,_,_,_⟩ | ⟨.ambiguous ..,_,_,_⟩ | ⟨.natural (.lit _) _,_,_,_⟩ => true
  | _ => false

private def child (cells : Array Cell) (i : Nat) := cells[i-1]?

-- Generated branch conclusions mention their own fully applied
-- constructor. Every field in that application is a bound variable.
private def constructor (cells : Array Cell) : Nat → Nat → Option Explicit.Raw
  | 0,_ => none
  | n+1,i => do
    match (← child cells i).decl with
    | .code (.global j) => return .atom (objectKey j)
    | .code (.var j) => return .var j
    | .code (.app l r) =>
      let .code (.var j) := (← child cells r).decl | failure
      return .app (← constructor cells n l) (.var j)
    | _ => failure

-- Reconstruct natural spines only inside a generated declaration.
-- A user motive has no erased subject. Its arity follows its kind.
private def motiveSpine (cells : Array Cell) : Nat → Nat → List Index.Ix → Option Form
  | 0,_,_ => none
  | n+1,i,xs => do
    match (← child cells i).decl with
    | .code (.var k) => return .motive k xs
    | .code (.app l r) | .ambiguous (.app l r) _ _ =>
      motiveSpine cells n l ((← (← child cells r).index) :: xs)
    | _ => failure

-- In the projected type only the last, erased subject application
-- disappears. Preserve its unprojected syntax until declaration check.
private def part (cells : Array Cell) (c : Cell) : Option (Explicit.Raw × Form) := do
  match c.decl with
  | .piece (.product raw form) _ => return (raw,form)
  | .code (.app i j) | .ambiguous (.app i j) _ _ =>
    let p ← motiveSpine cells 256 i []
    return (.app p.dataRaw (← constructor cells 256 j),p)
  | _ => failure

private def dependentBinder (cells : Array Cell) (kind q : String) (a b : Cell) :
    Option Piece := do
  match kind,q,a.decl,b.decl with
  | "arrow","0",.ty t,.universe => return .motive 0 t
  | "pi","0",.ty (.atom 0),.piece (.motive n t) _ => return .motive (n+1) t
  | _,_,_,_ =>
    let (body,p) ← part cells b
    let (grade,domain,form) ← match kind,q,a.decl with
      | "pi","0",.piece (.motive n t) _ =>
        let args := List.replicate n (Grade.zero,Explicit.Raw.nat)
        pure (Grade.zero,Eliminators.products (args ++ [(.zero,t.dataRaw)]) .universe,
          Form.allMotive false n p)
      | "pi","0",.kind ps => do
        guard (ps.all (· == .nat))
        pure (.zero,motiveKind ps.length,.allMotive false ps.length p)
      | "pi","0",.universe => pure (.zero,.universe,.all false p)
      | "implicit","0",.ty (.atom 0) => pure (.zero,.nat,.implicitNat p)
      | "pi","0",.ty t =>
        -- A recursive domain can be a bare type or a saturated family.
        -- Certification checks the exact head, indices and grade.
        pure (.zero,t.dataRaw,.arr true .zero t p)
      | "arrow",_,_ => do
        let (raw,t) ← part cells a
        let grade ← quantity q
        pure (grade,raw,.arr false grade t p)
      | "pi",_,_ => do
        let t ← a.form
        let g ← quantity q
        pure (g,t.dataRaw,.arr true g t p)
      | _,_,_ => failure
    return .product (.pi grade domain body) form

private def ordinaryBinder (allowErased : Bool) (kind q : String) (a b : Cell) : Option Form := do
  match kind,q,a.decl with
  | "pi","0",.kind ps | "implicit","0",.kind ps =>
    guard (ps.all (· == .nat))
    return .allMotive (kind == "implicit") ps.length (← b.form)
  | "pi","0",.universe | "implicit","0",.universe =>
    return .all (kind == "implicit") (← b.form)
  | "implicit","0",.ty (.atom 0) => return .implicitNat (← b.form)
  | "pi","0",.ty (.atom 0) => return .arr true .zero (.atom 0) (← b.form)
  | "pi","0",.ty t => do
    guard (allowErased && objectAtom t)
    return .arr true .zero t (← b.form)
  | _,_,_ =>
    guard (kind == "arrow" || kind == "pi")
    return .arr (kind == "pi") (← quantity q) (← a.form) (← b.form)

private def dependentPair (cells : Array Cell) (a b : Cell) : Option Piece := do
  let (l,x) ← part cells a
  let (r,y) ← part cells b
  return .product (.both l r) (.both x y)

-- A local application may be a proof in one scope and a motive in
-- another. Retain each natural prefix until its use resolves the head.
private def motiveApp : Decl → Option Index.Ix → Option Form
  | .code (.var i), some x => some (.motive i [x])
  | .ambiguous _ (.motive i xs) _, some x => some (.motive i (xs ++ [x]))
  | _, _ => none

-- An application of a family is a type only after exhausting the
-- declared telescope. No bare kind or unsaturated prefix is an object.
protected def apply (a b : Cell) (i j : Nat) : Option Decl := do
  match a.decl with
  | .pending f (arg::rest) =>
    let t ← match arg with
      | .nat => do pure (Form.natArg f (← b.index))
      | .ty => do pure (Form.tyArg f (← b.form))
    return if rest.isEmpty then .ty t else .pending t rest
  | .projected _ =>
    let .code (.lam _) := b.decl | failure
    return .code (.app i j)
  | .operator add => return .operand add (← b.index)
  | .operand add x =>
    let y ← b.index
    return .natural (if add then .add x y else .mul x y) (by split <;> simp)
  | .code _ | .ambiguous .. =>
    guard (b.term || b.form.isSome || b.index.isSome)
    if let some t := motiveApp a.decl b.index then
      return .ambiguous (.app i j) t ⟨i,j,rfl⟩
    return .code (.app i j)
  | _ => failure

open No.EventText (apply)

-- Only the source supplies constructor order, count and generated arity.
-- Compare the exact suffix, including its absence on an ordinary declaration.
def Header.metadata (s : Header) : Std.HashMap String (List String) := Id.run do
  let mut entries := ∅
  for b in s.data do
    let count := toString b.ctors.length
    for (ctor,i) in b.ctors.zipIdx do
      entries := entries.insert ctor.1 ["constructor",toString i,count]
    let modes := if b.params.all (· == .nat) then indexedModes else []
    for mode in Eliminators.Rule.simple :: modes do
      entries := entries.insert (b.operatorName mode) ["eliminator",toString (b.params.length+1)]
  return entries

abbrev CellReader := Header → Std.HashMap String (List String) →
  Array Cell → List String → Option Cell

def cell (s : Header) (metadata : Std.HashMap String (List String))
    (cells : Array Cell) (fields : List String) : Option Cell := do
  let get := fun x => do
    let i ← number x
    let a ← cells[i]?
    pure (i+1,a)
  match fields with
  | ["type"] => return { decl := .universe }
  | "const" :: name :: x :: info =>
    guard (metadata.getD name [] = info)
    let (i,a) ← get x
    match a.ordinary with
    | .piece (.product raw form) _ =>
      return ⟨.projected (← s.certify name raw form),[i],1,1⟩
    | .universe =>
      guard (name ∈ s.atoms)
      return ⟨.ty (.atom (s.atoms.idxOf name)),[i],2,2⟩
    | .kind params =>
      let index := (s.families.map Prod.fst).idxOf name
      guard (s.families[index]? = some (name,params))
      return ⟨.pending (.head index) params,[i],1,1⟩
    | .ty t =>
      if name == "add" || name == "mul" then
        guard (t = .arr false .one (.atom 0) (.arr false .one (.atom 0) (.atom 0)))
        return ⟨.operator (name == "add"),[i],1,1⟩
      let index := (s.objects.map Prod.fst).idxOf name
      guard (s.objects[index]? = some (name,t))
      return ⟨.code (.global index),[i],1,1⟩
    | _ => failure
  | ["cases",x,y,z] =>
    let (i,scrut) ← get x
    let (j,left) ← get y
    let (k,right) ← get z
    guard (scrut.term && left.term && right.term)
    return ⟨.code (.cases i j k),[i,j,k],scrut.size+left.size+right.size+1,
      max scrut.depth (max left.depth right.depth)+1⟩
  | [kind,q,x,y] =>
    let (i,a) ← get x
    let (j,b) ← get y
    if let some t := dependentBinder cells kind q a b then
      return ⟨.piece t (ordinaryBinder s.data.isEmpty kind q a b),[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
    let out ← match kind,q,a.decl,b.decl with
      | "arrow", "w", .ty (.atom 0), .universe => some (Decl.kind [.nat])
      | "arrow", "w", .ty (.atom 0), .kind ps => some (.kind (.nat::ps))
      | "arrow", "0", .universe, .universe => some (.kind [.ty])
      | "arrow", "0", .universe, .kind ps => some (.kind (.ty::ps))
      | _,_,_,_ => do pure (.ty (← ordinaryBinder s.data.isEmpty kind q a b))
    return ⟨out,[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
  | [kind,x,y] =>
    let (i,a) ← get x
    let (j,b) ← get y
    let decl ← match kind with
      | "with" =>
        match dependentPair cells a b with
        | some t => pure (Decl.piece t (do return .both (← a.form) (← b.form)))
        | none => do pure (Decl.ty (.both (← a.form) (← b.form)))
      | "app" => apply a b i j
      | "pair" => do
        guard (a.term && b.term)
        pure (.code (.pair i j))
      | _ => none
    return ⟨decl,[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
  | ["num",x] =>
    match h : literal x with
    | none => failure
    | some n => return { decl := .natural (.lit n) (by
        intro m eq
        cases eq
        exact literal_bound h) }
  | ["var",x] => return { decl := .code (.var (← number x)) }
  | ["not",x] =>
    let (i,a) ← get x
    return ⟨.ty (.neg (← a.form)),[i],a.size+1,a.depth+1⟩
  | [kind,x] =>
    let (i,a) ← get x
    guard (a.term || (kind == "lam" && a.form.isSome))
    let node ← match kind with
      | "lam" => some (Node.lam i)
      | "fst" => some (.proj true i)
      | "snd" => some (.proj false i)
      | "inl" => some (.inj true i)
      | "inr" => some (.inj false i)
      | _ => none
    return ⟨.code node,[i],a.size+1,a.depth+1⟩
  | _ => failure

structure Graph where
  code : Nat → Option Node
  atom : Nat → Option Ty
  typeForm : Nat → Option Form
  family : Nat → Option (Nat × List Parameter)
  index : Nat → Option Index.Ix
  root : Nat
  indexed : Bool
  objects : List Nat := []
  projection : Nat → Option Projection := fun _ => none

def Graph.dependent (g : Graph) (i : Nat) := (g.projection i).isSome

-- Extra slots have no source syntax as ordinary constants. They are
-- available only in the event interpretation of a dependent graph.
def Header.extra (s : Header) (g : Graph) : Objects :=
  if g.objects.any fun i => decide (s.objects.length ≤ i) then s.projections else []

def Graph.statement (g : Graph) (s : Signature) : Statement :=
  ⟨s.globals,g.code,s.target.ty,g.root,fun i => (g.typeForm i).bind Form.raw⟩

def readCells (s : Header) (text : String) (decode : CellReader := cell) :
    Option (Array Cell × Nat × Bool) := do
  let footer :: body := (← tableBody "NO-LF-1" text 262144).reverse | failure
  let ["bind",name,goal,term] := footer.splitOn " " | failure
  guard (s.name == name)
  let metadata := s.metadata
  let mut cells : Array Cell := #[]
  let mut indexed := s.indexed
  let mut seen : Std.HashSet String := ∅
  for line in body.reverse do
    guard (cells.size < 16384 && !(seen.contains line))
    seen := seen.insert line
    let c ← decode s metadata cells (line.splitOn " ")
    guard (c.depth ≤ 256 ∧ c.size ≤ 32768)
    match c.decl with
    | .natural .. | .pending .. | .projected .. => indexed := true
    | .ty f | .piece _ (some f) => if f.indexed then indexed := true
    | _ => pure ()
    cells := cells.push c
  let a ← number goal
  let t ← number term
  let .ty target := (← cells[a]?).ordinary | failure
  guard (← cells[t]?).term
  guard (target = s.target ∧ postorder (cells.map fun c => ⟨c.refs,true⟩) [a+1,t+1])
  return (cells,t,indexed)

-- The graph addresses are one-based. Both projections read the same
-- declaration, even when a row has more than one interpretation.
def atCell (cells : Array Cell) (i : Nat) : Option Cell := do
  guard (0 < i)
  cells[i-1]?

def Cell.code (c : Cell) : Option Node :=
  match c.decl with
  | .code n | .ambiguous n .. => some n
  | .projected p => some (.global p.slot)
  | _ => none

def Cell.object? (c : Cell) : Option Nat := do
  let .global i ← c.code | failure
  return i

protected def project (cells : Array Cell) (t : Nat) (indexed : Bool) : Graph :=
  let code i := (atCell cells i).bind Cell.code
  let atom := fun i => do
    let .ty (.atom n) := (← atCell cells i).decl | failure
    pure (Ty.atom n)
  let typeForm := fun i => do
    let f ← (← atCell cells i).form
    guard f.supported
    pure f
  let family := fun i => do
    let .pending (.head p) ps := (← atCell cells i).decl | failure
    pure (p,ps)
  let index i := (atCell cells i).bind Cell.index
  let projection := fun i => do
    let .projected p := (← atCell cells i).decl | failure
    return p
  ⟨code,atom,typeForm,family,index,t+1,indexed,cells.toList.filterMap Cell.object?,projection⟩

open No.EventText (project)

def readGraph (s : Header) (text : String) : Option Graph :=
  (readCells s text).map fun (cells,t,indexed) => project cells t indexed

-- A definition uses the ordinary constant decoder for its declaration.
-- The body is an additional declaration edge, never a term child of a
-- global occurrence. Only the definition-specific entry point can use it.
private def definitionCell (name : String) (slot : Nat) : CellReader := fun s metadata cells row =>
  match row with
  | "def" :: fields => do
    let [who,ty,body] := fields | failure
    guard (who = name)
    let c ← cell s metadata cells ["const",who,ty]
    let .code (.global k) := c.decl | failure
    guard (k = slot)
    let j ← number body
    guard (← cells[j]?).term
    return { c with refs := c.refs ++ [j+1] }
  | "const" :: who :: _ => do
    guard (who ≠ name)
    cell s metadata cells row
  | _ => cell s metadata cells row

-- Each named definition gets its original graph address and the
-- separate edge to its body. A const cannot stand for a definition.
structure BodySite where
  slot : Nat
  node : Nat
  body : Nat

private def definedCell (defs : Std.HashMap String Nat) : CellReader := fun s metadata cells row =>
  match row with
  | "def" :: name :: _ => do
    definitionCell name (← defs[name]?) s metadata cells row
  | "const" :: name :: _ => do
    guard (!defs.contains name)
    cell s metadata cells row
  | _ => cell s metadata cells row

def definedGraph (s : Header) (defs : List SourceBody) (text : String) :
    Option (Graph × List BodySite) := do
  let table := Std.HashMap.ofList (defs.map fun d => (d.name,d.slot))
  let (cells,t,indexed) ← readCells s text (definedCell table)
  let g := project cells t indexed
  guard g.objects.Nodup
  let sites := cells.toList.zipIdx.filterMap fun (c,i) => do
    let slot ← c.object?
    let [_,body] := c.refs | failure
    return BodySite.mk slot (i+1) body
  return (g,sites)

-- A declaration-aware reader can retain the original graph addresses
-- while exposing only its checked term subgraphs. An omitted row has
-- no code, object, type, family or index in the result. Reject every
-- ordinary edge into omitted syntax, including erased arguments.
inductive TermRow where
  | omitted
  | object (slot : Nat)
  | syntaxRow (fields : List String)

def termGraph (s : Header) (rows : Array TermRow) (roots : List Nat) (t : Nat) :
    Option Graph := do
  let metadata := s.metadata
  let live := fun i => match rows[i-1]? with
    | some (.syntaxRow _) | some (.object _) => i > 0
    | _ => false
  guard ((t::roots).all live)
  let mut cells := #[]
  for r in rows do
    let c ← match r with
      | .omitted => pure ({decl := .universe} : Cell)
      | .object k => do
        guard (k < s.objects.length)
        pure {decl := .code (.global k)}
      | .syntaxRow fields => do
        let c ← cell s metadata cells fields
        guard (c.refs.all live)
        pure c
    guard (c.depth ≤ 256 ∧ c.size ≤ 32768)
    cells := cells.push c
  for i in t::roots do guard (← atCell cells i).term
  let g := project cells (t-1) true
  guard g.objects.Nodup
  return g

private theorem object_iff (c : Cell) (k : Nat) :
    c.object? = some k ↔ c.code = some (.global k) := by
  cases hit : c.code with
  | none => simp [Cell.object?,hit]
  | some n => cases n <;> simp [Cell.object?,hit]

private def locations (cells : Array Cell) (slot : Nat) :=
  (List.range cells.size).filter fun i => (cells[i]?.bind Cell.object?) == some slot

private theorem location_iff {cells : Array Cell} {slot i t indexed} :
    i ∈ locations cells slot ↔ (project cells t indexed).code (i+1) = some (.global slot) := by
  simp [locations,project,atCell,guard,Option.bind_eq_some_iff,object_iff]
  intro c hit _
  exact (Array.getElem?_eq_some_iff.mp hit).choose

-- Declaration rows and their references share the exact ordinary
-- graph decoder. Keep the private cells opaque to consumers. Positions
-- index zero-based rows, while graph addresses start at one.
structure DeclarationRows where
  graph : Graph
  positions : List Nat
  refs : Nat → Option (List Nat)

def readDeclarationRows (s : Header) (name : String) (slot : Nat) (text : String) :
    Option DeclarationRows := do
  let (declared,_) ← s.objects[slot]?
  guard (declared = name ∧ (s.objects.map Prod.fst).count name = 1)
  let (cells,t,indexed) ← readCells s text (definitionCell name slot)
  return ⟨project cells t indexed,locations cells slot,fun i => cells[i]?.map Cell.refs⟩

private theorem declaration_parsed {s name slot dag rows}
    (ok : readDeclarationRows s name slot dag = some rows) :
    (∃ ty, s.objects[slot]? = some (name,ty)) ∧ ∃ cells t indexed,
      readCells s dag (definitionCell name slot) = some (cells,t,indexed) ∧
      rows = ⟨project cells t indexed,locations cells slot,fun i => cells[i]?.map Cell.refs⟩ := by
  simp only [readDeclarationRows,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨who,ty⟩,atSlot,_,same,⟨cells,t,indexed⟩,ready,eq⟩ := ok
  have nameEq : who = name := by simp [guard] at same; exact same.1
  subst who
  exact ⟨⟨ty,atSlot⟩,cells,t,indexed,ready,(Option.some.inj eq).symm⟩

theorem declaration_positions {s name slot dag rows}
    (ok : readDeclarationRows s name slot dag = some rows) :
    (∃ ty, s.objects[slot]? = some (name,ty)) ∧ rows.graph.code 0 = none ∧
      ∀ i, i ∈ rows.positions ↔ rows.graph.code (i+1) = some (.global slot) := by
  obtain ⟨declared,cells,t,indexed,_,rfl⟩ := declaration_parsed ok
  exact ⟨declared,rfl,fun _ => location_iff⟩

-- Term descent includes the argument of an application even when it
-- denotes a type or index. A global's declaration is never a subterm.
def nodeChildren : Node → List Nat
  | .var _ | .global _ => []
  | .lam i | .proj _ i | .inj _ i => [i]
  | .app i j | .pair i j => [i,j]
  | .cases i j k => [i,j,k]

-- A shared application is an actual motive prefix followed by an
-- index. Keep the exact raw application, since the same address can
-- be read as code in another scope.
@[simp] private def Shared (cells : Array Cell) : Decl → Prop
  | .ambiguous (.app i j) candidate _ =>
    ∃ a f, atCell cells i = some a ∧ a.form = some f ∧ f.supported ∧
      ∃ b x, atCell cells j = some b ∧ b.index = some x ∧
        candidate.dataRaw = .app f.dataRaw (indexRaw x)
  | _ => True

private def Descends (cells : Array Cell) (c : Cell) : Prop :=
  0 < c.depth ∧ Shared cells c.decl ∧ ∀ n, c.code = some n → ∀ i ∈ nodeChildren n,
    ∃ a, atCell cells i = some a ∧ a.depth < c.depth

private theorem read_ref {cells : Array Cell} {x : String} {p : Nat × Cell}
    (ok : (do let i ← number x
              let a ← cells[i]?
              pure (i+1,a)) = some p) : atCell cells p.1 = some p.2 := by
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := Option.some.inj eq
  simpa [atCell,guard] using hit

private theorem shared_app {cells a b i j f}
    (left : atCell cells i = some a) (right : atCell cells j = some b)
    (ok : motiveApp a.decl b.index = some f) :
    Shared cells (.ambiguous (.app i j) f ⟨i,j,rfl⟩) := by
  unfold motiveApp at ok
  split at ok <;> try contradiction
  all_goals
    rename_i head arg
    obtain rfl := Option.some.inj ok
    cases a
    simp at head
    subst_vars
    refine ⟨_,_,left,rfl,rfl,b,_,right,arg,?_⟩
    simp [Form.dataRaw,Eliminators.apps]

private theorem apply_code {cells a b i j d}
    (left : atCell cells i = some a) (right : atCell cells j = some b)
    (ok : apply a b i j = some d) :
    Shared cells d ∧ ∀ {refs size depth n},
      (Cell.mk d refs size depth).code = some n → n = .app i j := by
  dsimp only [apply] at ok
  split at ok <;> try contradiction
  · split at ok <;> obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok <;>
      split at h <;> obtain rfl := Option.some.inj h <;> simp [Cell.code]
  · split at ok <;> try contradiction
    obtain rfl := Option.some.inj ok
    simp [Cell.code]
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj h
    simp [Cell.code]
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj h
    simp [Cell.code]
  all_goals
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    split at h <;> obtain rfl := Option.some.inj h
    · exact ⟨shared_app left right (by assumption),fun hit => (Option.some.inj hit).symm⟩
    · simp [Cell.code]

-- Retain the selector used at declaration checking. Equal projected
-- slots have equal names, so even a header with competing names must
-- select the same block and mode for every occurrence.
private def Registered (s : Header) (p : Projection) : Prop :=
  s.operators.find? (fun a => a.1.operatorName a.2 == p.owner.operatorName p.mode) =
      some (p.owner,p.mode) ∧
    ∃ i, p.slot = s.objects.length+i ∧
      s.projections[i]? = some (p.owner.operatorName p.mode,p.form)

private theorem Registered.unique {s p q} (hp : Registered s p) (hq : Registered s q)
    (slot : p.slot = q.slot) : p = q := by
  obtain ⟨left,i,pi,first⟩ := hp
  obtain ⟨right,j,qj,second⟩ := hq
  have same : i = j := Nat.add_left_cancel (pi.symm.trans (slot.trans qj))
  subst j
  obtain ⟨name,form⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans second))
  rw [name] at left
  obtain ⟨owner,mode⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans right))
  cases p
  cases q
  simp only at slot form owner mode
  subst_vars
  rfl

private def ValidFor (s : Header) (c : Cell) :=
  (∀ p, c.decl = .projected p → Registered s p) ∧
  ∀ j, c.decl = .code (.global j) → j < s.objects.length

private theorem atIndex {xs : List α} [BEq α] [LawfulBEq α] {a i}
    (hit : xs.idxOf? a = some i) : xs[i]? = some a := by
  induction xs generalizing i with
  | nil => contradiction
  | cons b xs ih =>
    rw [List.idxOf?_cons] at hit
    split at hit
    · rename_i same
      cases hit
      simp [beq_iff_eq.mp same]
    · obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih found

private theorem certified {s : Header} {name raw form p}
    (ok : s.certify name raw form = some p) : Registered s p := by
  obtain ⟨⟨d,m⟩,hit,more⟩ := Option.bind_eq_some_iff.mp ok
  have nameEq : d.operatorName m = name := by simpa using List.find?_some hit
  dsimp only at more
  split at more <;> try contradiction
  obtain ⟨i,lookup,intro⟩ := Option.bind_eq_some_iff.mp more
  obtain rfl := Option.some.inj intro
  exact ⟨by simpa [nameEq] using hit,i,rfl,by simpa [nameEq] using atIndex lookup⟩

private theorem cell_descends {s m cells line c} (ok : cell s m cells line = some c) :
    Descends cells c ∧ ValidFor s c := by
  dsimp only [cell] at ok
  split at ok <;> try contradiction
  · obtain rfl := Option.some.inj ok
    simp [Descends,ValidFor,Cell.code]
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    all_goals try split at ok
    all_goals
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨slot,checked,rfl⟩ := ok
      simp [Descends,ValidFor,Cell.code,nodeChildren]
    · exact certified checked
    · simp [guard] at slot
      exact (List.getElem?_eq_some_iff.mp slot).choose
  · obtain ⟨a,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,hb,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨c,hc,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj eq
    simp [Descends,ValidFor,Cell.code,nodeChildren,read_ref ha,read_ref hb,read_ref hc]
    omega
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · obtain rfl := Option.some.inj ok
      simp [Descends,ValidFor,Cell.code]
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    all_goals
      simp [Option.bind_eq_some_iff] at ok
      repeat rcases ok with ⟨_,_,ok⟩
      simp [Descends,ValidFor,Cell.code]
  · obtain ⟨a,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,hb,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    · split at ok
      · obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
        cases hit
        cases eq
        simp [Descends,ValidFor,Cell.code]
      · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain rfl := Option.some.inj ok
        simp [Descends,ValidFor,Cell.code]
    · obtain ⟨d,hd,eq⟩ := Option.bind_eq_some_iff.mp ok
      obtain rfl := Option.some.inj eq
      obtain ⟨shared,code⟩ := apply_code (read_ref ha) (read_ref hb) hd
      refine ⟨⟨Nat.zero_lt_succ _,shared,?_⟩,?_⟩
      · intro n hit
        obtain rfl := code hit
        simp [nodeChildren,read_ref ha,read_ref hb]
        omega
      · constructor
        · intro p bad
          change d = .projected p at bad
          subst d
          have impossible := code (refs:=[]) (size:=0) (depth:=0) (n:=.global p.slot) rfl
          contradiction
        · intro j bad
          change d = .code (.global j) at bad
          subst d
          have impossible := code (refs:=[]) (size:=0) (depth:=0) (n:=.global j) rfl
          contradiction
    · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain rfl := Option.some.inj ok
      simp [Descends,ValidFor,Cell.code,nodeChildren,read_ref ha,read_ref hb]
      omega
  · split at ok <;> try contradiction
    obtain rfl := Option.some.inj ok
    simp [Descends,ValidFor,Cell.code]
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj ok
    simp [Descends,ValidFor,Cell.code,nodeChildren]
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj ok
    simp [Descends,ValidFor,Cell.code]
  · obtain ⟨a,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    all_goals
      obtain rfl := Option.some.inj ok
      simp [Descends,ValidFor,Cell.code,nodeChildren,read_ref ha]

private def Ranked (valid : Cell → Prop) (cells : Array Cell) : Prop :=
  ∀ c ∈ cells, Descends cells c ∧ c.depth ≤ 256 ∧ valid c

private theorem atCell_push {cells i b} (hit : atCell cells i = some b) (c : Cell) :
    atCell (cells.push c) i = some b := by
  cases i with
  | zero => contradiction
  | succ i =>
    have atI : cells[i]? = some b := by simpa [atCell,guard] using hit
    have inside := (Array.getElem?_eq_some_iff.mp atI).choose
    simp [atCell,guard,Array.getElem?_push,Nat.ne_of_lt inside,atI]

private theorem Shared.push {cells decl} (ok : Shared cells decl) (c : Cell) :
    Shared (cells.push c) decl := by
  unfold Shared at ok ⊢
  split <;> try trivial
  obtain ⟨a,f,left,ty,sup,b,x,right,ix,raw⟩ := ok
  exact ⟨a,f,atCell_push left c,ty,sup,b,x,atCell_push right c,ix,raw⟩

private theorem Ranked.push {valid : Cell → Prop} {cells : Array Cell} (all : Ranked valid cells) {c}
    (smaller : Descends cells c ∧ valid c) (bound : c.depth ≤ 256) : Ranked valid (cells.push c) := by
  intro a ha
  have old : Descends cells a ∧ a.depth ≤ 256 ∧ valid a := by
    rcases Array.mem_push.mp ha with prior | rfl
    · exact all a prior
    · exact ⟨smaller.1,bound,smaller.2⟩
  refine ⟨⟨old.1.1,old.1.2.1.push c,?_⟩,old.2⟩
  intro n hit i child
  obtain ⟨b,found,lt⟩ := old.1.2.2 n hit i child
  exact ⟨b,atCell_push found c,lt⟩

private theorem loop_invariant {α β : Type} {P : β → Prop}
    {xs : List α} {start out : β} {step : α → β → Option (ForInStep β)}
    (ok : forIn xs start step = some out) (h : P start)
    (preserve : ∀ x s t, P s → step x s = some t → P t.value) : P out := by
  induction xs generalizing start with
  | nil =>
    simp at ok
    exact ok ▸ h
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    have next := preserve x start t h hit
    cases t with
    | done y =>
      simp at ok
      exact ok ▸ next
    | yield y => exact ih ok next

private theorem definition_descends {s m cells line c name slot}
    (ok : definitionCell name slot s m cells line = some c) :
    Descends cells c ∧ ValidFor s c := by
  dsimp only [definitionCell] at ok
  split at ok
  · split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,saved,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,_,_,ok⟩ := ok
    obtain rfl := Option.some.inj ok
    -- The graph edge to the body is not a term child of the global.
    have prior := cell_descends saved
    exact prior
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact cell_descends ok
  · exact cell_descends ok

private theorem cells_ranked_by {h dag cells t flag} {decode : CellReader} {P : Cell → Prop}
    (ok : readCells h dag decode = some (cells,t,flag))
    (valid : ∀ {m a l c}, decode h m a l = some c → Descends a c ∧ P c) :
    Ranked P cells ∧ ∀ c ∈ cells, ∀ p, c.decl = .projected p → flag = true := by
  unfold readCells at ok
  obtain ⟨lines,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨as,ix,seen⟩,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj ok)
  have : ix = flag := congrArg Prod.snd eq
  subst flag
  apply loop_invariant (P := fun r =>
    Ranked P r.fst ∧ ∀ c ∈ r.fst, ∀ p, c.decl = .projected p → r.2.1 = true) run
  · simp [Ranked]
  intro line s out prior step
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨c,hit,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,size,step⟩ := Option.bind_eq_some_iff.mp step
  have bound : c.depth ≤ 256 := by
    simp [guard] at size
    exact size.1
  have next := Ranked.push prior.1 (valid hit) bound
  dsimp only at step
  split at step <;> try split at step
  all_goals
    obtain rfl := Option.some.inj step
    refine ⟨next,?_⟩
    intro a mem p marker
    rcases Array.mem_push.mp mem with old | fresh
    · first | rfl | exact prior.2 a old p marker
    · first | rfl | grind

private theorem cells_ranked {h dag cells t flag}
    (ok : readCells h dag = some (cells,t,flag)) :
    Ranked (ValidFor h) cells ∧ ∀ c ∈ cells, ∀ p, c.decl = .projected p → flag = true :=
  cells_ranked_by ok cell_descends

-- The canonical row proof needs the same syntax projections and
-- depth bound, independently of the source of a global declaration.
def RankedGraph (g : Graph) : Prop :=
  ∃ cells t flag, g = project cells t flag ∧
    ∀ c ∈ cells, Descends cells c ∧ c.depth ≤ 256

theorem read_ranked {h dag g} (ok : readGraph h dag = some g) : RankedGraph g := by
  obtain ⟨⟨cells,t,flag⟩,parsed,rfl⟩ := Option.map_eq_some_iff.mp ok
  refine ⟨_,_,_,rfl,fun c mem => ?_⟩
  have bound := (cells_ranked parsed).1 c mem
  exact ⟨bound.1,bound.2.1⟩

theorem ranked_globals {h dag cells t flag} {decode : CellReader}
    (ok : readCells h dag decode = some (cells,t,flag))
    (step : ∀ m a l c, decode h m a l = some c → cell h m a l = some c ∨
      ∃ i j, c = ⟨.code (.global i),[j],1,1⟩) (indexed : Bool) :
    RankedGraph (project cells t indexed) := by
  have each {m a l c} (hit : decode h m a l = some c) : Descends a c ∧ True := by
    rcases step m a l c hit with ordinary | ⟨i,j,rfl⟩
    · exact ⟨(cell_descends ordinary).1,trivial⟩
    · simp [Descends,Shared,Cell.code,nodeChildren]
  obtain ⟨ranked,_⟩ := cells_ranked_by (P:=fun _ => True) ok each
  refine ⟨_,_,_,rfl,fun c mem => ?_⟩
  exact ⟨(ranked c mem).1,(ranked c mem).2.1⟩

theorem RankedGraph.graph_depth {g} (ok : RankedGraph g) :
    ∃ d : Nat → Nat, (∀ i, 0 < d i ∧ d i ≤ 256) ∧
      ∀ {i node}, g.code i = some node → ∀ j ∈ nodeChildren node, d j < d i := by
  obtain ⟨cells,t,indexed,rfl,good⟩ := ok
  have ready {i c} (hit : atCell cells i = some c) : Descends cells c ∧ c.depth ≤ 256 := by
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp hit
    exact good c (Array.mem_of_getElem? found)
  let d (i : Nat) := ((atCell cells i).map Cell.depth).getD 1
  refine ⟨d,?_,?_⟩
  · intro i
    cases found : atCell cells i with
    | none => simp [d,found]
    | some a =>
      obtain ⟨⟨pos,_⟩,bound⟩ := ready found
      simpa [d,found] using And.intro pos bound
  · intro i n hit j child
    obtain ⟨c,found,code⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨a,earlier,lt⟩ := (ready found).1.2.2 n code j child
    simpa [d,found,earlier] using lt

theorem graph_depth {h dag g} (ok : readGraph h dag = some g) :
    ∃ d : Nat → Nat, (∀ i, 0 < d i ∧ d i ≤ 256) ∧
      ∀ {i node}, g.code i = some node → ∀ j ∈ nodeChildren node, d j < d i :=
  (read_ranked ok).graph_depth

#print axioms graph_depth

-- Collect exactly the object references in the decoded DAG. Syntax
-- sharing affects multiplicity, never which declarations are referenced.
private theorem project_global_iff {cells t indexed k} :
    k ∈ (project cells t indexed).objects ↔
      ∃ id, (project cells t indexed).code id = some (.global k) := by
  change k ∈ cells.toList.filterMap Cell.object? ↔
    ∃ id, (atCell cells id).bind Cell.code = some (.global k)
  simp only [List.mem_filterMap,object_iff,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c,hc,code⟩
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp hc
    exact ⟨i+1,c,by simpa [atCell,guard] using found,code⟩
  · rintro ⟨i,c,found,code⟩
    cases i with
    | zero => change none = some c at found; contradiction
    | succ i => exact ⟨c,List.mem_iff_getElem?.mpr ⟨i,by simpa [atCell,guard] using found⟩,code⟩

theorem read_global_iff {h dag g k} (ok : readGraph h dag = some g) :
    k ∈ g.objects ↔ ∃ id, g.code id = some (.global k) := by
  obtain ⟨⟨cells,t,indexed⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact project_global_iff

theorem read_global {h dag g id k} (ok : readGraph h dag = some g)
    (hit : g.code id = some (.global k)) : k ∈ g.objects :=
  (read_global_iff ok).mpr ⟨id,hit⟩

theorem defined_global_iff {h defs dag g sites k} (ok : definedGraph h defs dag = some (g,sites)) :
    k ∈ g.objects ↔ ∃ id, g.code id = some (.global k) := by
  obtain ⟨⟨cells,t,indexed⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj result)
  exact project_global_iff

private theorem loop_all {α β : Type} {P : α → Prop}
    {xs : List α} {start out : β} {step : α → β → Option (ForInStep β)}
    (ok : forIn xs start step = some out)
    (each : ∀ x s t, step x s = some t → P x ∧ ∃ y, t = .yield y) :
    ∀ x ∈ xs, P x := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨head,y,rfl⟩ := each x start t hit
    exact List.forall_mem_cons.mpr ⟨head,ih ok⟩

-- This property concerns the supplied rows themselves, including rows
-- that may be shared between a definition and the caller.
theorem defined_no_const {h defs dag g sites} (ok : definedGraph h defs dag = some (g,sites)) :
    ∃ lines, tableBody "NO-LF-1" dag 262144 = some lines ∧
      ∀ line ∈ lines, ∀ d ∈ defs, ∀ rest, line.splitOn " " ≠ "const" :: d.name :: rest := by
  obtain ⟨⟨cells,t,indexed⟩,read,_⟩ := Option.bind_eq_some_iff.mp ok
  unfold readCells at read
  obtain ⟨lines,rows,read⟩ := Option.bind_eq_some_iff.mp read
  split at read <;> try contradiction
  rename_i footer body back
  split at read <;> try contradiction
  rename_i goal term root last
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,run,_⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨lines,rows,?_⟩
  rw [← List.reverse_reverse lines,back,List.reverse_cons,List.forall_mem_append]
  refine ⟨?_,by simp [last]⟩
  refine loop_all run ?_
  intro line s out step
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨c,hit,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
  constructor
  · intro d mem rest same
    have seen : (Std.HashMap.ofList (defs.map fun d => (d.name,d.slot))).contains d.name := by
      rw [Std.HashMap.contains_ofList,List.contains_iff_mem,List.map_map]
      exact List.mem_map_of_mem mem
    simp [same,definedCell,seen,guard] at hit
    contradiction
  · dsimp only at step
    split at step <;> try split at step
    all_goals exact ⟨_,(Option.some.inj step).symm⟩

private theorem project_registered {s cells t flag i p} (ready : Ranked (ValidFor s) cells)
    (hit : (project cells t flag).projection i = some p) :
    (project cells t flag).code i = some (.global p.slot) ∧ Registered s p := by
  obtain ⟨c,whereAt,more⟩ := Option.bind_eq_some_iff.mp hit
  split at more <;> try contradiction
  rename_i d eq
  obtain rfl := Option.some.inj more
  obtain ⟨_,_,cell⟩ := Option.bind_eq_some_iff.mp whereAt
  refine ⟨?_,(ready c (Array.mem_of_getElem? cell)).2.2.1 d eq⟩
  change (atCell cells i).bind Cell.code = _
  rw [whereAt,Option.bind_some,Cell.code,eq]

private theorem read_registered {s g text i p} (ok : readGraph s text = some g)
    (hit : g.projection i = some p) :
    g.code i = some (.global p.slot) ∧ Registered s p := by
  obtain ⟨⟨cells,t,flag⟩,parsed,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact project_registered (cells_ranked parsed).1 hit

-- Both decoders retain the selector picked from this same signature.
theorem declaration_projection {s name slot dag rows j q}
    (ok : readDeclarationRows s name slot dag = some rows)
    (hit : rows.graph.projection j = some q) :
    (s.objects.length ≤ q.slot ∧
      (s.objects ++ s.projections)[q.slot]? = some (q.owner.operatorName q.mode,q.form)) ∧
    ∀ {text g i p}, readGraph s text = some g → g.projection i = some p → p.slot = q.slot → p = q := by
  obtain ⟨_,cells,t,indexed,checked,rfl⟩ := declaration_parsed ok
  have reg := (project_registered (cells_ranked_by checked definition_descends).1 hit).2
  refine ⟨?_,fun input found => Registered.unique (read_registered input found).2 reg⟩
  obtain ⟨_,i,index,saved⟩ := reg
  refine ⟨by omega,?_⟩
  rw [List.getElem?_append_right (by omega),index]
  simpa using saved

#print axioms declaration_positions
#print axioms declaration_projection

-- A projected operator references the exact generated declaration of
-- a source block. Its slot follows the original source globals and
-- contains the corresponding projected motive product.
theorem read_projection {s g text i p} (ok : readGraph s text = some g)
    (hit : g.projection i = some p) :
    g.code i = some (.global p.slot) ∧ p.owner ∈ s.data ∧ s.objects.length ≤ p.slot ∧
      (s.objects ++ s.extra g)[p.slot]? = some (p.owner.operatorName p.mode,p.form) := by
  obtain ⟨code,found,j,index,saved⟩ := read_registered ok hit
  have active : g.objects.any (fun k => decide (s.objects.length ≤ k)) = true :=
    List.any_eq_true.mpr ⟨_,read_global ok code,by simp [index]⟩
  refine ⟨code,(Header.operator_mem.mp (List.mem_of_find?_eq_some found)).1,by omega,?_⟩
  rw [Header.extra,if_pos active,List.getElem?_append_right (by omega),index]
  simpa using saved

-- Looking up the same code slot along another demand path recovers
-- the very same declaration. Ordinary objects end before this slot.
theorem read_same_projection {s dag g i j p} (graph : readGraph s dag = some g)
    (hit : g.projection i = some p) (code : g.code j = some (.global p.slot)) :
    g.projection j = some p := by
  have first := (read_registered graph hit).2
  have large := (read_projection graph hit).2.2.1
  obtain ⟨⟨cells,t,flag⟩,parsed,rfl⟩ := Option.map_eq_some_iff.mp graph
  obtain ⟨c,whereAt,node⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨_,_,cell⟩ := Option.bind_eq_some_iff.mp whereAt
  have valid := ((cells_ranked parsed).1 c (Array.mem_of_getElem? cell)).2.2
  obtain ⟨decl,refs,size,depth⟩ := c
  cases decl <;> try contradiction
  case projected q =>
    have same := Registered.unique (valid.1 _ rfl) first
      (CheckEvents.Node.global.inj (Option.some.inj node))
    subst q
    simp [project,whereAt]
  case code n =>
    obtain rfl := Option.some.inj node
    exact (Nat.not_lt_of_le large (valid.2 _ rfl)).elim
  case ambiguous n _ app =>
    obtain ⟨_,_,rfl⟩ := app
    simp [Cell.code] at node

-- A nullary family need not mention indices in its ordinary
-- declarations. The activated projection itself selects this path.
theorem read_projection_indexed {s g text i p} (ok : readGraph s text = some g)
    (hit : g.projection i = some p) : g.indexed = true := by
  obtain ⟨⟨cells,t,flag⟩,parsed,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨c,whereAt,more⟩ := Option.bind_eq_some_iff.mp hit
  split at more <;> try contradiction
  rename_i d eq
  obtain ⟨_,_,cell⟩ := Option.bind_eq_some_iff.mp whereAt
  exact (cells_ranked parsed).2 c (Array.mem_of_getElem? cell) d eq

#print axioms read_same_projection
#print axioms read_projection_indexed
#print axioms Header.projection_owner
#print axioms read_projection

theorem RankedGraph.index_var {g k i} (ok : RankedGraph g)
    (hit : g.code k = some (.var i)) : g.index k = some (.var i) := by
  obtain ⟨cells,t,indexed,rfl,good⟩ := ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,code⟩ := Option.bind_eq_some_iff.mp hit
  change (atCell cells k).bind Cell.index = _
  rw [found,Option.bind_some]
  cases decl <;> simp [Cell.code] at code
  case code n => subst n; rfl
  case ambiguous n _ app =>
    obtain ⟨_,_,rfl⟩ := app
    contradiction

theorem index_var {h dag g k i} (ok : readGraph h dag = some g)
    (hit : g.code k = some (.var i)) : g.index k = some (.var i) :=
  (read_ranked ok).index_var hit

theorem RankedGraph.index_lit {g k n} (ok : RankedGraph g)
    (hit : g.index k = some (.lit n)) : n < 2^256 := by
  obtain ⟨cells,t,indexed,rfl,good⟩ := ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,index⟩ := Option.bind_eq_some_iff.mp hit
  cases decl <;> simp [Cell.index] at index
  case natural x bound => exact bound n index
  case code x => cases x <;> cases index

theorem index_lit {h dag g k n} (ok : readGraph h dag = some g)
    (hit : g.index k = some (.lit n)) : n < 2^256 :=
  (read_ranked ok).index_lit hit

-- Natural syntax can also be object code only at a variable. In
-- particular an object application cannot be read as an index tree.
theorem index_code {h dag g k x n} (ok : readGraph h dag = some g)
    (ix : g.index k = some x) (code : g.code k = some n) :
    ∃ i, n = .var i := by
  obtain ⟨⟨cells,t,indexed⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,index⟩ := Option.bind_eq_some_iff.mp ix
  change (atCell cells k).bind Cell.code = _ at code
  rw [found,Option.bind_some] at code
  cases decl <;> simp [Cell.index] at index
  case natural => contradiction
  case code t =>
    cases t <;> try contradiction
    exact ⟨_,(Option.some.inj code).symm⟩

-- Sharing between natural and type arguments occurs only at variables.
-- Their enclosing binders still decide which interpretation is legal.
theorem index_type {h dag g k x f} (ok : readGraph h dag = some g)
    (ix : g.index k = some x) (ty : g.typeForm k = some f) :
    ∃ i, x = .var i ∧ f = .bound i := by
  obtain ⟨⟨cells,t,indexed⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,index⟩ := Option.bind_eq_some_iff.mp ix
  simp only [project,found] at ty
  cases decl <;> simp [Cell.index] at index
  case natural => contradiction
  case code node =>
    cases node <;> try contradiction
    cases index
    cases ty
    exact ⟨_,rfl,rfl⟩

-- An application shared between type and code remains a type prefix
-- on the left, with a natural index on the right.
theorem type_code {h dag g k f n} (ok : readGraph h dag = some g)
    (ty : g.typeForm k = some f) (hit : g.code k = some n) :
    (∃ j, n = .var j ∧ f = .bound j) ∨
      ∃ i j t x, n = .app i j ∧ g.typeForm i = some t ∧ g.index j = some x ∧
        f.dataRaw = .app t.dataRaw (indexRaw x) := by
  obtain ⟨⟨cells,t,indexed⟩,parsed,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨c,found,code⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,lookup⟩ := Option.bind_eq_some_iff.mp found
  have shared := ((cells_ranked parsed).1 c (Array.mem_of_getElem? lookup)).1.2.1
  simp only [project,found] at ty
  obtain ⟨decl,refs,size,depth⟩ := c
  cases decl <;> try contradiction
  case code node =>
    cases node <;> try contradiction
    cases ty
    exact Or.inl ⟨_,(Option.some.inj code).symm,rfl⟩
  case ambiguous node candidate app =>
    obtain ⟨i,j,rfl⟩ := app
    obtain ⟨a,u,left,form,supported,b,x,right,ix,raw⟩ := shared
    simp [Cell.form,guard,Option.bind_eq_some_iff] at ty
    obtain ⟨_,rfl⟩ := ty
    exact Or.inr ⟨i,j,u,x,(Option.some.inj code).symm,
      by simp [project,left,form,supported,guard],by simp [project,right,ix],raw⟩

theorem RankedGraph.literal_code {g k n} (ok : RankedGraph g)
    (hit : g.index k = some (.lit n)) : g.code k = none := by
  obtain ⟨cells,t,indexed,rfl,good⟩ := ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,index⟩ := Option.bind_eq_some_iff.mp hit
  change (atCell cells k).bind Cell.code = _
  rw [found,Option.bind_some]
  cases decl <;> simp [Cell.index] at index
  case natural => rfl
  case code x => cases x <;> cases index

theorem literal_code {h dag g k n} (ok : readGraph h dag = some g)
    (hit : g.index k = some (.lit n)) : g.code k = none :=
  (read_ranked ok).literal_code hit

def graph (s : Signature) (text : String) := readGraph s.header text

private def row (line : String) : Option Row := do
  let [tag,c,e,t,l,r,u] := line.splitOn " " | failure
  let rule ← match tag with
    | "goal" => some Rule.goal
    | "mref" => some .mref
    | "mall" => some .mall
    | "mbind" => some .mbind
    | "mintro" => some .mintro
    | "minst" => some .minst
    | "num" => some .num
    | "nadd" => some .nadd
    | "nmul" => some .nmul
    | "atom" => some .atom
    | "nvar" => some .nvar
    | "nlit" => some .nlit
    | "fiber" => some .fiber
    | "npi" => some .npi
    | "nbind" => some .nbind
    | "narg" => some .narg
    | "napp" => some .napp
    | "nintro" => some .nintro
    | "tvar" => some .tvar
    | "all" => some .all
    | "tbind" => some .tbind
    | "intro" => some .intro
    | "inst" => some .inst
    | "arrow" => some .arrow
    | "with" => some .both
    | "sum" => some .sum
    | "bind" => some .bind
    | "use" => some .use
    | "merge" => some .merge
    | "var" => some .var
    | "const" => some .global
    | "lam" => some .lam
    | "app" => some .app
    | "pair" => some .pair
    | "fst" => some (.proj true)
    | "snd" => some (.proj false)
    | "inl" => some (.inj true)
    | "inr" => some (.inj false)
    | "arms" => some .arms
    | "handler" => some .handler
    | "cases" => some .cases
    | _ => none
  return ⟨rule, ← number c, ← number e, ← number t, ← number l, ← number r, ← number u⟩

deriving instance Hashable, BEq for Rule, Row

-- Each occurrence has a separate row, including repeated uses of one
-- graph node. A backwards pass derives the phase. Its hints confer no
-- authority: typed replay checks the actual parent grade and requires
-- an erased derivation only at the argument of a zero object arrow.
private def phases (input : List Row) : Option (List Row) := do
  let rows := input.toArray
  let mut hidden : Std.HashSet Nat := ∅
  let mut out := []
  for offset in [:rows.size] do
    let i := rows.size - offset
    let r ← rows[i-1]?
    let mut rule := r.rule
    if hidden.contains i then
      guard (r.uses = 0)
      match r.rule with
      | .var => rule := .erasedVar
      | .global => rule := .erasedGlobal
      | .proj side =>
        rule := .erasedProj side
        hidden := hidden.insert r.left
      | .app =>
        rule := .erasedApp
        hidden := (hidden.insert r.left).insert r.right
      | _ => failure
    else if r.rule == .app then
      let f ← rows[r.left-1]?
      let ty ← rows[f.ty-1]?
      if ty.rule == .arrow && ty.ty == 0 then
        rule := .zeroApp
        hidden := hidden.insert r.right
    out := {r with rule} :: out
  return out

-- At this layer references are numbers only. IndexEvents resolves
-- them after the framing and traversal checks below.
def readRows (text : String) : Option (List Row) := do
  let lines ← tableBody "NO-EVENTS-2" text 4194304
  guard (lines.length ≤ 65536)
  phases (← lines.mapM row)

private def atRow (rows : Array Row) (i : Nat) : Option Row := do
  guard (i > 0)
  rows[i-1]?

-- Each nontrivial sequential union consumes one merge row. Its recursive
-- tail union consumes the preceding merge. Empty inputs require no row.
private def merged (rows : Array Row) (pending x y out : Nat) : Option (List Nat) := do
  if x == 0 || y == 0 then
    guard (pending = 0 ∧ out = max x y)
    return []
  let m ← atRow rows pending
  guard (m.left = x ∧ m.right = y ∧ m.uses = out)
  return [pending]

-- Each rank has its own namespace. Opening a quantifier discharges
-- one occurrence of the corresponding sort and preserves the others.
private structure Depth where
  types : Nat := 0
  naturals : Nat := 0
  motives : Nat := 0

-- Shapes and synthesis markers share the same one-based index. A type
-- or index contributes its shape. A term records whether it may be used
-- where the graph reader has no expected type.
structure RowInfo where
  size : Nat := 0
  height : Nat := 0
  needed : Depth := {}
  infer : Bool := false

private def RowInfo.fits (x : RowInfo) (d : Depth) : Bool :=
  x.size > 0 && x.needed.types ≤ d.types && x.needed.naturals ≤ d.naturals &&
    x.needed.motives ≤ d.motives

def inspect (shapes : Array RowInfo) (r : Row) : Option RowInfo := do
  match r.rule with
  | .atom | .nlit => return { size := 1, height := 1 }
  | .tvar | .nvar =>
    let d : Depth := if r.rule == .tvar then {types := r.left+1} else {naturals := r.left+1}
    return ⟨1,1,d,false⟩
  | .mref =>
    -- Address zero is an empty prefix or the absent argument at
    -- arity zero. Each appended argument creates one application.
    let prev ← shapes[r.ty]?
    let x ← shapes[r.right]?
    return ⟨prev.size+x.size+1,max prev.height x.height+1,
      ⟨max prev.needed.types x.needed.types, max prev.needed.naturals x.needed.naturals,
        r.left+1⟩,false⟩
  | .npi | .all | .mall =>
    let t ← shapes[r.left]?
    guard (t.size > 0)
    let d := t.needed
    let need := match r.rule with
      | .npi => { d with naturals := d.naturals-1 }
      | .mall => { d with motives := d.motives-1 }
      | _ => { d with types := d.types-1 }
    return ⟨t.size+1,t.height+1,need,false⟩
  | .arrow | .both | .sum | .nadd | .nmul | .fiber =>
    let l ← shapes[r.left]?
    let u ← shapes[r.right]?
    let sum := r.rule == .sum
    return ⟨l.size + u.size + (if sum then 4 else 1),
      max l.height u.height + (if sum then 3 else 1),
      ⟨max l.needed.types u.needed.types, max l.needed.naturals u.needed.naturals,
        max l.needed.motives u.needed.motives⟩,false⟩
  | .var | .global | .num | .erasedVar | .erasedGlobal => return { infer := true }
  | .app | .erasedApp | .zeroApp | .napp | .cases | .inst | .minst | .proj _ | .erasedProj _ =>
    guard (← shapes[r.left]?).infer
    return { infer := r.rule != .cases }
  | .pair =>
    let l ← shapes[r.left]?
    let u ← shapes[r.right]?
    return { infer := l.infer && u.infer }
  | _ => return {}

private structure Frame where
  rows : Array Row := #[]
  schedule : Array Visit := #[]
  shared : Std.HashSet Row := ∅
  pending : Nat := 0
  depths : Array Depth := #[{}]
  goal : Nat := 0

-- The original unary encoding has a zero width field. Other arities
-- use n+1. Reject the second spelling of unary in the framing check.
def motiveArity (width : Nat) := if width = 0 then 1 else width-1

private def frameStep (frame : Frame) (shapes : Array RowInfo) (r : Row) (shape : RowInfo) :
    Option Frame := do
  let ⟨rows,schedule,shared,pending,depths,goal⟩ := frame
  let mut seen := shared
  let mut waiting := pending
  let mut target := goal
  let depth ← depths[r.env]?
  let mut extended := depth
  let mut reusable := false
  let mut deps := []
  match r.rule with
  | .goal =>
    guard (target = 0 ∧ r.code+r.env+r.left+r.right+r.uses = 0)
    target := rows.size+1
    deps := [r.ty]
  | .atom | .nlit =>
    guard (r.env + r.ty + r.left + r.right + r.uses = 0)
    reusable := true
  | .tvar | .nvar =>
    guard (r.code + r.env + r.ty + r.right + r.uses = 0)
    reusable := true
  | .mref =>
    guard (r.code + r.env + r.uses = 0)
    if r.ty = 0 then
      if r.right ≠ 0 then deps := [r.right]
    else
      let prev ← atRow rows r.ty
      guard (prev.rule == .mref && prev.left == r.left && prev.right != 0 && r.right != 0)
      deps := [r.ty,r.right]
    reusable := true
  | .npi | .all | .mall =>
    guard (r.code + r.env + r.uses = 0)
    if r.rule == .mall then guard (r.right ≠ 2 ∧ motiveArity r.right ≤ 256)
    else guard (r.right = 0)
    if r.rule != .npi then guard (r.ty = 0)
    deps := [r.left]
    reusable := true
  | .arrow | .both | .sum | .nadd | .nmul | .fiber =>
    guard (r.env + r.uses = 0)
    if r.rule != .fiber then guard (r.code = 0)
    if r.rule != .arrow then guard (r.ty = 0)
    deps := if r.rule == .fiber && r.left == 0 then [r.right] else [r.left,r.right]
    reusable := true
  | .use =>
    guard (r.code + r.env + r.ty + r.uses = 0)
    if r.right != 0 then deps := [r.right]
    reusable := true
  | .merge =>
    guard (r.code + r.env + r.ty = 0)
    let x ← atRow rows r.left
    let y ← atRow rows r.right
    let z ← atRow rows r.uses
    guard (x.left ≠ y.left ∧ z.left = max x.left y.left)
    let (a,b) := if x.left > y.left then (x.right,r.right) else (r.left,y.right)
    deps := (← merged rows waiting a b z.right) ++ [r.uses]
    waiting := rows.size + 1
  | .bind =>
    guard (r.uses = 0 && (← shapes[r.left]?).fits depth)
  | .tbind | .nbind | .mbind =>
    guard (r.left + r.uses = 0 ∧ depth.types + depth.naturals + depth.motives < 256)
    if r.rule != .nbind then guard (r.right = 0)
    extended := match r.rule with
      | .nbind => { depth with naturals := depth.naturals+1 }
      | .mbind => { depth with motives := depth.motives+1 }
      | _ => { depth with types := depth.types+1 }
  | .narg =>
    guard ((← shapes[r.left]?).fits depth)
    deps := [r.left] ++ (if r.uses == 0 then [] else [r.uses])
  | .var | .erasedVar =>
    guard (r.right = 0)
    deps := [r.ty] ++ (if r.uses == 0 then [] else [r.uses])
  | .global | .num | .erasedGlobal =>
    guard (r.left + r.right + r.uses = 0)
    deps := [r.ty]
  | .lam | .intro | .nintro | .mintro =>
    let b ← atRow rows r.left
    let required := match r.rule with
      | .intro => Rule.tbind
      | .nintro => .nbind
      | .mintro => .mbind
      | _ => .bind
    guard (b.rule == required)
    guard (b.code = r.code ∧ b.env = r.env ∧ b.ty = r.ty)
    deps := [r.left,r.right]
  | .inst | .minst =>
    let inside ← if r.rule == .minst then do
      let fn ← atRow rows r.left
      let binder ← atRow rows fn.ty
      guard (binder.rule == .mall)
      pure { depth with naturals := depth.naturals + motiveArity binder.right }
    else pure depth
    guard ((← shapes[r.right]?).fits inside)
    deps := [r.left,r.right,r.ty]
  | .app | .erasedApp | .zeroApp | .napp | .cases =>
    let l ← atRow rows r.left
    let a ← atRow rows r.right
    if r.rule == .cases then
      guard (a.rule == .arms && a.code == r.code && a.env == r.env && a.ty == r.ty)
    let natural := r.rule == .app && (← atRow rows l.ty).rule == .npi
    let typed := if natural then [r.left,a.ty,r.right,r.ty]
      else if r.rule == .napp then [r.left,r.right,r.ty] else [r.left,r.right]
    deps := typed ++ (← merged rows waiting l.uses a.uses r.uses)
    waiting := 0
  | .handler =>
    guard (r.right = 0)
    deps := [r.ty,r.left]
  | .arms =>
    deps := [r.left,r.right]
  | .inj _ =>
    guard (r.right = 0)
    deps := [r.left]
  | .pair =>
    deps := [r.left,r.right,r.ty]
  | .proj _ | .erasedProj _ =>
    guard (r.right = 0)
    deps := [r.left]
  if shape.size == 0 && r.ty != 0 && r.rule != .narg then guard ((← shapes[r.ty]?).fits depth)
  guard (deps.all fun i => 0 < i && i ≤ rows.size)
  if reusable then
    guard (!seen.contains r)
    seen := seen.insert r
  return ⟨rows.push r,schedule.push ⟨deps,reusable⟩,seen,waiting,depths.push extended,target⟩

def checkedInfo (before : Array RowInfo) (r : Row) : Option RowInfo := do
  let info ← inspect before r
  guard (info.size ≤ 32768 ∧ info.height ≤ 256)
  return info

def recordStep (before : Array RowInfo) (r : Row) : Option (Array RowInfo) := do
  return before.push (← checkedInfo before r)

private def orderStep (state : Frame × Array RowInfo) (r : Row) :
    Option (Frame × Array RowInfo) := do
  let (frame,before) := state
  let info ← checkedInfo before r
  return (← frameStep frame before r info,before.push info)

-- Check framing, producer order, scope depth and the size of each shape.
-- IndexEvents checks typed references against the public graph.
private def checkOrder (input : List Row) : Option Unit := do
  let (f,_) ← input.foldlM orderStep ({},#[{}])
  guard (f.goal > 0 ∧ f.pending = 0 ∧ postorder f.schedule [f.goal,f.rows.size])

private theorem recorded {rs : List Row} {start finish}
    (pass : rs.foldlM orderStep start = some finish) :
    rs.foldlM recordStep start.2 = some finish.2 := by
  induction rs generalizing start with
  | nil => cases pass; rfl
  | cons r rs ih =>
    rcases start with ⟨f,infos⟩
    rw [List.foldlM_cons] at pass ⊢
    obtain ⟨state,head,tail⟩ := Option.bind_eq_some_iff.mp pass
    apply Option.bind_eq_some_iff.mpr
    refine ⟨state.2,?_,ih tail⟩
    simp [orderStep,recordStep,Option.bind_eq_some_iff] at head ⊢
    obtain ⟨info,ok,_,_,rfl⟩ := head
    exact ⟨info,ok,rfl⟩

def canonical (rs : List Row) := (checkOrder rs).isSome

def events (text : String) : Option (List Row) := do
  let rs ← readRows text
  guard (canonical rs)
  return rs

theorem events_iff {text rs} :
    events text = some rs ↔ readRows text = some rs ∧ canonical rs = true := by
  simp [events, guard, Option.bind_eq_some_iff]

theorem events_recorded {text rs} (ok : events text = some rs) :
    ∃ infos, rs.foldlM recordStep #[{}] = some infos := by
  have pass := (events_iff.mp ok).2
  simp [canonical,checkOrder,Option.bind_eq_some_iff,Option.isSome_iff_exists] at pass
  obtain ⟨_,f,xs,hit,_⟩ := pass
  exact ⟨_,recorded hit⟩

#print axioms events_recorded
#print axioms read_global_iff
#print axioms defined_global_iff
#print axioms defined_no_const
#print axioms index_code
#print axioms type_code
#print axioms core_slot
#print axioms index_var
#print axioms index_lit
#print axioms literal_code
#print axioms events_iff

-- The ordinary reader never selects the address immediately after
-- the projected table. That address is reserved for a primitive.
theorem read_global_bound {s dag g k} (graph : readGraph s dag = some g)
    (used : k ∈ g.objects) : k < s.objects.length + s.projections.length := by
  obtain ⟨i,code⟩ := (read_global_iff graph).mp used
  obtain ⟨⟨cells,t,flag⟩,parsed,rfl⟩ := Option.map_eq_some_iff.mp graph
  obtain ⟨c,whereAt,node⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨_,_,cell⟩ := Option.bind_eq_some_iff.mp whereAt
  have valid := ((cells_ranked parsed).1 c (Array.mem_of_getElem? cell)).2.2
  obtain ⟨decl,refs,size,depth⟩ := c
  cases decl <;> try contradiction
  case projected p =>
    obtain ⟨_,j,bound,hit⟩ := valid.1 _ rfl
    have le := (List.getElem?_eq_some_iff.mp hit).choose
    have eq := CheckEvents.Node.global.inj (Option.some.inj node)
    change p.slot = k at eq
    omega
  case code n =>
    obtain rfl := Option.some.inj node
    exact Nat.lt_of_lt_of_le (valid.2 _ rfl) (Nat.le_add_right ..)
  case ambiguous n _ app =>
    obtain ⟨_,_,rfl⟩ := app
    simp [Cell.code] at node

theorem cell_const_source {h metadata cells c tail}
    (ok : cell h metadata cells ("const" :: "of_nat" :: tail) = some c) :
    "of_nat" ∈ h.atoms ∨ "of_nat" ∈ h.families.map Prod.fst ∨
    "of_nat" ∈ h.objects.map Prod.fst ∨ "of_nat" ∈ h.projections.map Prod.fst := by
  cases tail with
  | nil => simp [cell] at ok
  | cons x xs =>
    simp only [cell] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    · obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp ok
      unfold Header.certify at found
      obtain ⟨⟨d,m⟩,_,more⟩ := Option.bind_eq_some_iff.mp found
      dsimp only at more
      split at more <;> try contradiction
      obtain ⟨_,pos,_⟩ := Option.bind_eq_some_iff.mp more
      exact .inr (.inr (.inr (List.mem_map.mpr ⟨_,List.mem_of_getElem? (atIndex pos),rfl⟩)))
    · obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp ok
      exact .inl (by simpa [guard] using hit)
    · obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp ok
      simp [guard] at hit
      exact .inr (.inl (List.mem_map.mpr ⟨_,List.mem_of_getElem? hit,rfl⟩))
    · simp [guard,Option.bind_eq_some_iff] at ok
      exact .inr (.inr (.inl (List.mem_map.mpr ⟨_,List.mem_of_getElem? ok.1,rfl⟩)))

#print axioms read_global_bound
#print axioms cell_const_source

end No.EventText
