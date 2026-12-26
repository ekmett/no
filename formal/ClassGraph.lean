import ClassBundle
import FoundationSamples
import SubjectGraph

/- The raw view includes the complete type-indexed eliminator. The
   object view shares addresses but exposes no private eliminator. -/
namespace No.EventText.Classes
open Explicit (Raw)

def hiddenKey (r : Registration) := objectKey r.header.objects.length

-- The generated class has one erased carrier and one constructor with
-- one field. Its branch binds the carrier and the complete payload.
-- Products inside the payload keep their original binder visibility.
def operatorFor (d : DataBlock) (key : Nat) (fields : Form) : Subject.Symbol :=
  ⟨.atom key,Eliminators.generated d.family .dependent,
    ["pi","pi","arrow","implicit","pi","arrow","pi","pi"] ++ Subject.visibility fields⟩

def unpackFor (key : Nat) (fields : Form) : Raw :=
  let tuple := (fields.lift 1 0).dataRaw
  .lam (.lam (Eliminators.apps (.atom key)
    [.lam (.lam tuple),.var 1,.var 0,.lam (.lam (.var 0))]))

def operator (r : Registration) (fields : Form) : Subject.Symbol :=
  operatorFor r.block (hiddenKey r) fields

def unpackBody (r : Registration) (fields : Form) : Raw :=
  unpackFor (hiddenKey r) fields

private structure GraphTable where
  symbols : Std.HashMap String Subject.Symbol
  metadata : Std.HashMap String (List String)
  slots : Std.HashMap String Nat
  definitions : Std.HashSet Nat
  eliminators : Std.HashSet String
  unpacks : Std.HashSet Nat

private def payload (d : DataBlock) : Option (String × Form) := do
  let [(ctor, .all true (.arr false .one fields _))] := d.ctors | failure
  return (ctor,fields)

-- Carrier and evidence are implicit. Retain visibility inside each
-- domain as well as in the visible part of the function type.
private def evidenceTags : Nat → Form → Option (List String)
  | 0, t => some (Subject.visibility t)
  | n+1, .arr true .many a b => do
    return "implicit" :: (Subject.visibility a ++ (← evidenceTags n b))
  | _, _ => none

private def objectTags (count : Option Nat) (t : Form) : Option (List String) := do
  let some n := count | return Subject.visibility t
  let .all true body := t | failure
  return "implicit" :: (← evidenceTags n body)

private def registryFor (h : Header) (blocks : List (DataBlock × Nat))
    (functions : List (Nat × Nat)) (instances : List Nat) : Option GraphTable := do
  let counts := Std.HashMap.ofList functions
  let mut table ← Subject.types h
  let mut slots : Std.HashMap String Nat := ∅
  for ((name,f),i) in h.objects.zipIdx do
    let tags ← objectTags counts[i]? f
    table ← Subject.insert table name ⟨.atom (objectKey i),f.dataRaw,tags⟩
    slots := slots.insert name i
  let mut metadata := h.metadata
  let mut eliminators : Std.HashSet String := ∅
  let mut unpacks : Std.HashSet Nat := ∅
  for ((d,slot),i) in blocks.zipIdx do
    let (_,fields) ← payload d
    guard (d.params = [.ty])
    let elim := d.operatorName .dependent
    let op := operatorFor d (objectKey (h.objects.length + i)) fields
    table ← Subject.insert table elim op
    metadata := metadata.insert elim ["eliminator",toString (d.params.length+1)]
    eliminators := eliminators.insert elim
    unpacks := unpacks.insert slot
  let defs := blocks.map Prod.snd ++ functions.map Prod.fst ++ instances
  return ⟨table,metadata,slots,.ofList defs,eliminators,unpacks⟩

private def registry (r : Registration) :=
  registryFor r.header [(r.block,r.unpack)] ((r.methods ++ r.helpers).map (·.1,1))
    (r.instances.map (·.2.1))

structure Grouped.ObjectSite where
  slot : Nat
  node : Nat
  ty : Nat
  body : Option Nat

private structure State where
  seen : Std.HashSet String := ∅
  names : Std.HashSet String := ∅
  nodes : Array Explicit.Entry := #[]
  tags : Array Subject.Tags := #[]
  order : Array Visit := #[]
  rows : Array TermRow := #[]
  sites : List BodySite := []
  objects : List Grouped.ObjectSite := []
  eliminators : Std.HashMap String (Nat × Nat) := ∅
  unpacked : Std.HashMap Nat (Nat × Nat × Nat) := ∅

private def State.inspect (s : State) (i : Nat) : Option (Raw × List String) := do
  return ((← s.nodes[i]?).raw,(← s.tags[i]?) [])

private def declaration (r : GraphTable) (s : State) (fields : List String)
    (name ty : String) (info : List String) (body : Option String) : Option State := do
  guard (!s.names.contains name)
  let sym ← r.symbols[name]?
  let i ← number ty
  guard (s.inspect i = some (sym.ty,sym.binders) ∧ info = r.metadata.getD name [])
  let mut refs := [i+1]
  let mut sites := s.sites
  let mut objects := s.objects
  let mut eliminators := s.eliminators
  let mut unpacked := s.unpacked
  let mut row := TermRow.syntaxRow fields
  if let some slot := r.slots[name]? then
    row := .object slot
    guard (body.isSome = r.definitions.contains slot)
    let mut addr := none
    if let some t := body then
      let j ← number t
      guard (j < s.nodes.size)
      addr := some j
      refs := [i+1,j+1]
      if r.unpacks.contains slot then
        unpacked := unpacked.insert slot (s.nodes.size,i,j)
      else sites := ⟨slot,s.nodes.size+1,j+1⟩ :: sites
    objects := ⟨slot,s.nodes.size,i,addr⟩ :: objects
  else
    guard body.isNone
    if r.eliminators.contains name then
      row := .omitted
      eliminators := eliminators.insert name (s.nodes.size,i)
  return { s with
    names := s.names.insert name, nodes := s.nodes.push ⟨sym.head,1,1⟩,
    tags := s.tags.push id, order := s.order.push ⟨refs,true⟩, rows := s.rows.push row,
    sites, objects, eliminators, unpacked }

private def lineFields (r : GraphTable) (s : State) (text : String) (fields : List String) :
    Option State := do
  guard (s.nodes.size < 16384 && !s.seen.contains text)
  let s := {s with seen := s.seen.insert text}
  match fields with
  | "const" :: name :: ty :: info => declaration r s fields name ty info none
  | ["def",name,ty,body] => declaration r s fields name ty [] (some body)
  | _ =>
    let (node,tags,refs) ← Subject.ordinary s.nodes s.tags fields
    guard (node.size ≤ 32768 ∧ node.depth ≤ 256)
    return { s with
      nodes := s.nodes.push node, tags := s.tags.push tags,
      order := s.order.push ⟨refs.map (·+1),true⟩, rows := s.rows.push (.syntaxRow fields) }

private def line (r : GraphTable) (s : State) (text : String) : Option State :=
  lineFields r s text (text.splitOn " ")

-- Descend through every argument, stopping only at a checked global.
-- A shared row used inside and outside the unpack is checked in both
-- views. In particular no application of the operator can escape.
private def slice (s : State) (roots : List Nat) : Option (Array TermRow) := do
  let mut live := Std.HashSet.ofList roots
  let mut rows := s.rows
  for offset in [:rows.size] do
    let i := rows.size - 1 - offset
    match ← rows[i]? with
    | .object _ => pure ()
    | .omitted => guard (!live.contains (i+1))
    | .syntaxRow _ =>
      if live.contains (i+1) then
        for j in (← s.order[i]?).children do live := live.insert j
      else rows := rows.setIfInBounds i .omitted
  return rows

private structure Parsed where
  source : Array String
  goal : Nat
  term : Nat
  state : State

private def parseWith (h : Header) (authority : Option GraphTable) (dag : String) : Option Parsed := do
  let (lines,["bind",name,a,t]) ← Subject.split dag | failure
  guard (name = h.name)
  let table ← authority
  let s ← lines.foldlM (line table) {}
  let goal ← number a
  let term ← number t
  let target := h.target
  guard (s.inspect goal = some (target.dataRaw,Subject.visibility target) ∧
    postorder s.order [goal+1,term+1])
  return ⟨lines.toArray,goal,term,s⟩

private def parseRows (r : Registration) := parseWith r.header (registry r)

-- Retain the original zero-based row numbers and binder visibility.
structure RawRows where
  source : Array String
  inspect : Nat → Option (Raw × List String)

private def Parsed.raw (p : Parsed) : RawRows := ⟨p.source,p.state.inspect⟩

def rawRows (r : Registration) (dag : String) : Option RawRows :=
  (parseRows r dag).map Parsed.raw

def Isolated (g : Graph) (i : Nat) : Prop :=
  (g.code i).isNone ∧ (g.typeForm i).isNone ∧ (g.index i).isNone ∧
  (g.family i).isNone ∧ (g.atom i).isNone ∧ (g.projection i).isNone

instance (g : Graph) (i : Nat) : Decidable (Isolated g i) := by
  unfold Isolated
  infer_instance

-- A class projection consumes a private elimination, with no slot
-- assigned to its head in the ordinary term graph. Its unpacker has
-- the slot annotated by the source registration.
def BlockAt (h : Header) (d : DataBlock) (slot key : Nat) (rows : RawRows) (g : Graph)
    (fields : Form) (name : String) (op kind unpack ty body : Nat) : Prop :=
  let label := d.operatorName .dependent
  let u := unpackTy d.head fields
  kind < op ∧ op < body ∧ body < unpack ∧ ty < unpack ∧
  rows.source[op]? = some s!"const {label} {kind} eliminator 2" ∧
  rows.inspect kind = some (Eliminators.generated d.family .dependent,(operatorFor d key fields).binders) ∧
  rows.inspect op = some (.atom key,[]) ∧ Isolated g (op+1) ∧
  h.objects[slot]? = some (name,u) ∧
  rows.source[unpack]? = some s!"def {name} {ty} {body}" ∧
  rows.inspect ty = some (u.dataRaw,Subject.visibility u) ∧
  rows.inspect body = some (unpackFor key fields,Subject.visibility fields) ∧
  Isolated g (body+1) ∧ g.code (unpack+1) = some (.global slot)

instance (h d slot key rows g fields name op kind unpack ty body) :
    Decidable (BlockAt h d slot key rows g fields name op kind unpack ty body) := by
  unfold BlockAt
  infer_instance

abbrev GeneratedAt (r : Registration) (rows : RawRows) (g : Graph)
    (fields : Form) (name : String) (op kind unpack ty body : Nat) : Prop :=
  BlockAt r.header r.block r.unpack (hiddenKey r) rows g fields name op kind unpack ty body

-- Match every reached definition site to its original row. The class
-- signatures use source order even when the graph interleaves methods,
-- helpers and evidence for different carriers.
def DefinitionAt (r : Registration) (rows : RawRows) (site : BodySite) :=
  ∃ name ty, ∃ kind : Nat, r.header.objects[site.slot]? = some (name,ty) ∧
    rows.source[site.node-1]? = some s!"def {name} {kind} {site.body-1}"

private def inspectSite (r : Registration) (rows : RawRows) (site : BodySite) :
    Option (PLift (DefinitionAt r rows site)) := do
  match src : r.header.objects[site.slot]? with
  | none => failure
  | some (name,ty) =>
    let ["def",_,k,_] := (← rows.source[site.node-1]?).splitOn " " | failure
    let kind ← number k
    if eq : rows.source[site.node-1]? = some s!"def {name} {kind} {site.body-1}" then
      return ⟨name,ty,kind,src,eq⟩
    failure

def Generated (r : Registration) (dag : String) (g : Graph) (sites : List BodySite) : Prop :=
  ∃ rows fields ctor name op kind unpack ty body,
    rawRows r dag = some rows ∧
    (∃ a t, Subject.split dag = some (rows.source.toList,["bind",r.header.name,a,t])) ∧
    (∀ site ∈ sites, DefinitionAt r rows site) ∧
    r.block.params = [.ty] ∧
    r.block.ctors = [(ctor,ctorTy r.block.head fields)] ∧
    GeneratedAt r rows g fields name op kind unpack ty body

private def inspectBlock (h : Header) (d : DataBlock) (slot key : Nat) (p : Parsed) (g : Graph) :
    Option (PLift (∃ fields ctor name op kind unpack ty body,
      d.params = [.ty] ∧ d.ctors = [(ctor,ctorTy d.head fields)] ∧
      BlockAt h d slot key p.raw g fields name op kind unpack ty body)) := do
  let (ctor,fields) ← payload d
  let (name,_) ← h.objects[slot]?
  let (op,kind) ← p.state.eliminators[d.operatorName .dependent]?
  let (unpack,ty,body) ← p.state.unpacked[slot]?
  if ok : d.params = [.ty] ∧ d.ctors = [(ctor,ctorTy d.head fields)] ∧
      BlockAt h d slot key p.raw g fields name op kind unpack ty body then
    return ⟨fields,ctor,name,op,kind,unpack,ty,body,ok⟩
  failure

private def inspectGenerated (r : Registration) :=
  inspectBlock r.header r.block r.unpack (hiddenKey r)

private def projectWith (h : Header) (p : Parsed) : Option Graph := do
  let roots := p.state.sites.map BodySite.body
  let rows ← slice p.state ((p.term+1) :: roots)
  termGraph h rows roots (p.term+1)

private def projectGraph (r : Registration) (p : Parsed) : Option (Graph × List BodySite) := do
  let g ← projectWith r.header p
  let _ ← inspectGenerated r p g
  guard (p.state.sites.reverse.all fun site => (inspectSite r p.raw site).isSome)
  return (g,p.state.sites.reverse)

def readGraph (r : Registration) (dag : String) : Option (Graph × List BodySite) :=
  (parseRows r dag).bind (projectGraph r)

private theorem numeral {s i} (ok : number s = some i) : s = toString i := by
  simp [number,guard,Option.bind_eq_some_iff] at ok
  exact ok.2.2

private theorem parseWith_footer {h authority dag p} (ok : parseWith h authority dag = some p) :
    Subject.split dag = some (p.source.toList,["bind",h.name,toString p.goal,toString p.term]) := by
  unfold parseWith at ok
  obtain ⟨⟨ls,tail⟩,splitAt,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest <;> try contradiction
  rename_i lines name a t fields
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨rfl,_,_,_,_,goal,aRead,term,tRead,_,_,rfl⟩ := rest
  rw [numeral aRead,numeral tRead] at fields
  simpa using splitAt.trans (congrArg some fields)

def CheckedRows (r : Registration) (rows : RawRows) (g : Graph) (sites : List BodySite) : Prop :=
  (∀ site ∈ sites, DefinitionAt r rows site) ∧
  ∃ fields ctor name op kind unpack ty body,
    r.block.params = [.ty] ∧ r.block.ctors = [(ctor,ctorTy r.block.head fields)] ∧
    GeneratedAt r rows g fields name op kind unpack ty body

private theorem projected {r p g sites} (ok : projectGraph r p = some (g,sites)) :
    CheckedRows r p.raw g sites := by
  simp only [projectGraph,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,valid,_,_,checked,done⟩ := ok
  cases done
  obtain ⟨fields,ctor,name,op,kind,unpack,ty,body,exact⟩ := valid.down
  refine ⟨?_,fields,ctor,name,op,kind,unpack,ty,body,exact⟩
  intro site hit
  have tested := (List.all_eq_true.mp (by simpa [guard,Option.isSome_iff_ne_none] using checked :
    p.state.sites.reverse.all (fun e => (inspectSite r p.raw e).isSome) = true)) site hit
  obtain ⟨out,_⟩ := Option.isSome_iff_exists.mp tested
  exact out.down

theorem generated {r dag g sites} (ok : readGraph r dag = some (g,sites)) :
    Generated r dag g sites := by
  obtain ⟨p,parsed,opened⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨checked,fields,ctor,name,op,kind,unpack,ty,body,exact⟩ := projected opened
  exact ⟨p.raw,fields,ctor,name,op,kind,unpack,ty,body,by simp [rawRows,parsed],
    ⟨_,_,parseWith_footer parsed⟩,checked,exact⟩

#print axioms generated

-- Reserve the first object key above the header for the private
-- class eliminator. The four foundation symbols follow it.
def foundationKeys (r : Registration) : Foundation.Keys :=
  let n := r.header.objects.length
  ⟨objectKey (n+1),objectKey (n+2),objectKey (n+3),objectKey (n+4)⟩

theorem foundation_key (r : Registration) (op : Foundation.Op) :
    hiddenKey r < (foundationKeys r).key op ∧ (foundationKeys r).key op % 3 = 2 := by
  cases op <;> simp [hiddenKey,foundationKeys,Foundation.Keys.key,objectKey]

theorem foundation_distinct (r : Registration) {i j : Foundation.Op}
    (same : (foundationKeys r).key i = (foundationKeys r).key j) : i = j := by
  cases i <;> cases j <;> simp [foundationKeys,Foundation.Keys.key,objectKey] at same ⊢ <;> omega

#print axioms foundation_key
#print axioms foundation_distinct

structure FoundationSite where
  node : Nat
  ty : Nat
  body : Nat

private abbrev Sites := List (Foundation.Op × FoundationSite)

-- The raw view alone may refer to the four definitions. Keep their
-- edges for postorder and their addresses for exact inspection below.
private def foundationLine (table : GraphTable) (keys : Foundation.Keys)
    (acc : State × Sites) (text : String) : Option (State × Sites) := do
  let (s,sites) := acc
  let fields := text.splitOn " "
  if let ["def",name,ty,body] := fields then
    if let some op := Foundation.parse name then
      guard (s.nodes.size < 16384 && !s.names.contains name && !table.symbols.contains name)
      let i ← number ty
      let j ← number body
      guard (i < s.nodes.size ∧ j < s.nodes.size)
      let next := { s with
        names := s.names.insert name, seen := s.seen.insert text,
        nodes := s.nodes.push ⟨.atom (keys.key op),1,1⟩, tags := s.tags.push id,
        order := s.order.push ⟨[i+1,j+1],true⟩, rows := s.rows.push .omitted }
      return (next,(op,⟨s.nodes.size,i,j⟩)::sites)
  return (← lineFields table s text fields,sites)

structure FoundationFrame where
  rows : RawRows
  goal : Nat
  term : Nat
  atOp : Foundation.Op → Option FoundationSite

structure FoundationRows extends FoundationFrame where
  inner : Option Nat
  body : Nat
  packed : Nat
  args : Nat
  caller : Nat
  witness : Nat

-- In both presentations the last two applications supply the payload
-- and its erased proof. The Church presentation puts them under the
-- result type and continuation binders. Retain every original edge.
private def application (rows : Array String) (i : Nat) : Option (Nat × Nat) := do
  let ["app",a,b] := (← rows[i]?).splitOn " " | failure
  return (← number a,← number b)

private def packageBody (rows : Array String) (term : Nat) : Option (Option Nat × Nat) := do
  let ["lam",arg] := (← rows[term]?).splitOn " " | return (none,term)
  let inner ← number arg
  let ["lam",body] := (← rows[inner]?).splitOn " " | failure
  return (some inner,← number body)

-- The two footers select different subterms. Authenticate the entire
-- declaration prefix and both roots before either selection.
private structure Scanned where
  source : Array String
  state : State
  sites : Sites
  goal : Nat
  term : Nat

private def Scanned.frame (s : Scanned) : FoundationFrame :=
  ⟨⟨s.source,s.state.inspect⟩,s.goal,s.term,fun op => s.sites.lookup op⟩

private def Scanned.atRoot (s : Scanned) (root : Nat) : Parsed := ⟨s.source,s.goal,root,s.state⟩

private def scanFor (h : Header) (authority : Option GraphTable) (keys : Foundation.Keys)
    (dag : String) : Option Scanned := do
  let (lines,["bind",name,a,t]) ← Subject.split dag | failure
  guard (name = h.name)
  let table ← authority
  let (s,sites) ← lines.foldlM (foundationLine table keys) ({},[])
  let goal ← number a
  let term ← number t
  guard (postorder s.order [goal+1,term+1])
  return ⟨lines.toArray,s,sites,goal,term⟩

private def scanPrefix (r : Registration) := scanFor r.header (registry r) (foundationKeys r)

private def Scanned.package (p : Scanned) : Option (Parsed × FoundationRows) := do
  let rows := p.source
  let (inner,body) ← packageBody rows p.term
  let (packed,witness) ← application rows body
  let (args,caller) ← application rows packed
  return (p.atRoot caller,⟨p.frame,inner,body,packed,args,caller,witness⟩)

private def scanFoundation (r : Registration) (dag : String) :=
  (scanPrefix r dag).bind Scanned.package

def FoundationFrame.definition (p : FoundationFrame) (k : Foundation.Keys)
    (g : Graph) (required : Foundation.Op → Bool) (op : Foundation.Op) : Prop :=
  match p.atOp op with
  | none => required op = false
  | some s =>
    required op = true ∧ s.ty < s.node ∧ s.body < s.node ∧
    p.rows.source[s.node]? = some s!"def {op.name} {s.ty} {s.body}" ∧
    p.rows.inspect s.ty = some (Foundation.decl k op).1 ∧
    p.rows.inspect s.body = some (Foundation.decl k op).2 ∧
    p.rows.inspect s.node = some (.atom (k.key op),[]) ∧ Isolated g (s.node+1)

instance (p k g required op) : Decidable (FoundationFrame.definition p k g required op) := by
  unfold FoundationFrame.definition
  split <;> infer_instance

private instance (p k g required) : Decidable (∀ op, FoundationFrame.definition p k g required op) := by
  let valid := FoundationFrame.definition p k g required
  apply decidable_of_iff (valid .eq ∧ valid .refl ∧ valid .refine ∧ valid .pack)
  constructor
  · rintro ⟨a,b,c,d⟩ op
    cases op <;> assumption
  · exact fun h => ⟨h _,h _,h _,h _⟩

private theorem FoundationFrame.presence {p : FoundationFrame} {k g required}
    (sites : ∀ op, p.definition k g required op) :
    ∀ op, (p.atOp op).isSome = required op := by
  intro op
  have site := sites op
  unfold FoundationFrame.definition at site
  cases hit : p.atOp op <;> rw [hit] at site
  · exact site.symm
  · exact site.1.symm

def FoundationRows.binders (p : FoundationRows) : Prop :=
  match p.inner with
  | none => p.term = p.body
  | some i =>
    p.body < i ∧ i < p.term ∧
    p.rows.source[p.term]? = some s!"lam {i}" ∧
    p.rows.source[i]? = some s!"lam {p.body}" ∧
    p.rows.source[p.args]? = some "var 0"

private instance (p : FoundationRows) : Decidable p.binders := by
  unfold FoundationRows.binders
  split <;> infer_instance

-- Rechecking the payload outside the two lambda binders must never
-- capture a reference to the result type or its continuation.
open Eliminators in
private instance (f : Raw) : Decidable (Scoped 0 f) := by
  apply decidable_of_iff ((refs 0 f).all (fun r => match r with
    | .global _ => true
    | .bound _ => false) = true)
  rw [List.all_eq_true]
  constructor
  · intro ok i hit
    exact False.elim (Bool.false_ne_true (ok (.bound i) hit))
  · intro ok r hit
    cases r with
    | global => rfl
    | bound i => exact False.elim (Nat.not_lt_zero i (ok i hit))

-- The tree of erased arguments follows the source products, with one
-- choice of reflexivity proof per leaf. There is only one payload edge.
open Foundation (Samples)
variable {s : Samples Raw}

def FoundationRows.between (p : FoundationRows) (k : Foundation.Keys)
    (input color f : Raw) (g : Graph) (i : s.Intro) : Prop :=
  i.church = p.inner.isSome ∧
  g.root = p.caller+1 ∧ p.binders ∧ p.args < p.packed ∧
  p.caller < p.packed ∧ p.packed < p.body ∧ p.witness < p.body ∧
  p.rows.source[p.body]? = some s!"app {p.packed} {p.witness}" ∧
  p.rows.source[p.packed]? = some s!"app {p.args} {p.caller}" ∧
  p.rows.inspect p.goal = some (s.goalAt k input color) ∧
  p.rows.inspect p.term = some (i.termAt k input color f) ∧
  p.rows.inspect p.caller = some (f,[]) ∧ Eliminators.Scoped 0 f ∧
  p.rows.inspect p.witness = some (i.proof k color,[]) ∧
  ∀ op, p.definition k g i.required op

private instance (p k input color f g) (i : s.Intro) :
    Decidable (FoundationRows.between p k input color f g i) := by
  unfold FoundationRows.between
  infer_instance

theorem FoundationRows.between.selected {p : FoundationRows} {k input color f g} {i : s.Intro}
    (ok : p.between k input color f g i) :
    Eliminators.Scoped 0 f ∧ p.rows.inspect p.goal = some (s.goalAt k input color) ∧
      p.rows.inspect p.term = some (i.termAt k input color f) ∧
      p.rows.inspect p.caller = some (f,[]) ∧
      p.rows.inspect p.witness = some (i.proof k color,[]) ∧
      ∀ op, (p.atOp op).isSome = i.required op := by
  obtain ⟨_,_,_,_,_,_,_,_,_,goal,term,caller,closed,proof,sites⟩ := ok
  exact ⟨closed,goal,term,caller,proof,FoundationFrame.presence sites⟩

def FoundationRows.samplesAt (p : FoundationRows) (k : Foundation.Keys)
    (color f : Raw) (g : Graph) (i : s.Intro) : Prop :=
  p.between k color color f g i

private instance (p k color f g) (i : s.Intro) :
    Decidable (FoundationRows.samplesAt p k color f g i) := by
  unfold FoundationRows.samplesAt
  infer_instance

theorem FoundationRows.samplesAt.selected {p : FoundationRows} {k color f g} {i : s.Intro}
    (ok : p.samplesAt k color f g i) :
    Eliminators.Scoped 0 f ∧ p.rows.inspect p.goal = some (s.goal k color) ∧
      p.rows.inspect p.term = some (i.term k color f) ∧
      p.rows.inspect p.caller = some (f,[]) ∧
      p.rows.inspect p.witness = some (i.proof k color,[]) ∧
      ∀ op, (p.atOp op).isSome = i.required op := by
  exact FoundationRows.between.selected (input := color) (color := color) ok

#print axioms FoundationRows.between.selected
#print axioms FoundationRows.samplesAt.selected

def foundationGraph (r : Registration) (dag : String) :
    Option (FoundationRows × Graph × List BodySite) := do
  let (p,rows) ← scanFoundation r dag
  return (rows,← projectGraph r p)

-- The ordinary row decoder has bounded the expanded size and depth,
-- charging both children even when they point to the same earlier row.
-- Read the witness in source order, without enumerating introductions.
def readSamples (r : Registration) (color : Raw) (s : Samples Raw) (dag : String) :
    Option (Graph × List BodySite) := do
  let (p,g,sites) ← foundationGraph r dag
  let f ← g.expand 256 g.root
  let (proof,_) ← p.rows.inspect p.witness
  let i ← s.readIntro (foundationKeys r) color p.inner.isSome proof
  guard (p.samplesAt (foundationKeys r) color f g i)
  return (g,sites)

def SamplesAt (r : Registration) (color : Raw) (s : Samples Raw) (dag : String)
    (g : Graph) (sites : List BodySite) (f : Raw) : Prop :=
  ∃ p, foundationGraph r dag = some (p,g,sites) ∧
    Subject.split dag = some (p.rows.source.toList,["bind",r.header.name,toString p.goal,toString p.term]) ∧
    CheckedRows r p.rows g sites ∧ ∃ i : s.Intro, p.samplesAt (foundationKeys r) color f g i

private theorem prefix_rows {h authority k dag p} (ok : scanFor h authority k dag = some p) :
    Subject.split dag = some (p.source.toList,["bind",h.name,toString p.goal,toString p.term]) := by
  unfold scanFor at ok
  obtain ⟨⟨ls,tail⟩,splitAt,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest <;> try contradiction
  rename_i lines name a t fields
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨rfl,_,_,_,_,_,goal,aRead,term,tRead,_,rfl⟩ := rest
  rw [numeral aRead,numeral tRead] at fields
  simpa using splitAt.trans (congrArg some fields)

private theorem foundation_rows {r dag p g sites} (ok : foundationGraph r dag = some (p,g,sites)) :
    Subject.split dag = some (p.rows.source.toList,["bind",r.header.name,toString p.goal,toString p.term]) ∧
    CheckedRows r p.rows g sites := by
  simp only [foundationGraph,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨v,rows⟩,parsed,_,checked,done⟩ := ok
  cases done
  simp only [scanFoundation,Scanned.package,Option.bind_eq_bind,Option.bind_eq_some_iff] at parsed
  obtain ⟨p,hit,_,_,_,_,_,_,done⟩ := parsed
  cases done
  exact ⟨prefix_rows hit,projected checked⟩

theorem readSamples_iff {r color dag g sites} :
    readSamples r color s dag = some (g,sites) ↔
      ∃ f, g.expand 256 g.root = some f ∧ SamplesAt r color s dag g sites f := by
  simp only [readSamples,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨p,_,_⟩,decoded,f,expanded,⟨_,_⟩,_,i,_,_,packed,done⟩
    cases done
    obtain ⟨rows,checked⟩ := foundation_rows decoded
    exact ⟨f,expanded,p,decoded,rows,checked,i,by simpa [guard] using packed⟩
  · rintro ⟨f,expanded,p,decoded,_,_,i,packed⟩
    obtain ⟨_,_,_,_,proof,_⟩ := packed.selected
    exact ⟨(p,g,sites),decoded,f,expanded,(_,[]),proof,i,
      Samples.readIntro_iff.mpr ⟨packed.1,rfl⟩,(),by simp [guard,packed],rfl⟩

theorem samples_read {r color dag g sites}
    (ok : readSamples r color s dag = some (g,sites)) :
    ∃ f, g.expand 256 g.root = some f ∧ SamplesAt r color s dag g sites f :=
  readSamples_iff.mp ok

theorem samples_size {r color dag g sites}
    (ok : readSamples r color s dag = some (g,sites)) : dag.utf8ByteSize ≤ 262144 := by
  obtain ⟨_,_,_,_,split,_⟩ := samples_read ok
  obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp split
  exact (TextRecord.framed_iff.mp rows).1

#print axioms readSamples_iff
#print axioms samples_read
#print axioms samples_size

-- The caller is the left operand of the goal. The witness is either
-- reflexivity at the same carrier and result addresses, or its normal form.
inductive EqualityProof where
  | refl (op fn : Nat)
  | identity (inner arg : Nat)

def EqualityProof.intro : EqualityProof → Foundation.Intro
  | .refl .. => ⟨false,false⟩
  | .identity .. => ⟨false,true⟩

structure EqualityRows extends FoundationFrame where
  op : Nat
  base : Nat
  applied : Nat
  carrier : Nat
  lhs : Nat
  rhs : Nat
  proof : EqualityProof

private def readProofSite (rows : Array String) (term : Nat) : Option EqualityProof := do
  if let ["lam",arg] := (← rows[term]?).splitOn " " then
    let inner ← number arg
    let ["lam",v] := (← rows[inner]?).splitOn " " | failure
    return .identity inner (← number v)
  let (fn,_) ← application rows term
  return .refl (← application rows fn).1 fn

private def equalityRows (p : Scanned) : Option EqualityRows := do
  let (applied,rhs) ← application p.source p.goal
  let (base,lhs) ← application p.source applied
  let (op,carrier) ← application p.source base
  return ⟨p.frame,op,base,applied,carrier,lhs,rhs,← readProofSite p.source p.term⟩

def equalityGraph (r : Registration) (dag : String) :
    Option (EqualityRows × Graph × List BodySite) := do
  let p ← scanPrefix r dag
  let rows ← equalityRows p
  return (rows,← projectGraph r (p.atRoot rows.lhs))

def equalityRequired (i : Foundation.Intro) : Foundation.Op → Bool
  | .eq => true
  | .refl => !i.identity
  | .refine | .pack => false

def EqualityRows.edge (p : EqualityRows) (node fn arg : Nat) : Prop :=
  fn < node ∧ arg < node ∧ p.rows.source[node]? = some s!"app {fn} {arg}"

instance (p node fn arg) : Decidable (EqualityRows.edge p node fn arg) := by
  unfold EqualityRows.edge
  infer_instance

def EqualityRows.witness (p : EqualityRows) : Prop :=
  match p.proof with
  | .refl op fn =>
    (p.atOp .refl).map FoundationSite.node = some op ∧
    p.edge fn op p.carrier ∧ p.edge p.term fn p.rhs
  | .identity inner arg =>
    arg < inner ∧ inner < p.term ∧
    p.rows.source[p.term]? = some s!"lam {inner}" ∧
    p.rows.source[inner]? = some s!"lam {arg}" ∧
    p.rows.source[arg]? = some "var 0"

private instance (p : EqualityRows) : Decidable p.witness := by
  unfold EqualityRows.witness
  split <;> infer_instance

def EqualityRows.equalityAt (p : EqualityRows) (k : Foundation.Keys)
    (carrier lhs rhs : Raw) (g : Graph) (i : Foundation.Intro) : Prop :=
  p.proof.intro = i ∧ g.root = p.lhs+1 ∧
  p.rows.inspect p.goal = some (Foundation.equal k carrier lhs rhs,[]) ∧
  p.rows.inspect p.term = some (i.proof k carrier rhs,[]) ∧
  p.rows.inspect p.lhs = some (lhs,[]) ∧
  p.rows.inspect p.carrier = some (carrier,[]) ∧ p.rows.inspect p.rhs = some (rhs,[]) ∧
  (p.atOp .eq).map FoundationSite.node = some p.op ∧
  p.edge p.base p.op p.carrier ∧ p.edge p.applied p.base p.lhs ∧ p.edge p.goal p.applied p.rhs ∧
  p.witness ∧ Eliminators.Scoped 0 lhs ∧
  ∀ op, p.definition k g (equalityRequired i) op

private instance (p k carrier lhs rhs g i) :
    Decidable (EqualityRows.equalityAt p k carrier lhs rhs g i) := by
  unfold EqualityRows.equalityAt
  infer_instance

theorem EqualityRows.equalityAt.selected {p : EqualityRows} {k carrier lhs rhs g i}
    (ok : p.equalityAt k carrier lhs rhs g i) :
    i.church = false ∧ g.root = p.lhs+1 ∧
    p.rows.inspect p.goal = some (Foundation.equal k carrier lhs rhs,[]) ∧
    p.rows.inspect p.term = some (i.proof k carrier rhs,[]) ∧
    p.rows.inspect p.lhs = some (lhs,[]) ∧
    ∀ op, (p.atOp op).isSome = equalityRequired i op := by
  obtain ⟨rfl,root,goal,term,left,_,_,_,_,_,_,_,_,sites⟩ := ok
  exact ⟨by cases p.proof <;> rfl,root,goal,term,left,FoundationFrame.presence sites⟩

def readEquality (r : Registration) (carrier rhs : Raw) (dag : String) :
    Option (Graph × List BodySite × Foundation.Intro) := do
  let (p,g,sites) ← equalityGraph r dag
  let lhs ← g.expand 256 g.root
  let i := p.proof.intro
  guard (p.equalityAt (foundationKeys r) carrier lhs rhs g i)
  return (g,sites,i)

def EqualityAt (r : Registration) (carrier rhs : Raw) (dag : String) (g : Graph)
    (sites : List BodySite) (lhs : Raw) (i : Foundation.Intro) : Prop :=
  ∃ p, equalityGraph r dag = some (p,g,sites) ∧
    Subject.split dag = some (p.rows.source.toList,["bind",r.header.name,toString p.goal,toString p.term]) ∧
    CheckedRows r p.rows g sites ∧ p.equalityAt (foundationKeys r) carrier lhs rhs g i

private theorem equality_rows {r dag p g sites} (ok : equalityGraph r dag = some (p,g,sites)) :
    Subject.split dag = some (p.rows.source.toList,["bind",r.header.name,toString p.goal,toString p.term]) ∧
    CheckedRows r p.rows g sites := by
  simp only [equalityGraph,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨s,hit,q,rows,_,checked,done⟩ := ok
  cases done
  simp only [equalityRows,Option.bind_eq_bind,Option.bind_eq_some_iff] at rows
  obtain ⟨_,_,_,_,_,_,_,_,done⟩ := rows
  cases done
  exact ⟨prefix_rows hit,projected checked⟩

theorem readEquality_iff {r carrier rhs dag g sites i} :
    readEquality r carrier rhs dag = some (g,sites,i) ↔
    ∃ lhs, g.expand 256 g.root = some lhs ∧ EqualityAt r carrier rhs dag g sites lhs i := by
  simp only [readEquality,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨p,_,_⟩,decoded,lhs,expanded,_,valid,done⟩
    cases done
    obtain ⟨rows,checked⟩ := equality_rows decoded
    exact ⟨lhs,expanded,p,decoded,rows,checked,by simpa [guard] using valid⟩
  · rintro ⟨lhs,expanded,p,decoded,_,_,valid⟩
    obtain rfl := valid.1
    exact ⟨(p,g,sites),decoded,lhs,expanded,(),by simp [guard,valid],rfl⟩

theorem equality_read {r carrier rhs dag g sites i}
    (ok : readEquality r carrier rhs dag = some (g,sites,i)) :
    ∃ lhs, g.expand 256 g.root = some lhs ∧ EqualityAt r carrier rhs dag g sites lhs i :=
  readEquality_iff.mp ok

theorem equality_size {r carrier rhs dag g sites i}
    (ok : readEquality r carrier rhs dag = some (g,sites,i)) : dag.utf8ByteSize ≤ 262144 := by
  obtain ⟨_,_,_,_,split,_⟩ := equality_read ok
  obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp split
  exact (TextRecord.framed_iff.mp rows).1

#print axioms EqualityRows.equalityAt.selected
#print axioms readEquality_iff
#print axioms equality_read
#print axioms equality_size

namespace Grouped

-- Source order allocates one private key per class. A caller can visit
-- the blocks in another order or share one unpacker across methods.
def hiddenKey (b : Bundle) (i : Nat) := objectKey (b.header.objects.length + i)

theorem hiddenKey_injective (b : Bundle) {i j} :
    hiddenKey b i = hiddenKey b j ↔ i = j := by
  unfold hiddenKey objectKey
  omega

theorem hiddenKey_fresh (b : Bundle) (i : Nat) {j} (slot : j < b.header.objects.length) :
    objectKey j < hiddenKey b i := by
  unfold hiddenKey objectKey
  omega

private def counts (b : Bundle) := b.functions.map fun a => (a.slot,a.keys.length)

private def tableFor (b : Bundle) :=
  registryFor b.header (b.classes.map fun d => (d.block,d.unpack))
    (counts b) (b.instances.map Evidence.slot)

private def parse (b : Bundle) := parseWith b.header (tableFor b)

structure Rows extends RawRows where
  goal : Nat
  term : Nat
  objects : List ObjectSite
  eliminators : Std.HashMap String (Nat × Nat)
  unpacked : Std.HashMap Nat (Nat × Nat × Nat)

@[inline] private def inspectedRows (p : Parsed) : Rows :=
  ⟨p.raw,p.goal,p.term,p.state.objects.reverse,p.state.eliminators,p.state.unpacked⟩

def rawRows (b : Bundle) (dag : String) := (parse b dag).map inspectedRows

-- Check the projected objects against the actual declaration rows.
-- Only ordinary bodies enter the public list of definition sites.
structure Authority where
  objects : Array (String × Form)
  metadata : Std.HashMap String (List String)
  arities : Std.HashMap Nat Nat
  bodies : Std.HashMap Nat Raw
  unpacks : Std.HashSet Nat

def Bundle.authority (b : Bundle) : Authority :=
  ⟨b.header.objects.toArray,b.header.metadata,.ofList (counts b),.ofList b.entries,
    .ofList (b.classes.map Block.unpack)⟩

def Authority.site (a : Authority) (o : ObjectSite) : Option BodySite := do
  guard (!a.unpacks.contains o.slot)
  return ⟨o.slot,o.node+1,(← o.body)+1⟩

def Authority.spelling (a : Authority) (p : Rows) (o : ObjectSite) (name : String) : Prop :=
  match o.body, a.unpacks.contains o.slot, a.bodies[o.slot]? with
  | none, false, none =>
    p.source[o.node]? = some (String.intercalate " "
      (["const",name,toString o.ty] ++ a.metadata.getD name []))
  | some j, true, none => p.unpacked[o.slot]? = some (o.node,o.ty,j)
  | some j, false, some raw =>
    j < o.node ∧ p.source[o.node]? = some s!"def {name} {o.ty} {j}" ∧
    p.inspect j = some (raw,[])
  | _, _, _ => False

instance (a p o name) : Decidable (Authority.spelling a p o name) := by
  unfold Authority.spelling
  split <;> infer_instance

def Authority.objectAt (a : Authority) (p : Rows) (g : Graph) (o : ObjectSite) : Prop :=
  match a.objects[o.slot]? with
  | none => False
  | some (name,ty) =>
    match objectTags a.arities[o.slot]? ty with
    | none => False
    | some tags =>
      o.ty < o.node ∧ p.inspect o.ty = some (ty.dataRaw,tags) ∧
      p.inspect o.node = some (.atom (objectKey o.slot),[]) ∧
      g.code (o.node+1) = some (.global o.slot) ∧ a.spelling p o name

instance (a p g o) : Decidable (Authority.objectAt a p g o) := by
  unfold Authority.objectAt
  split
  · infer_instance
  · split <;> infer_instance

def ObjectsAt (a : Authority) (p : Rows) (g : Graph) (sites : List BodySite) : Prop :=
  g.objects = p.objects.map ObjectSite.slot ∧
  sites = p.objects.filterMap a.site ∧ ∀ o ∈ p.objects, a.objectAt p g o

deriving instance DecidableEq for BodySite

instance (a p g sites) : Decidable (ObjectsAt a p g sites) := by
  unfold ObjectsAt
  infer_instance

def Installed (b : Bundle) (p : Rows) (g : Graph) (d : Block) (i : Nat) : Prop :=
  ∃ fields ctor name op kind unpack ty body,
    d.block.params = [.ty] ∧ d.block.ctors = [(ctor,ctorTy d.block.head fields)] ∧
    BlockAt b.header d.block d.unpack (hiddenKey b i) p.toRawRows g
      fields name op kind unpack ty body

def Absent (p : Rows) (live : Std.HashSet Nat) (d : Block) : Prop :=
  p.eliminators[d.block.operatorName .dependent]? = none ∧ p.unpacked[d.unpack]? = none ∧
  ∀ e ∈ d.methods, e.1 ∉ live

instance (p live d) : Decidable (Absent p live d) := by unfold Absent; infer_instance

-- Missing pairs are legal only for classes with no reached method.
-- A lone operator or unpacker can never be treated as unused.
def Covered (b : Bundle) (p : Rows) (g : Graph) (live : Std.HashSet Nat)
    (e : Block × Nat) : Prop :=
  Installed b p g e.1 e.2 ∨ Absent p live e.1

theorem Covered.installed {b p g d i m}
    (ok : Covered b p g (.ofList g.objects) (d,i)) (method : m ∈ d.methods)
    (used : m.1 ∈ g.objects) : Installed b p g d i := by
  rcases ok with yes | absent
  · exact yes
  · exact False.elim (absent.2.2 _ method (by simpa using used))

private def inspectPair (b : Bundle) (p : Parsed) (g : Graph) (live : Std.HashSet Nat)
    (e : Block × Nat) : Option (PLift (Covered b (inspectedRows p) g live e)) := do
  if ok : Absent (inspectedRows p) live e.1 then return ⟨.inr ok⟩
  let verified ← inspectBlock b.header e.1.block e.1.unpack (hiddenKey b e.2) p g
  return ⟨.inl verified.down⟩

def CallerAt (b : Bundle) (p : Rows) (g : Graph) (t : Raw) : Prop :=
  g.root = p.term+1 ∧
  p.inspect p.goal = some (b.header.target.dataRaw,Subject.visibility b.header.target) ∧
  p.inspect p.term = some (t,[])

instance (b p g t) : Decidable (CallerAt b p g t) := by unfold CallerAt; infer_instance

-- One projection checks declaration slots and live private rows for
-- both ordinary callers and callers selected inside a refinement.
private structure Projection (b : Bundle) (p : Parsed) where
  graph : Graph
  sites : List BodySite
  body : Raw
  expanded : graph.expand 256 graph.root = some body
  objects : ObjectsAt b.authority (inspectedRows p) graph sites
  blocks : ∀ e ∈ b.classes.zipIdx, Covered b (inspectedRows p) graph (.ofList graph.objects) e

private def projection (b : Bundle) (p : Parsed) : Option (Projection b p) := do
  let g ← projectWith b.header p
  let sites := p.state.sites.reverse
  let ⟨t,expanded⟩ ← (g.expand 256 g.root).attach
  if checked : ObjectsAt b.authority (inspectedRows p) g sites then
    let live := Std.HashSet.ofList g.objects
    if pairs : b.classes.zipIdx.all fun e => (inspectPair b p g live e).isSome then
      return ⟨g,sites,t,expanded,checked,fun e mem => by
        obtain ⟨verified,_⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp pairs e mem)
        exact verified.down⟩
  failure

private def project (b : Bundle) (p : Parsed) : Option (Graph × List BodySite) := do
  let r ← projection b p
  guard (CallerAt b (inspectedRows p) r.graph r.body)
  return (r.graph,r.sites)

def readGraph (b : Bundle) (dag : String) : Option (Graph × List BodySite) :=
  (parse b dag).bind (project b)

def Generated (b : Bundle) (dag : String) (g : Graph) (sites : List BodySite) : Prop :=
  ∃ p t, rawRows b dag = some p ∧
    Subject.split dag = some (p.source.toList,["bind",b.header.name,toString p.goal,toString p.term]) ∧
    g.expand 256 g.root = some t ∧ CallerAt b p g t ∧ ObjectsAt b.authority p g sites ∧
    ∀ e ∈ b.classes.zipIdx, Covered b p g (.ofList g.objects) e

theorem generated {b dag g sites} (ok : readGraph b dag = some (g,sites)) :
    Generated b dag g sites := by
  obtain ⟨p,parsed,result⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,_,rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_,checked,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact ⟨inspectedRows p,r.body,by simp [rawRows,parsed],parseWith_footer parsed,r.expanded,
    by simpa [guard] using checked,r.objects,r.blocks⟩

theorem caller_read {b dag g sites} (ok : readGraph b dag = some (g,sites)) :
    ∃ t, g.expand 256 g.root = some t := by
  obtain ⟨_,t,_,_,expanded,_⟩ := generated ok
  exact ⟨t,expanded⟩

theorem graph_size {b dag g sites} (ok : readGraph b dag = some (g,sites)) :
    dag.utf8ByteSize ≤ 262144 := by
  obtain ⟨_,_,_,split,_⟩ := generated ok
  obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp split
  exact (TextRecord.framed_iff.mp rows).1

private def scanPackage (b : Bundle) (k : Foundation.Keys) (dag : String) :=
  (scanFor b.header (tableFor b) k dag).bind Scanned.package

def packageRows (b : Bundle) (k : Foundation.Keys) (dag : String) :=
  (scanPackage b k dag).map fun p => (inspectedRows p.1,p.2)

-- Keep the original complete goal and term, even though the index
-- graph projects only the exact function payload and declarations.
structure Package (b : Bundle) (k : Foundation.Keys) (a z : Raw) (s : Samples Raw)
    (dag : String) where
  graph : Graph
  sites : List BodySite
  body : Raw
  intro : s.Intro
  expanded : graph.expand 256 graph.root = some body
  original : ∃ rows p, packageRows b k dag = some (rows,p) ∧
    Subject.split dag = some (p.rows.source.toList,["bind",b.header.name,toString p.goal,toString p.term]) ∧
    ObjectsAt b.authority rows graph sites ∧
    (∀ e ∈ b.classes.zipIdx, Covered b rows graph (.ofList graph.objects) e) ∧
    p.between k a z body graph intro

def readPackage (b : Bundle) (k : Foundation.Keys) (a z : Raw) (s : Samples Raw)
    (dag : String) : Option (Package b k a z s dag) := do
  let ⟨(p,rows),loaded⟩ ← (scanPackage b k dag).attach
  let r ← projection b p
  let (proof,_) ← rows.rows.inspect rows.witness
  let i ← s.readIntro k z rows.inner.isSome proof
  if checked : rows.between k a z r.body r.graph i then
    return ⟨r.graph,r.sites,r.body,i,r.expanded,inspectedRows p,rows,
      by rw [packageRows,loaded]; rfl,by
        simp only [scanPackage,Scanned.package,Option.bind_eq_bind,
          Option.bind_eq_some_iff,Option.pure_def] at loaded
        obtain ⟨_,hit,_,_,_,_,_,_,done⟩ := loaded
        cases done
        exact prefix_rows hit,r.objects,r.blocks,checked⟩
  failure

theorem Package.closed {b k a z s dag} (p : Package b k a z s dag) : Eliminators.Scoped 0 p.body := by
  obtain ⟨_,_,_,_,_,_,hit⟩ := p.original
  exact hit.selected.1

#print axioms readPackage
#print axioms Package.closed

#print axioms Covered.installed
#print axioms hiddenKey_injective
#print axioms hiddenKey_fresh
#print axioms generated
#print axioms caller_read
#print axioms graph_size

end Grouped

end No.EventText.Classes
