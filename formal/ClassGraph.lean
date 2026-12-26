import ClassLower
import SubjectGraph

/- The raw view includes the complete type-indexed eliminator. The
   object view shares addresses but exposes no private eliminator. -/
namespace No.EventText.Classes
open Explicit (Raw)

def hiddenKey (r : Registration) := objectKey r.header.objects.length

-- The generated class has one erased carrier and one constructor with
-- one field. Its branch binds the carrier and the complete payload.
-- Products inside the payload keep their original binder visibility.
def operator (r : Registration) (fields : Form) : Subject.Symbol :=
  ⟨.atom (hiddenKey r),Eliminators.generated r.block.family .dependent,
    ["pi","pi","arrow","implicit","pi","arrow","pi","pi"] ++ Subject.visibility fields⟩

def unpackBody (r : Registration) (fields : Form) : Raw :=
  let tuple := (fields.lift 1 0).dataRaw
  .lam (.lam (Eliminators.apps (.atom (hiddenKey r))
    [.lam (.lam tuple),.var 1,.var 0,.lam (.lam (.var 0))]))

private structure GraphTable where
  symbols : Std.HashMap String Subject.Symbol
  metadata : Std.HashMap String (List String)
  slots : Std.HashMap String Nat
  definitions : Std.HashSet Nat
  eliminator : String
  unpack : Nat

private def registry (r : Registration) : Option GraphTable := do
  let d := r.block
  let [(_, .all true (.arr false .one fields _))] := d.ctors | failure
  guard (d.params = [.ty])
  let functions := (r.methods ++ r.helpers).map Prod.fst
  let constrained := Std.HashSet.ofList functions
  let mut table ← Subject.types r.header
  let mut slots : Std.HashMap String Nat := ∅
  for ((name,f),i) in r.header.objects.zipIdx do
    let tags ← if constrained.contains i then do
        -- The dictionary parameter on methods and helpers is implicit w.
        let .all true (.arr true .many _ _) := f | failure
        pure (["implicit","implicit"] ++ (Subject.visibility f).drop 2)
      else pure (Subject.visibility f)
    table ← Subject.insert table name ⟨.atom (objectKey i),f.dataRaw,tags⟩
    slots := slots.insert name i
  let elim := d.operatorName .dependent
  table ← Subject.insert table elim (operator r fields)
  let metadata := r.header.metadata.insert elim ["eliminator",toString (d.params.length+1)]
  let defs := r.unpack :: functions ++ r.instances.map (·.2.1)
  return ⟨table,metadata,slots,.ofList defs,elim,r.unpack⟩

private structure State where
  seen : Std.HashSet String := ∅
  names : Std.HashSet String := ∅
  nodes : Array Explicit.Entry := #[]
  tags : Array Subject.Tags := #[]
  order : Array Visit := #[]
  rows : Array TermRow := #[]
  sites : List BodySite := []
  eliminator : Option (Nat × Nat) := none
  unpacked : Option (Nat × Nat × Nat) := none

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
  let mut eliminator := s.eliminator
  let mut unpacked := s.unpacked
  let mut row := TermRow.syntaxRow fields
  if let some slot := r.slots[name]? then
    row := .object slot
    guard (body.isSome = r.definitions.contains slot)
    if let some t := body then
      let j ← number t
      guard (j < s.nodes.size)
      refs := [i+1,j+1]
      if slot = r.unpack then
        unpacked := some (s.nodes.size,i,j)
      else sites := ⟨slot,s.nodes.size+1,j+1⟩ :: sites
  else
    guard body.isNone
    if name = r.eliminator then
      row := .omitted
      eliminator := some (s.nodes.size,i)
  return { s with
    names := s.names.insert name, nodes := s.nodes.push ⟨sym.head,1,1⟩,
    tags := s.tags.push id, order := s.order.push ⟨refs,true⟩, rows := s.rows.push row,
    sites, eliminator, unpacked }

private def line (r : GraphTable) (s : State) (text : String) : Option State := do
  guard (s.nodes.size < 16384 && !s.seen.contains text)
  let s := {s with seen := s.seen.insert text}
  let fields := text.splitOn " "
  match fields with
  | "const" :: name :: ty :: info => declaration r s fields name ty info none
  | ["def",name,ty,body] => declaration r s fields name ty [] (some body)
  | _ =>
    let (node,tags,refs) ← Subject.ordinary s.nodes s.tags fields
    guard (node.size ≤ 32768 ∧ node.depth ≤ 256)
    return { s with
      nodes := s.nodes.push node, tags := s.tags.push tags,
      order := s.order.push ⟨refs.map (·+1),true⟩, rows := s.rows.push (.syntaxRow fields) }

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
  term : Nat
  state : State

private def parseRows (r : Registration) (dag : String) : Option Parsed := do
  let (lines,["bind",name,a,t]) ← Subject.split dag | failure
  guard (name = r.header.name)
  let table ← registry r
  let s ← lines.foldlM (line table) {}
  let goal ← number a
  let term ← number t
  let target := r.header.target
  guard (s.inspect goal = some (target.dataRaw,Subject.visibility target) ∧
    postorder s.order [goal+1,term+1])
  return ⟨lines.toArray,term,s⟩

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
def GeneratedAt (r : Registration) (rows : RawRows) (g : Graph)
    (fields : Form) (name : String) (op kind unpack ty body : Nat) : Prop :=
  let d := r.block
  let label := d.operatorName .dependent
  let u := unpackTy d.head fields
  kind < op ∧ op < body ∧ body < unpack ∧ ty < unpack ∧
  rows.source[op]? = some s!"const {label} {kind} eliminator 2" ∧
  rows.inspect kind = some (Eliminators.generated d.family .dependent,(operator r fields).binders) ∧
  rows.inspect op = some (.atom (hiddenKey r),[]) ∧ Isolated g (op+1) ∧
  r.header.objects[r.unpack]? = some (name,u) ∧
  rows.source[unpack]? = some s!"def {name} {ty} {body}" ∧
  rows.inspect ty = some (u.dataRaw,Subject.visibility u) ∧
  rows.inspect body = some (unpackBody r fields,Subject.visibility fields) ∧
  Isolated g (body+1) ∧ g.code (unpack+1) = some (.global r.unpack)

instance (r rows g fields name op kind unpack ty body) :
    Decidable (GeneratedAt r rows g fields name op kind unpack ty body) := by
  unfold GeneratedAt
  infer_instance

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

private def payload (d : DataBlock) : Option (String × Form) := do
  let [(ctor, .all true (.arr false .one fields _))] := d.ctors | failure
  return (ctor,fields)

private def inspectGenerated (r : Registration) (p : Parsed) (g : Graph) :
    Option (PLift (∃ fields ctor name op kind unpack ty body,
      r.block.params = [.ty] ∧ r.block.ctors = [(ctor,ctorTy r.block.head fields)] ∧
      GeneratedAt r p.raw g fields name op kind unpack ty body)) := do
  let (ctor,fields) ← payload r.block
  let (name,_) ← r.header.objects[r.unpack]?
  let (op,kind) ← p.state.eliminator
  let (unpack,ty,body) ← p.state.unpacked
  if ok : r.block.params = [.ty] ∧ r.block.ctors = [(ctor,ctorTy r.block.head fields)] ∧
      GeneratedAt r p.raw g fields name op kind unpack ty body then
    return ⟨fields,ctor,name,op,kind,unpack,ty,body,ok⟩
  failure

def readGraph (r : Registration) (dag : String) : Option (Graph × List BodySite) := do
  let p ← parseRows r dag
  let roots := p.state.sites.map BodySite.body
  let rows ← slice p.state ((p.term+1) :: roots)
  let g ← termGraph r.header rows roots (p.term+1)
  let _ ← inspectGenerated r p g
  guard (p.state.sites.reverse.all fun site => (inspectSite r p.raw site).isSome)
  return (g,p.state.sites.reverse)

private theorem parsed_split {r dag p} (ok : parseRows r dag = some p) :
    ∃ a t, Subject.split dag = some (p.source.toList,["bind",r.header.name,a,t]) := by
  unfold parseRows at ok
  obtain ⟨⟨ls,tail⟩,splitAt,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest <;> try contradiction
  rename_i lines name a t fields
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨rfl,_,_,_,_,_,_,_,_,_,rfl⟩ := rest
  exact ⟨a,t,by simpa using splitAt.trans (congrArg some fields)⟩

theorem generated {r dag g sites} (ok : readGraph r dag = some (g,sites)) :
    Generated r dag g sites := by
  simp only [readGraph,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨p,parsed,_,_,_,_,valid,_,_,checked,done⟩ := ok
  cases done
  obtain ⟨fields,ctor,name,op,kind,unpack,ty,body,exact⟩ := valid.down
  refine ⟨p.raw,fields,ctor,name,op,kind,unpack,ty,body,by simp [rawRows,parsed],
    parsed_split parsed,?_,exact⟩
  intro site hit
  have tested := (List.all_eq_true.mp (by simpa [guard,Option.isSome_iff_ne_none] using checked :
    p.state.sites.reverse.all (fun e => (inspectSite r p.raw e).isSome) = true)) site hit
  obtain ⟨out,_⟩ := Option.isSome_iff_exists.mp tested
  exact out.down

#print axioms generated
end No.EventText.Classes
