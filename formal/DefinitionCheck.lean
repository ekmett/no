import SourceGraph
import DefinitionSource
import IndexEvents
import DataStep
import Literate

/- One ordered header and one dependency graph. The declarations belong
   to the source order even when the graph visits them out of order or
   two definitions share a body. Every body is annotated and verified
   before its own slot. Only absent definitions use a temporary graph. -/
namespace No.EventText.DefinitionChain
open Index IndexEvents IndexPositive
open Explicit (Raw)

-- Raw applications erase braces. Consult the declaration's original
-- products before accepting each source operand. Count only head
-- products, including anonymous arrows, never products in their domains.
private def dropProducts : Nat → Form → Option Form
  | 0, f => some f
  | n+1, .arr _ _ _ b | n+1, .all _ b | n+1, .allMotive _ _ b | n+1, .implicitNat b =>
    dropProducts n b
  | _, _ => none

private def hidden (types : Array Form) (target : Form) (depth : Nat) (t : Raw) : Bool := Id.run do
  let (head,args) := Eliminators.spine t
  let form ← match head with
    | .atom key =>
      let some f := types[key/3]? | return false
      pure f
    | .var i =>
      let some (.arr _ _ f _) := dropProducts (depth-1-i) target | return false
      pure f
    | _ => return false
  return match dropProducts args.length form with
  | some (.all true _) | some (.allMotive true ..) | some (.implicitNat _) => true
  | _ => false

def readBody (names : List String) (types : Array Form) (d : SourceBody) : Option Raw := do
  let target ← types[d.slot]?
  SourceOverlay.readBodyIn names d.tokens (hidden types target)

-- Use the caller's shared declaration tables. Only the strict prefix
-- is in scope at a body root. Check all declaration types once when
-- checking the caller, then inherit their closedness at each prefix.
def checkDefinition (s : Statement) (names : List String) (globals : List Ty)
    (d : SourceBody) (raw : Raw) (g : Graph) (root : Nat) : Option Unit := do
  guard (names[d.slot]? = some d.name)
  guard (g.expand 256 root = some raw ∧ Delta.earlier d.slot raw)
  let target ← s.declarations[d.slot]?
  let term ← annotate g 256 [] [] (s.declarations.take d.slot) root (some target)
  let before := globals.take d.slot
  guard (term.term.fits 0 && Index.check before (normal target) term.term)
  guard (Usage.run (term.term.flow (Index.signature before)) [] = some [])

def checkBody (s : Statement) (names : List String) (types : Array Form) (globals : List Ty)
    (d : SourceBody) (site : BodySite) : Option Unit := do
  guard (d.slot = site.slot ∧ 0 < site.body ∧ site.body < site.node)
  guard (s.graph.code site.node = some (.global d.slot))
  let raw ← readBody names types d
  checkDefinition s names globals d raw s.graph site.body

def checkUnused (h : Header) (s : Statement) (names : List String) (types : Array Form)
    (globals : List Ty) (d : SourceBody) : Option Unit := do
  let raw ← readBody names types d
  let g ← sourceGraph h raw
  checkDefinition s names globals d raw g g.root

def ordered (sites : List BodySite) :=
  sites.mergeSort fun x y => decide (x.slot ≤ y.slot)

-- The ordinary data objects form the prefix. The named definitions
-- occupy every later source slot. Select by actual graph globals so a
-- missing declaration edge cannot send a reachable body to checkUnused.
-- Callers inspecting the decoded graph can share the same read. Use
-- checkHeader_of_graph to link the result to the original graph text.
def checkGraph (h : Header) (defs : List SourceBody) (g : Graph) (sites : List BodySite) :
    Option Ty := do
  let s ← IndexEvents.model h g
  let goal ← IndexEvents.program s
  let globals := s.globals
  guard (Index.verify globals s.goal goal.term)
  let first := h.objects.length - defs.length
  guard (defs.length ≤ h.objects.length)
  guard (dataBefore h first && decide (defs.map SourceBody.slot = List.range' first defs.length))
  let names := h.objects.map Prod.fst
  let types := (h.objects.map Prod.snd).toArray
  let live := Std.HashSet.ofList g.objects
  let parts := defs.partition fun d => live.contains d.slot
  guard (parts.1.length = sites.length)
  guard ((parts.1.zip (ordered sites)).all fun (d,k) => (checkBody s names types globals d k).isSome)
  guard (parts.2.all fun d => (checkUnused h s names types globals d).isSome)
  return s.goal

def checkHeader (h : Header) (defs : List SourceBody) (dag : String) : Option Ty := do
  let (g,sites) ← definedGraph h defs dag
  checkGraph h defs g sites

theorem checkHeader_of_graph {h : Header} {defs : List SourceBody} {dag : String}
    {g : Graph} {sites : List BodySite} {t : Ty}
    (read : definedGraph h defs dag = some (g,sites)) (ok : checkGraph h defs g sites = some t) :
    checkHeader h defs dag = some t := by
  simp [checkHeader,read,ok]

def check (source dag : String) : Option Ty := do
  let (h,defs) ← definedHeader source
  checkHeader h defs dag

-- Only the caller's source path can select literate preprocessing.
def file (path text dag : String) : Option Ty := do
  check (← (Literate.source path text).toOption) dag

theorem file_iff {path text dag : String} {t : Ty} :
    file path text dag = some t ↔
      ∃ plain, Literate.source path text = .ok plain ∧ check plain dag = some t := by
  unfold file
  cases Literate.source path text <;> simp [Except.toOption]

#print axioms file_iff
end No.EventText.DefinitionChain
