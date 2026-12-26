import Applications
import ModuleAssembly
import DefinitionCheck

/- Verify every source body against the mixed plan's own declaration
   table. A private opening never determines which declarations to check. -/
namespace No.ModuleDeclarations
set_option autoImplicit false
open EventText EventText.ModuleAssembly
open Index IndexEvents IndexPositive

structure Body (a : Assembly) (decls : List Ty) (d : SourceBody) where
  raw : Explicit.Raw
  graph : Graph
  target : Ty
  term : Fragment graph [] graph.root
  named : (a.header.objects.map Prod.fst)[d.slot]? = some d.name
  written : DefinitionChain.readBody (a.header.objects.map Prod.fst)
    (a.header.objects.map Prod.snd).toArray d = some raw
  indexed : sourceGraph a.header raw = some graph
  actual : graph.expand 256 graph.root = some raw
  prior : Delta.earlier d.slot raw
  declared : decls[d.slot]? = some target
  annotated : annotate graph 256 [] [] (decls.take d.slot) graph.root (some target) = some term
  verified : Index.verify ((decls.map normal).take d.slot) (normal target) term.term

abbrev Definition (a : Assembly) (q : PlanTree.Program a.header) := Body a q.declarations

structure Derived (a : Assembly) (q : PlanTree.Program a.header) : Prop where
  leading : dataBefore a.header (a.header.objects.length - a.defs.length)
  extent : a.defs.length ≤ a.header.objects.length
  order : a.defs.map SourceBody.slot = List.range' (a.header.objects.length - a.defs.length) a.defs.length
  bodies : ∀ d ∈ a.defs, Nonempty (Definition a q d)

-- Only the graph is temporary. Share the plan's original declarations,
-- target and normalized globals across all source expressions.
private def body (h : Header) (q : PlanTree.Program h) (names : List String)
    (types : Array Form) (globals : List Ty) (d : SourceBody) : Option Unit := do
  let raw ← DefinitionChain.readBody names types d
  let g ← sourceGraph h raw
  DefinitionChain.checkDefinition ⟨g,q.declarations,q.target⟩ names globals d raw g g.root

private def derive (a : Assembly) (q : PlanTree.Program a.header) : Bool :=
  let first := a.header.objects.length - a.defs.length
  let names := a.header.objects.map Prod.fst
  let types := (a.header.objects.map Prod.snd).toArray
  let globals := q.declarations.map normal
  decide (a.defs.length ≤ a.header.objects.length) && dataBefore a.header first &&
    decide (a.defs.map SourceBody.slot = List.range' first a.defs.length) &&
    a.defs.all fun d => (body a.header q names types globals d).isSome

-- Definition-free headers keep their original relative interpretation.
-- Any source equation requires the mixed declaration table.
def check (a : Assembly) {frame : String} : Applications.Program frame a.header → Bool
  | .core .. => a.defs.isEmpty
  | .mixed q => a.defs.isEmpty || derive a q

def Checked (a : Assembly) {frame : String} : Applications.Program frame a.header → Prop
  | .core .. => a.defs = []
  | .mixed q => a.defs = [] ∨ Derived a q

variable {a : Assembly} {q : PlanTree.Program a.header}

private theorem body_ok {d : SourceBody}
    (ok : (body a.header q (a.header.objects.map Prod.fst)
      (a.header.objects.map Prod.snd).toArray (q.declarations.map normal) d).isSome) :
    Nonempty (Definition a q d) := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
  simp [body,DefinitionChain.checkDefinition,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,written,g,indexed,named,⟨actual,prior⟩,ty,declared,e,parsed,⟨fit,typed⟩,run⟩ := ok
  refine ⟨⟨raw,g,ty,e,?_,written,indexed,actual,prior,declared,parsed,?_⟩⟩
  · simpa using named
  -- The plan already checks closedness once, including any projections.
  have closed := (Bool.and_eq_true_iff.mp q.fits).1
  have target : (q.declarations.map normal)[d.slot]? = some (normal ty) := by simp [declared]
  have small := List.all_eq_true.mp closed _ (List.mem_of_getElem? target)
  have before : ((q.declarations.map normal).take d.slot).all (Ty.fits 0) :=
    List.all_eq_true.mpr fun _ m => List.all_eq_true.mp closed _ (List.mem_of_mem_take m)
  simp [Index.verify,before,small,fit,typed,run]

theorem checked {frame : String} {p : Applications.Program frame a.header}
    (pass : check a p = true) : Checked a p := by
  cases p with
  | core => simpa [check,Checked] using pass
  | mixed q =>
    simp [check,derive,List.all_eq_true] at pass
    rcases pass with empty | ⟨⟨⟨extent,leading⟩,order⟩,all⟩
    · exact Or.inl empty
    exact Or.inr ⟨leading,extent,order,fun d mem => body_ok (all d mem)⟩

theorem Derived.lookup (c : Derived a q) {j : Nat}
    (lower : a.header.objects.length - a.defs.length ≤ j) (upper : j < a.header.objects.length) :
    ∃ d ∈ a.defs, d.slot = j ∧ Nonempty (Definition a q d) := by
  have mem : j ∈ a.defs.map SourceBody.slot := by
    rw [c.order,List.mem_range']
    exact ⟨j - (a.header.objects.length - a.defs.length),by omega,by simp; omega⟩
  obtain ⟨d,hit,slot⟩ := List.mem_map.mp mem
  exact ⟨d,hit,slot,c.bodies d hit⟩

private theorem body_complete {d : SourceBody} (b : Definition a q d) :
    (body a.header q (a.header.objects.map Prod.fst) (a.header.objects.map Prod.snd).toArray
      (q.declarations.map normal) d).isSome := by
  have valid := b.verified
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq] at valid
  simp only [body,b.written,b.indexed,Option.bind_eq_bind,Option.bind_some,
    DefinitionChain.checkDefinition,b.named,b.actual,b.prior,b.declared,b.annotated]
  simp [guard,valid.1.1.2,valid.1.2,valid.2]

theorem check_iff {frame : String} {p : Applications.Program frame a.header} :
    check a p = true ↔ Checked a p := by
  refine ⟨checked,?_⟩
  cases p with
  | core => simp [Checked,check]
  | mixed q =>
    intro pass
    rcases pass with empty | cert
    · simp [check,empty]
    simp [check,derive,cert.leading,cert.order,cert.extent,List.all_eq_true]
    right
    intro d mem
    obtain ⟨b⟩ := cert.bodies d mem
    exact body_complete b

-- A nonempty definition list cannot use the relative core route.
theorem Checked.derived {frame : String} {p : Applications.Program frame a.header}
    (ok : Checked a p) (defs : a.defs ≠ []) :
    ∃ q, p = .mixed q ∧ Derived a q := by
  cases p with
  | core => exact False.elim (defs ok)
  | mixed q => exact ⟨q,rfl,Or.resolve_left ok defs⟩

#print axioms checked
#print axioms Derived.lookup
#print axioms check_iff
#print axioms Checked.derived
end No.ModuleDeclarations
