import MixedClosed
import FoundationTyping
import GroupedEnvironmentSound
import ModuleClassBundleSound

/- The original source tree, submitted introduction and inspected
   caller meet in one mixed LF judgment. The public header alone fixes
   the input and output sorts and every declaration address. -/
namespace No.MixedSource
set_option autoImplicit false
open EventText
open ModuleClassAssembly.Grouped (Visible)
open RefineSource (Expr equation)
open Foundation (Samples)
open Explicit (Raw)
variable {src : ModuleSource.Source} {g : Goal src} {e : Expr} {s : Samples Nat}

theorem Enum.raw {h sc pre written visible} (a : Enum h sc pre written visible) :
    (Form.atom a.atom).dataRaw = .atom a.data.family.id := by
  rw [← a.head]
  exact a.data.checkedCase.1

theorem Request.arrow (q : Request src) :
    q.assembly.bundle.header.target.dataRaw = .pi .one q.domain q.codomain := by
  rw [q.goal]
  change Raw.pi .one (Form.atom q.input.atom).dataRaw (Form.atom q.output.atom).dataRaw = _
  rw [q.input.raw,q.output.raw]
  rfl

-- Pair the actual source spellings with their resolved constructor
-- positions, before any evaluation or consolidation of observations.
def Goal.Located (g : Goal src) (leaf : Expr) (p : Nat × Nat) :=
  let allowed := ModuleAssembly.Allowed g.state.exports src.entry
  let visible := Visible (g.draft.claim.lower src)
  let fields := g.assembly.bundle.header.objects
  ∃ t x y a b i j, leaf = equation g.draft.claim.binder t x y ∧
    g.draft.claim.binder ∉ [t,x,y] ∧ allowed t g.output.data.name ∧
    allowed x a ∧ allowed y b ∧ visible g.output.data.name ∧ visible a ∧ visible b ∧
    fields[i]? = some (a,.atom g.input.atom) ∧
    fields[j]? = some (b,.atom g.output.atom) ∧ p = (objectKey i,objectKey j)

theorem Observed.aligned (ok : Observed g e s) :
    e.leaves.length = s.pairs.length ∧
    ∀ z ∈ e.leaves.zip s.pairs, g.Located z.1 z.2 := by
  induction ok with
  | leaf fresh ty x y =>
    refine ⟨rfl,?_⟩
    intro z mem
    obtain rfl := List.mem_singleton.mp mem
    have declared := (ModuleClassAssembly.Grouped.assembled g.assembled).2.1
    have slots := g.assembly.bundle.header.history.slots
    exact ⟨_,_,_,_,_,_,_,rfl,fresh,ModuleAssembly.resolved g.bound ty,
      ModuleAssembly.resolved g.bound x.resolved,ModuleAssembly.resolved g.bound y.resolved,
      declared _ g.output.available,declared _ x.visible,declared _ y.visible,
      (slots _ g.input.declared).ctorAt x.slot,(slots _ g.output.declared).ctorAt y.slot,rfl⟩
  | both _ _ left right =>
    simp only [Expr.leaves,Samples.pairs,List.zip_append left.1,List.length_append,
      left.1,right.1]
    exact ⟨trivial,fun z hit => (List.mem_append.mp hit).elim (left.2 z) (right.2 z)⟩

theorem Observed.slots (ok : Observed g e s) :
    ∀ xy ∈ s.pairs, ∃ x y i j,
      g.assembly.bundle.header.objects[i]? = some (x,Form.atom g.input.atom) ∧
      g.assembly.bundle.header.objects[j]? = some (y,Form.atom g.output.atom) ∧
      xy = (objectKey i,objectKey j) := by
  induction ok with
  | leaf _ _ input output =>
    intro xy hit
    obtain rfl := List.mem_singleton.mp hit
    have slots := g.assembly.bundle.header.history.slots
    exact ⟨_,_,_,_,(slots _ g.input.declared).ctorAt input.slot,
      (slots _ g.output.declared).ctorAt output.slot,rfl⟩
  | both _ _ left right => exact List.forall_mem_append.mpr ⟨left,right⟩

#print axioms Observed.aligned
#print axioms Observed.slots
#print axioms Request.arrow
end No.MixedSource

namespace No.MixedClosed
set_option autoImplicit false
open EventText
open EventText.Subject.Replay (Has)
open ClassEvaluation.Grouped (environment keys)
open ModuleClassDeclarations.Grouped (Certificate)
open Foundation (PairContext PairPoints Samples)
open MixedSource (Request)
open Explicit (Raw)
variable {src : ModuleSource.Source} {q : Request src} {c : Certificate q.assembly} {dag : String}

abbrev context (q : Request src) := signature q.assembly.bundle (environment q.assembly.bundle)

theorem declared (q : Request src) :
    PairContext (context q) (keys q.assembly.bundle)
      q.input.data.family.id q.output.data.family.id := by
  refine ⟨rfl,Foundation.datatype_symbol q.input.head q.input.named,
    Foundation.datatype_symbol q.output.head q.output.named,?_⟩
  intro op
  cases op <;>
    simp [context,signature,Foundation.symbols,keys,Foundation.Keys.key,objectKey,Foundation.decl] <;>
    grind

theorem points (q : Request src) :
    PairPoints (context q) q.input.data.family.id q.output.data.family.id q.keys := by
  intro pair mem
  obtain ⟨_,_,_,_,left,right,rfl⟩ := q.observations.slots pair mem
  exact ⟨(Foundation.object_symbol left).trans (congrArg some q.input.raw),
    (Foundation.object_symbol right).trans (congrArg some q.output.raw)⟩

abbrev Correct (q : Request src) (i : q.points.Intro) (f : Raw) :=
  Samples.CorrectIntroAt (s := q.keys) i (keys q.assembly.bundle)
    (environment q.assembly.bundle) q.input.data.family.id q.output.data.family.id f

structure Typed (q : Request src) (i : q.points.Intro) (f : Raw) : Prop where
  observations : Correct q i f
  formed : ∃ u, Has (context q) (q.points.goalAt (keys q.assembly.bundle)
    q.domain q.codomain).1 .universe u ∧ Usage.run u [] = some []
  inhabitant : ∃ u, Has (context q) (i.termAt (keys q.assembly.bundle) q.domain q.codomain f).1
    (q.points.goalAt (keys q.assembly.bundle) q.domain q.codomain).1 u ∧ Usage.run u [] = some []

-- Reusable for any evaluated path with an independently typed payload.
theorem introduced {i : q.points.Intro} {f : Raw} (closed : Eliminators.Scoped 0 f)
    (moved : ∀ xy ∈ q.keys.pairs, Eliminators.Forward (environment q.assembly.bundle)
      (.app f (.atom xy.1)) (.atom xy.2))
    (checked : Payload q i (context q) f) : Typed q i f := by
  have correct : Correct q i f := Samples.correctAt i
    (ClassEvaluation.Grouped.installed _) closed moved
    (fun xy mem => ClassEvaluation.Grouped.forward (moved xy mem))
  exact ⟨correct,(declared q).goal (points q),
    (declared q).introduced (points q) rfl correct checked⟩

theorem Reading.typing (r : Reading q c dag) :
    Typed q r.package.intro r.package.body := by
  apply introduced r.package.closed _ r.typed
  rw [r.same]
  exact r.action.forward

#print axioms declared
#print axioms points
#print axioms introduced
#print axioms Reading.typing

-- The root and goal here are the original package rows. Only the
-- selected payload is projected to the indexed class judgment.
def TypedGraph (r : Reading q c dag) : Prop :=
  ∃ rows p, Classes.Grouped.packageRows q.assembly.bundle (keys q.assembly.bundle) dag = some (rows,p) ∧
    Subject.split dag = some (p.rows.source.toList,
      ["bind",q.draft.claim.name,toString p.goal,toString p.term]) ∧
    p.rows.inspect p.goal = some (q.points.goalAt (keys q.assembly.bundle) q.domain q.codomain) ∧
    p.rows.inspect p.term =
      some (r.package.intro.termAt (keys q.assembly.bundle) q.domain q.codomain r.package.body) ∧
    p.rows.inspect p.caller = some (r.package.body,[]) ∧
    p.rows.inspect p.witness = some (r.package.intro.proof (keys q.assembly.bundle) q.codomain,[]) ∧
    Typed q r.package.intro r.package.body

theorem Reading.original (r : Reading q c dag) : TypedGraph r := by
  obtain ⟨rows,p,parsed,footer,_,_,valid⟩ := r.package.original
  obtain ⟨_,goal,term,body,witness,_⟩ := valid.selected
  rw [q.goalName] at footer
  exact ⟨rows,p,parsed,footer,goal,term,body,witness,r.typing⟩

theorem accepted (ok : check src dag = true) :
    RefineClosed.check src dag = true ∨
    ∃ (d : Request src) (cert : Certificate d.assembly) (r : Reading d cert dag),
      MixedSource.select src = some (.inr d) ∧
      ModuleClassDeclarations.Grouped.prepare d.assembly = some cert ∧
      read d cert dag = some r ∧ TypedGraph r := by
  cases chosen : MixedSource.select src with
  | none => simp [check,chosen] at ok
  | some req =>
    cases req with
    | inl q => exact .inl (prior (MixedSource.prior_iff.mp chosen) ▸ ok)
    | inr d =>
      cases prepared : ModuleClassDeclarations.Grouped.prepare d.assembly with
      | none => simp [check,chosen,prepared] at ok
      | some cert =>
        simp only [check,chosen,prepared] at ok
        obtain ⟨r,read⟩ := Option.isSome_iff_exists.mp ok
        exact .inr ⟨d,cert,r,rfl,prepared,read,r.original⟩

#print axioms Reading.original
#print axioms accepted
end No.MixedClosed
