import Candidates
import CompareText
import DataBinding
import EventTyping
import IndexEvents
import Residual
import Scalar
import UseCount

/- Public LF code determines annotations and obligations for typing and use.
   Only the producer consumes a table of events. The verifier derives its
   own equations and checks the supplied record over the naturals. -/
namespace No.EventProof
open Core Usage CheckEvents Record

structure Fragment (s : Statement) (ctx : Explicit.Ctx) (id : Nat) where
  ty : Ty
  term : Evidence
  source : CheckEvents.Reads s ctx id term

-- An expected type supplies annotations for introductions. Application
-- heads, projections and case subjects must synthesize their own type.
def annotate (s : Statement) : Nat → (ctx : Explicit.Ctx) → (id : Nat) → Option Ty →
    Option (Fragment s ctx id)
  | 0, _, _, _ => none
  | fuel+1, ctx, id, expected => do
    match h : s.code id with
    | none => failure
    | some (.inj first i) =>
      let some (.neg (.both (.neg a) (.neg b))) := expected | failure
      let x ← annotate s fuel ctx i (some (if first then a else b))
      match first with
      | true => return ⟨either a b, .inl x.term, .inl h x.source⟩
      | false => return ⟨either a b, .inr x.term, .inr h x.source⟩
    | some (.cases i j k) =>
      let goal ← expected
      let t ← annotate s fuel ctx i none
      let .neg (.both (.neg a) (.neg b)) := t.ty | failure
      let l ← annotate s fuel ctx j (some (.arr a goal))
      let r ← annotate s fuel ctx k (some (.arr b goal))
      return ⟨goal, .cases a b t.term l.term r.term, .cases h t.source l.source r.source⟩
    | some (.var i) =>
      match hit : ctx[i]? with
      | some (some a) => return ⟨a, .var (rank ctx i), .var h hit⟩
      | _ => failure
    | some (.global i) =>
      let globals := shifted s.globals (Explicit.typeCount ctx)
      return ⟨← globals[i]?, .var ((ctx.filterMap (fun x => x)).length+i), .global h⟩
    | some (.lam i) =>
      match expected with
      | some (.arr a b q) =>
        let t ← annotate s fuel (some a::ctx) i (some b)
        return ⟨.arr a b q, .lam t.term, .lam h t.source⟩
      | some (.allTy b) =>
        let t ← annotate s fuel (Explicit.under ctx) i (some b)
        return ⟨.allTy b, .introTy t.term, .intro h t.source⟩
      | _ => failure
    | some (.app i j) =>
      let f ← annotate s fuel ctx i none
      match f.ty with
      | .arr a b q =>
        let x ← annotate s fuel ctx j (some a)
        return ⟨b, .app q a f.term x.term, .app h f.source x.source⟩
      | .allTy b =>
        match arg : s.argument ctx j with
        | some a =>
          guard (fitsInstance b a)
          return ⟨inst b a, .elimTy b a f.term, .inst h f.source arg⟩
        | none => failure
      | _ => failure
    | some (.pair i j) =>
      let (l,r) := match expected with
        | some (.both a b) => (some a,some b)
        | _ => (none,none)
      let x ← annotate s fuel ctx i l
      let y ← annotate s fuel ctx j r
      return ⟨.both x.ty y.ty, .pair x.term y.term, .pair h x.source y.source⟩
    | some (.proj first i) =>
      let p ← annotate s fuel ctx i none
      let .both a b := p.ty | failure
      match first with
      | true => return ⟨a, .fst b p.term, .fst h p.source⟩
      | false => return ⟨b, .snd a p.term, .snd h p.source⟩

structure Program (s : Statement) where
  term : Evidence
  source : CheckEvents.Reads s [] s.root term

def program (s : Statement) : Option (Program s) := do
  let t ← annotate s 256 [] s.root (some s.goal)
  return ⟨t.term, t.source⟩

def Program.flow {s} (p : Program s) :=
  Quantitative.flow (List.replicate s.globals.length .many) s.goal p.term

-- Two slots per result, plus one temporary for the double in a bind.
-- Children are stored in reverse event order. Many checks can share the
-- child's result as both must have empty footprint.
def cells : Flow → Nat
  | .seq l r | .alt l r => 2 + cells r + cells l
  | .bind b => 3 + cells b
  | .many b => cells b
  | _ => 2

def powers : Flow → Nat
  | .seq l r | .alt l r => max (powers l) (powers r)
  | .bind b | .many b => powers b
  | .read i => i+1
  | _ => 0

private def emptyGates (i : Nat) : List Gate := [.eq i 0,.eq (i+1) 0]

def gates : Flow → Nat → List Gate
  | .skip, i | .erased _, i => emptyGates i
  | .read j, i => [.eq i (j+1),.eq (i+1) 1]
  | .many b, i => emptyGates i ++ gates b i
  | .seq l r, i =>
    let y := i+2
    let x := y+cells r
    [.add x y i,.add (x+1) (y+1) (i+1)] ++ gates l x ++ gates r y
  | .alt l r, i =>
    let y := i+2
    let x := y+cells r
    [.eq x i,.eq (x+1) (i+1),.eq y i,.eq (y+1) (i+1)] ++ gates l x ++ gates r y
  | .bind b, i =>
    [.add i i (i+2),.add (i+2) 1 (i+3),.add (i+1) 1 (i+4)] ++ gates b (i+3)
  | .blocked, _ => [.eq 0 1]

theorem compiled {v : Values} {f i} (zero : v 0 = 0) (one : v 1 = 1)
    (pow : ∀ j < powers f, v (j+1) = 2^j) (ok : Accept (gates f i) v) :
    UseCount.Cert f ⟨v i,v (i+1)⟩ := by
  induction f generalizing i with
  | skip =>
    simp [gates,emptyGates,Accept,Gate.holds,zero] at ok
    rw [ok.1,ok.2]
    exact .skip
  | read j =>
    simp [gates,Accept,Gate.holds,one] at ok
    rw [ok.1,ok.2,pow j (by simp [powers])]
    exact .read j
  | seq l r hl hr | alt l r hl hr =>
    simp only [gates,independent] at ok
    obtain ⟨⟨eq,left⟩,right⟩ := ok
    simp only [powers] at pow
    have x := hl (fun j h => pow j (by omega)) left
    have y := hr (fun j h => pow j (by omega)) right
    simp [Accept,Gate.holds] at eq
    first
    | rw [← eq.1, ← eq.2]
      exact .seq x y
    | rw [eq.1,eq.2.1] at x
      rw [eq.2.2.1,eq.2.2.2] at y
      exact .alt x y
  | many b ih =>
    simp only [gates,independent] at ok
    obtain ⟨eq,body⟩ := ok
    have child := ih pow body
    simp [Accept,Gate.holds,emptyGates,zero] at eq
    rw [eq.1,eq.2] at child ⊢
    exact .many child
  | bind b ih =>
    simp only [gates,independent] at ok
    obtain ⟨eq,body⟩ := ok
    have child := ih pow body
    simp [Accept,Gate.holds,one] at eq
    apply UseCount.Cert.bind
    dsimp only
    rw [eq.1,eq.2.1,eq.2.2]
    exact child
  | erased =>
    simp [gates,emptyGates,Accept,Gate.holds,zero] at ok
    rw [ok.1,ok.2]
    exact .erased
  | blocked => simp [gates,Accept,Gate.holds,zero,one] at ok

-- Both judgments provide obligations to the same compiler. The type
-- discipline determines the tag equations, including index syntax.
def compile (dag : String) (f : Flow) (demand : EventTyping.Tags) : Plan :=
  let n := max 1 (powers f)
  let ks := (List.range n).map fun j => some (2^j)
  let i := n+1
  let pre := some 0 :: (ks ++ List.replicate (cells f) none ++ Compare.publicWords dag)
  let tags := EventTyping.ordered demand
  ⟨256, pre ++ EventTyping.literals tags,
    emptyGates i ++ gates f i ++ EventTyping.gates tags pre.length⟩

theorem accepted {dag inputs f demand}
    (ok : Record.check (compile dag f demand) inputs = true) :
    EventTyping.Agree demand ∧ Footprint.Uses f Footprint.zero := by
  obtain ⟨xs,bind,_,pass⟩ := check_iff.mp ok
  simp only [compile, independent] at pass
  obtain ⟨⟨eq,valid⟩,checks⟩ := pass
  refine ⟨EventTyping.agreement bind checks, ?_⟩
  have zero := Scalar.constant (i := 0) (n := 0) bind rfl
  have pow (j : Nat) (h : j < max 1 (powers f)) : values xs (j+1) = 2^j := by
    apply Scalar.constant bind
    simp only [compile, List.cons_append, List.getElem?_cons_succ, List.append_assoc]
    rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  have one : values xs 1 = 1 := by simpa using pow 0 (by omega)
  have cert := compiled zero one (fun j h => pow j (by omega)) valid
  simp [emptyGates,Accept,Gate.holds,zero] at eq
  rw [eq.1,eq.2] at cert
  exact UseCount.sound cert

def plan (dag : String) {s} (p : Program s) : Plan :=
  compile dag p.flow (EventTyping.demand s.globals s.goal p.term ∅)

theorem transfer {s dag inputs} (p : Program s)
    (ok : Record.check (plan dag p) inputs = true) :
    Core.check s.globals s.goal p.term = true ∧ Footprint.Uses p.flow Footprint.zero := by
  obtain ⟨tags,used⟩ := accepted ok
  exact ⟨(EventTyping.typed tags).1,used⟩

theorem verified {s dag inputs} (p : Program s)
    (ok : Record.check (plan dag p) inputs = true) :
    Quantitative.verify s.globals (List.replicate s.globals.length .many) s.goal p.term [] =
      some [] := by
  obtain ⟨typed,used⟩ := transfer p ok
  have pass : Usage.run p.flow [] = some [] := congrFun (used.run_eq .skip) []
  simp [Quantitative.verify, List.countP_replicate, Quantitative.linear, typed]
  exact pass

theorem closed {s dag inputs} (p : Program s)
    (ok : Record.check (plan dag p) inputs = true) (pure : s.globals = []) :
    CheckEvents.Reads s [] s.root p.term ∧ Quantitative.closed s.goal p.term = true := by
  have checked := verified p ok
  rw [pure] at checked
  exact ⟨p.source,decide_eq_true checked⟩

private theorem gate_bound (f : Flow) (i : Nat) :
    ∀ g ∈ gates f i, Bridge.exponent 256 g ≤ 257 := by
  induction f generalizing i <;>
    simp_all [gates,emptyGates,Bridge.exponent] <;> grind only

private theorem plan_bound (dag : String) (f : Flow) (tags : EventTyping.Tags) :
    Bridge.bits (compile dag f tags).width (compile dag f tags).gates ≤ 257 := by
  apply Bridge.bits_least.mpr
  simp [compile,emptyGates,Bridge.exponent,or_imp,forall_and]
  exact ⟨gate_bound _ _,EventTyping.bound _ _⟩

-- For one prepared integer opening of an invalid judgment,
-- at most one of these characteristics can admit a full linked trace.
theorem invalid_count {s dag inputs xs qs} (p : Program s)
    (wrong : Quantitative.verify s.globals (List.replicate s.globals.length .many) s.goal p.term [] ≠
      some [])
    (ready : prepare (plan dag p) inputs = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ (K : Type) (field : Lean.Grind.Field K),
        @Air.Realized K field (plan dag p).gates (values xs) q) :
    qs.length ≤ 1 := by
  have fail : Record.check (plan dag p) inputs = false :=
    Bool.eq_false_iff.mpr fun h => wrong (verified p h)
  have bound := rejected_count ready fail sep large passes
  have n := plan_bound dag p.flow (EventTyping.demand s.globals s.goal p.term ∅)
  unfold plan at bound
  omega

-- All producers use the mixed event semantics. When the entire source
-- and graph lie in Core, compile its stronger syntactic Has judgment
-- directly. Exactly one annotation pass and one tag table are needed.
inductive Judgment where
  | core (s : EventText.Signature) (g : EventText.Graph) (p : Program (g.statement s)) (payload : String)
  | indexed {s} (p : IndexEvents.Program s) (payload : String)

@[simp] def onGraph (h : EventText.Header) (g : EventText.Graph) : Option Judgment := do
  let payload ← EventText.manifest h g
  if g.indexed then
    let s ← IndexEvents.model h g
    return .indexed (← IndexEvents.program s) payload
  else
    let s ← EventText.core h
    return .core s g (← program (g.statement s)) payload

def interpret (h : EventText.Header) (dag : String) : Option Judgment := do
  onGraph h (← EventText.readGraph h dag)

def Judgment.flow : Judgment → Flow
  | .core _ _ p _ => p.flow
  | .indexed p _ => p.flow

def Judgment.payload : Judgment → String
  | .core _ _ _ bytes | .indexed _ bytes => bytes

def Judgment.tags : Judgment → EventTyping.Tags
  | .core s _ p _ => EventTyping.demand s.globals s.target.ty p.term ∅
  | .indexed p _ => p.tags

def Judgment.tape (dag : String) (j : Judgment) : Plan :=
  compile (EventText.frame dag j.payload) j.flow j.tags

-- The declaration bytes are public constants of the same arithmetic
-- plan as the graph. They introduce no private cells or additional reads.
theorem Judgment.public_slots (dag : String) (j : Judgment) :
    ∃ front tail : Slots, (j.tape dag).slots =
      front ++ Compare.publicWords (EventText.frame dag j.payload) ++ tail := by
  let n := max 1 (powers j.flow)
  let ks := (List.range n).map fun i => some (2^i)
  exact ⟨some 0 :: (ks ++ List.replicate (cells j.flow) none),
    EventTyping.literals (EventTyping.ordered j.tags),by simp [tape,compile,n,ks]⟩

def Judgment.valid : Judgment → Prop
  | .core s g p _ =>
    CheckEvents.Reads (g.statement s) [] g.root p.term ∧
    Quantitative.verify s.globals (List.replicate s.globals.length .many) s.target.ty p.term [] =
      some [] ∧ Has s.globals (erase p.term) s.target.ty
  | .indexed (s:=s) p _ =>
    IndexEvents.Reads s.graph [] s.graph.root p.term ∧
    Index.verify s.globals s.goal p.term = true ∧
    (∀ v R ρ δ μ, Index.Valid v R ρ s.globals δ μ → Index.holds v R ρ s.goal δ μ) ∧
    Usage.run p.flow [] = some []

theorem Judgment.sound {dag inputs} (j : Judgment)
    (ok : Record.check (j.tape dag) inputs = true) : j.valid := by
  cases j with
  | core _ _ p bytes =>
    have pass := verified (dag:=EventText.frame dag bytes) p ok
    exact ⟨p.source,pass,(Quantitative.sound pass).1⟩
  | indexed p _ =>
    obtain ⟨tags,used⟩ := accepted ok
    have pass := IndexEvents.verified p tags used
    exact ⟨p.source,pass,Index.verifiedIn pass⟩

-- Derive operand phases from the annotated proof even when compiling
-- a plan without an event table. The row checker proves precisely the
-- erased neutral grammar at every such application.
private def operands : Index.Proof → Bool
  | .localVar _ | .natural _ => true
  | .app .zero _ f x => operands f && IndexEvents.erasedNeutral x
  | .app _ _ f x | .pair f x => operands f && operands x
  | .lam _ t | .intro _ t | .introTy t | .introMotive t
  | .atTy _ _ t | .atMotive _ _ _ t | .atNat _ _ t _
  | .fst _ t | .snd _ t | .inl t | .inr t => operands t
  | .cases _ _ x l r => operands x && operands l && operands r
  | _ => false

private def Judgment.operandsAllowed : Judgment → Bool
  | .core .. => true
  | .indexed p _ => operands p.term

-- Both plans use the same mixed row interpreter. Reuse the decoded
-- graph and recover exactly the statement used by --verify-events.
def Judgment.statement : Judgment → Option IndexEvents.Statement
  | .core s g _ _ => IndexEvents.model s.header g
  | .indexed (s:=s) _ _ => some s

theorem onGraph_ok {h g j} (ok : onGraph h g = some j) :
    j.statement = IndexEvents.model h g ∧ EventText.manifest h g = some j.payload := by
  simp [onGraph,Option.bind_eq_some_iff] at ok
  obtain ⟨bytes,bound,built⟩ := ok
  split at built
  · simp [Option.bind_eq_some_iff] at built
    obtain ⟨s,hs,p,_,rfl⟩ := built
    exact ⟨hs.symm,bound⟩
  · simp [EventText.core,guard,Option.bind_eq_some_iff] at built
    obtain ⟨s,⟨_,_,_,_,_,rfl⟩,p,_,rfl⟩ := built
    exact ⟨rfl,bound⟩

theorem interpreted {h dag j} (ok : interpret h dag = some j) :
    j.statement = IndexEvents.statement h dag ∧
    ∃ g, EventText.readGraph h dag = some g ∧ EventText.manifest h g = some j.payload := by
  obtain ⟨g,hg,read⟩ := Option.bind_eq_some_iff.mp ok
  have spec := onGraph_ok read
  exact ⟨by simpa [IndexEvents.statement,hg] using spec.1,g,hg,spec.2⟩

theorem statement_eq {h dag j} (ok : interpret h dag = some j) :
    j.statement = IndexEvents.statement h dag := (interpreted ok).1

-- A proof writer and the CLI can reuse the same checked obligations.
-- Only this final stage of the producer receives an event table.
def fromRows (s : Judgment) (p : Plan) (rows : String) : Option String := do
  let inputs ← IndexEvents.witness (← s.statement) rows
  guard (Record.check p inputs)
  let record := Compare.words inputs ++ "\n"
  guard (Boundary.record p record = some inputs)
  return record

-- Keep interpretation separate from the gate, framing, row witness
-- and record checks. Both single-binding graph readers share these.
namespace Build
variable (interpret : EventText.Header → String → Option Judgment)

def obligation (dag source : String) : Option (Judgment × Plan) := do
  let j ← interpret (← EventText.header source) dag
  guard (cells j.flow ≤ 4096 ∧ j.operandsAllowed = true)
  return (j,j.tape dag)

def planText (dag source : String) : Option String := do
  let (_,p) ← obligation interpret dag source
  let text := Compare.render p
  guard (TextRecord.decodePlan text = some p)
  return text

theorem emitted {dag source tape} (ok : planText interpret dag source = some tape) :
    ∃ h j, EventText.header source = some h ∧ interpret h dag = some j ∧
      tape = Compare.render (j.tape dag) ∧ TextRecord.decodePlan tape = some (j.tape dag) := by
  simp [planText,obligation,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨h,hs,j,hj,_,rfl,rfl⟩,decode,rfl⟩ := ok
  exact ⟨h,j,hs,hj,rfl,decode⟩

def valuesText (rows dag source : String) : Option String := do
  let (s,p) ← obligation interpret dag source
  guard (TextRecord.decodePlan (Compare.render p) = some p)
  fromRows s p rows

def stage (dag source : String) : Option (String × (String → Option String)) := do
  let (s,p) ← obligation interpret dag source
  let text := Compare.render p
  guard (TextRecord.decodePlan text = some p)
  return (text,fromRows s p)

theorem stage_plan (dag source : String) :
    (stage interpret dag source).map Prod.fst = planText interpret dag source := by
  unfold stage planText
  cases obligation interpret dag source with
  | none => rfl
  | some pair =>
    obtain ⟨j,p⟩ := pair
    simp [guard]
    split <;> rfl

theorem stage_values (dag source rows : String) :
    (stage interpret dag source).bind (fun prepared => prepared.2 rows) = valuesText interpret rows dag source := by
  unfold stage valuesText
  cases obligation interpret dag source with
  | none => rfl
  | some pair =>
    obtain ⟨j,p⟩ := pair
    simp [guard]
    split <;> rfl

#print axioms stage_plan
#print axioms stage_values

def linkText (dag source tape record : String) : Bool :=
  let result : Option Bool := do
    let (_,p) ← obligation interpret dag source
    guard (tape = Compare.render p)
    guard (TextRecord.decodePlan tape = some p)
    let inputs ← Boundary.record p record
    return Record.check p inputs
  result == some true

theorem produced {rows dag source record} (ok : valuesText interpret rows dag source = some record) :
    ∃ tape, planText interpret dag source = some tape ∧ linkText interpret dag source tape record = true := by
  simp [valuesText,fromRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨s,p,ho,decode,_,_,inputs,_,valid,read,rfl⟩ := ok
  exact ⟨Compare.render p,by simp [planText,ho,decode,guard],
    by simp [linkText,ho,decode,read,valid,guard]⟩

-- The row witness and the emitted record supply the same inputs.
-- Soundness uses the checked equations for the reconstructed program.
-- Successful witness extraction alone supplies no such hypothesis.
theorem values_evidence (statement : EventText.Header → String → Option IndexEvents.Statement)
    (agree : ∀ h dag j, interpret h dag = some j → j.statement = statement h dag)
    {rows dag source record} (ok : valuesText interpret rows dag source = some record) :
    ∃ h s j inputs, EventText.header source = some h ∧ statement h dag = some s ∧
      interpret h dag = some j ∧ IndexEvents.witness s rows = some inputs ∧
      Boundary.record (j.tape dag) record = some inputs ∧
      Record.check (j.tape dag) inputs = true ∧ j.valid := by
  simp [valuesText,fromRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨j,p,ho,_,s,stmt,inputs,got,valid,read,rfl⟩ := ok
  simp [obligation,guard,Option.bind_eq_some_iff] at ho
  obtain ⟨h,hs,j,hj,_,rfl,rfl⟩ := ho
  exact ⟨h,s,j,inputs,hs,(agree _ _ _ hj).symm.trans stmt,hj,got,read,valid,j.sound valid⟩

theorem text_evidence {dag source tape record} (ok : linkText interpret dag source tape record = true) :
    ∃ h j inputs, EventText.header source = some h ∧ interpret h dag = some j ∧
      TextRecord.decodePlan tape = some (j.tape dag) ∧
      Boundary.record (j.tape dag) record = some inputs ∧
      Record.check (j.tape dag) inputs = true ∧ j.valid := by
  simp [linkText, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,build,_,read,inputs,data,valid⟩ := ok
  simp [obligation,guard,Option.bind_eq_some_iff] at build
  obtain ⟨h,hs,j,hj,_,rfl,rfl⟩ := build
  exact ⟨h,j,inputs,hs,hj,read,data,valid,j.sound valid⟩

end Build

abbrev obligation := Build.obligation interpret
abbrev planText := Build.planText interpret
abbrev stage := Build.stage interpret
abbrev valuesText := Build.valuesText interpret
abbrev linkText := Build.linkText interpret

theorem emitted {dag source tape} (ok : planText dag source = some tape) :
    ∃ h j, EventText.header source = some h ∧ interpret h dag = some j ∧
      tape = Compare.render (j.tape dag) ∧ TextRecord.decodePlan tape = some (j.tape dag) :=
  Build.emitted interpret ok

theorem stage_plan (dag source : String) :
    (stage dag source).map Prod.fst = planText dag source :=
  Build.stage_plan interpret dag source

theorem stage_values (dag source rows : String) :
    (stage dag source).bind (fun prepared => prepared.2 rows) = valuesText rows dag source :=
  Build.stage_values interpret dag source rows

theorem produced {rows dag source record} (ok : valuesText rows dag source = some record) :
    ∃ tape, planText dag source = some tape ∧ linkText dag source tape record = true :=
  Build.produced interpret ok

theorem values_evidence {rows dag source record} (ok : valuesText rows dag source = some record) :
    ∃ h s j inputs, EventText.header source = some h ∧ IndexEvents.statement h dag = some s ∧
      interpret h dag = some j ∧ IndexEvents.witness s rows = some inputs ∧
      Boundary.record (j.tape dag) record = some inputs ∧
      Record.check (j.tape dag) inputs = true ∧ j.valid :=
  Build.values_evidence interpret IndexEvents.statement (fun _ _ _ => statement_eq) ok

theorem text_evidence {dag source tape record} (ok : linkText dag source tape record = true) :
    ∃ h j inputs, EventText.header source = some h ∧ interpret h dag = some j ∧
      TextRecord.decodePlan tape = some (j.tape dag) ∧
      Boundary.record (j.tape dag) record = some inputs ∧
      Record.check (j.tape dag) inputs = true ∧ j.valid :=
  Build.text_evidence interpret ok

-- This is the reduced trace layout. FrequentAt quantifies over many
-- successful outside challenges and fold paths for an authenticated
-- oracle. A single sampled proof does not provide this hypothesis.
theorem frequent_link {dag source tape record p inputs xs qs}
    (built : planText dag source = some tape)
    (decoded : TextRecord.decodePlan tape = some p)
    (opening : Boundary.record p record = some inputs)
    (ready : prepare p inputs = some xs)
    (exactDefs : Accept ((Boundary.definitions .affine p).map AffineTape.Def.gate) (values xs))
    (unique : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (Boundary.residuals p) (values xs) q)
    (many : 1 < qs.length) :
    linkText dag source tape record = true := by
  obtain ⟨sep,large⟩ := Candidates.bounds unique cert
  have bound : Bridge.bits p.width p.gates ≤ 257 := by
    obtain ⟨_,j,_,_,_,ht⟩ := emitted built
    obtain rfl := Option.some.inj (ht.symm.trans decoded)
    exact plan_bound _ _ _
  have lower := Residual.bits_le p
  have checked := Residual.frequent ready exactDefs sep large passes (by omega)
  simp [planText,Build.planText,guard,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,hp,read,rfl⟩ := built
  obtain rfl := Option.some.inj (read.symm.trans decoded)
  simp [linkText,Build.linkText,hp,read,opening,checked,guard]

-- For each reachable simple case, recover the checked constructor
-- family and the public frame used by the verifier. The original graph
-- remains the complete public payload if no eliminator is reached.
theorem linked_manifest {dag source tape record} (ok : linkText dag source tape record = true) :
    ∃ h g j, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      interpret h dag = some j ∧ EventText.manifest h g = some j.payload ∧
      TextRecord.decodePlan tape = some (j.tape dag) ∧
      (∀ d ∈ h.data, ∀ i k, g.code i = some (.global k) →
        (h.objects[k]?).map Prod.fst = some (d.name ++ "_case") →
        d ∈ EventText.selected h g ∧ h.objects[k]? = some (d.name ++ "_case",d.caseType) ∧
        d.caseType.dataRaw = Eliminators.generated d.family .simple ∧
        Eliminators.Scoped 0 d.caseType.dataRaw ∧
        (∀ c ∈ d.family.ctors, Eliminators.ctorOK d.family.id d.family.indices.length c.2 = true) ∧
        j.payload.isEmpty = false) ∧
      j.valid := by
  obtain ⟨h,j,_,sourceOK,built,decoded,_,_,valid⟩ := text_evidence ok
  obtain ⟨g,graph,bound⟩ := (interpreted built).2
  refine ⟨h,g,j,sourceOK,graph,built,bound,decoded,?_,valid⟩
  intro d mem i k code name
  have hit := EventText.ordinary_used graph mem code name
  refine ⟨hit,EventText.declared_case bound hit name,d.exactCase,d.caseClosed,d.checkedCase.2.2.1,?_⟩
  cases e : j.payload.isEmpty with
  | false => rfl
  | true =>
    rw [(EventText.manifest_empty bound).mp e] at hit
    contradiction

#print axioms Judgment.public_slots
#print axioms linked_manifest
#print axioms accepted
#print axioms Judgment.sound
#print axioms compiled
#print axioms transfer
#print axioms verified
#print axioms closed
#print axioms statement_eq
#print axioms values_evidence
#print axioms invalid_count
#print axioms emitted
#print axioms frequent_link
#print axioms produced
#print axioms text_evidence
end No.EventProof
