import Literate
import EventProof
import Spine
import Candidates
import Residual
import Routing
import PlanTree

/- Build a finite family of typed introductions and neutral elimination
   paths. The compiler is a search policy. Any well-typed family satisfies
   Routing.transfer, independently of whether the policy found all terms. -/
namespace No.Applications
open Core Record Routing

deriving instance Hashable for Kernel.Grade, Ty

private abbrev Work := StateT Nat Option

private def spend (n := 1) : Work Unit := do
  let fuel ← get
  guard (n ≤ fuel)
  set (fuel-n)

private def alternatives {Γ a} : Option (Rule Γ a) → Option (Rule Γ a) → Option (Rule Γ a)
  | none,y => y
  | x,none => x
  | some l,some r => some (.choice l r)

-- Avoid building premises when no further elimination reaches the goal.
private def reaches (goal : Ty) (allowCases : Bool) (a : Ty) : Bool :=
  if a = goal then true else
  match a with
  | .arr _ b _ => reaches goal allowCases b
  | .both l r => reaches goal allowCases l || reaches goal allowCases r
  | .neg (.both (.neg _) (.neg _)) => allowCases
  | _ => false

-- A case consumes the whole neutral subject, including its applications
-- and projections. The handler pair starts after that subject.
private def handlers {Γ : Scope} (goal : Ty)
    (sub : (a : Ty) → Work (Option (Rule Γ a))) :
    (subject : Ty) → Rule Γ subject → Work (Option (Rule Γ goal))
  | .neg (.both (.neg a) (.neg b)), s => do
    let some l ← sub (.arr a goal) | return none
    let some r ← sub (.arr b goal) | return none
    return some (.cases s l r)
  | _,_ => pure none

private def eliminate {Γ : Scope} (goal : Ty)
    (premise : (a : Ty) → Work (Option (Rule Γ a)))
    (arms : Option ((a : Ty) → Work (Option (Rule Γ a))))
    (a : Ty) (head : Rule Γ a) :
    Work (Option (Rule Γ goal)) := do
  spend
  let branch ← match arms with
    | some sub => handlers goal sub a head
    | none => pure none
  if h : a = goal then return alternatives (some (h ▸ head)) branch
  match a with
  | .both l r =>
    -- Equal projection types have the same continuations. Choose the
    -- projection once before compiling the rest of the elimination path.
    if same : r = l then
      let pick := Rule.choice (.fst head) (same ▸ Rule.snd head)
      return ← eliminate goal premise arms l pick
    let x ← eliminate goal premise arms l (.fst head)
    let y ← eliminate goal premise arms r (.snd head)
    return alternatives x y
  | .arr x y q =>
    if !reaches goal arms.isSome y then return none
    let some arg ← premise x | return none
    match q with
    | .one => eliminate goal premise arms y (.app true head arg)
    | .many => eliminate goal premise arms y (.app false head arg)
    | .zero => return none
  | _ => return branch

private def introduce {Γ : Scope}
    (sub : (Δ : Scope) → (a : Ty) → Work (Option (Rule Δ a))) :
    (goal : Ty) → Work (Option (Rule Γ goal))
  | .arr a b .one => do return (← sub ((a,true)::Γ) b).map (Rule.lam true)
  | .arr a b .many => do return (← sub ((a,false)::Γ) b).map (Rule.lam false)
  | .both l r => do
    let x ← sub Γ l
    let y ← sub Γ r
    return Rule.pair <$> x <*> y
  | .neg (.both (.neg a) (.neg b)) => do
    let x ← sub Γ a
    let y ← sub Γ b
    return alternatives (x.map Rule.inl) (y.map Rule.inr)
  | _ => pure none

-- A premise descends one application level. A curried head need not
-- spend another level for each sibling argument. At the frontier we
-- still allow introductions, variables and projections. Exhausting the
-- separate work budget aborts the plan instead of fabricating a failure.
private def search : Nat → Nat → List Ty → (Γ : Scope) → (goal : Ty) → Work (Option (Rule Γ goal))
  | 0, _, _, _, _ => failure
  | depth+1, rounds, spent, Γ, goal => do
    spend
    guard ((members true Γ).length ≤ 256)
    let mut ways ← introduce (Γ:=Γ) (search depth rounds spent) goal
    -- Count consumed linear heads by type during planning only. Keep
    -- all positions in the actual scope and read tables. Equal-typed
    -- binders remain distinct and the arithmetic checks their identities.
    let mut used := spent
    let mut seen : Std.HashSet (Ty × Bool) := ∅
    for (a,q) in Γ do
      if q && used.contains a then
        used := used.erase a
        continue
      if seen.contains (a,q) then continue
      seen := seen.insert (a,q)
      let next := if q then a::spent else spent
      let premise : (a : Ty) → Work (Option (Rule Γ a)) := fun a => match rounds with
        | 0 => pure none
        | n+1 => search depth n next Γ a
      -- A linear head makes progress whether the subject was read,
      -- projected or applied. A reusable head can repeat in both arms.
      let arms := if q then some (search depth rounds next Γ) else none
      let branch ← eliminate goal premise arms a (Rule.read q)
      ways := alternatives ways branch
    return ways

-- Frame-relative addresses are assigned by Routing.build later.
-- Counting slots and projecting witness cells only need to know
-- whether the activation address is the shared unit.
private def layout (Γ : Scope) (a : Ty) (lin conditional : Bool) :=
  read 0 Γ a lin (if conditional then 0 else 1) 0

-- A projection may repeat a previously assembled prefix in both arms.
-- Charge unfolded blocks before allocating any plan slots.
def measure {Γ a} (r : Rule Γ a) (conditional : Bool) (depth : Nat) : Work Unit := do
  guard (0 < depth)
  match r with
  | .read lin => spend (layout Γ a lin conditional).slots.length
  | .lam q t =>
    if q then spend 3
    measure t conditional (depth-1)
  | .app q f x =>
    if q then spend 2
    measure f conditional (depth-1)
    measure x conditional (depth-1)
  | .pair x y =>
    measure x conditional (depth-1)
    measure y conditional (depth-1)
  | .fst t | .snd t | .inl t | .inr t => measure t conditional (depth-1)
  | .cases s x y =>
    spend 2
    measure s conditional (depth-1)
    measure x conditional (depth-1)
    measure y conditional (depth-1)
  | .choice x y =>
    spend 4
    measure x true (depth-1)
    measure y true (depth-1)

def derive (s : EventText.Signature) : Option (Rule (outer s.globals) s.target.ty) := do
  let (some r,_) ← (search 256 4 [] (outer s.globals) s.target.ty).run 16384 | failure
  let _ ← (measure r false 256).run 4092
  return r

-- The compact and branching layouts implement the same contract. A
-- signature admitting only atomic argument reads can take the cheaper
-- path when there are no external object constants.
structure Compiler (source : String) (s : EventText.Signature) where
  tape : Plan
  inputs : Evidence → Option (List Nat)
  evidence : Values → Evidence
  -- Share the selected rule with the source-only producer. The compact
  -- permutation compiler uses its own inverse and stores no rule here.
  route : Option {r : Rule (outer s.globals) s.target.ty //
    let b := assemble r r.bits
    tape = b.plan source r.bits ∧ inputs = b.project ∧ evidence = b.term}
  bound : ∃ front, tape.slots = front ++ Compare.publicWords source
  width : tape.width = 256
  valid : ∀ {inputs xs}, prepare tape inputs = some xs → Record.check tape inputs = true →
    Quantitative.verify s.globals (List.replicate s.globals.length .many)
      s.target.ty (evidence (values xs)) [] = some []

-- A type-level binder requires the mixed evaluator. Otherwise use the
-- Core derivation, which also supports dynamic choices of eliminator.
private def simple : Ty → Bool
  | .allTy _ => false
  | .arr a b _ | .both a b => simple a && simple b
  | .neg a => simple a
  | _ => true

private def compileCore (source : String) (s : EventText.Signature) : Option (Compiler source s) := do
  if empty : s.globals = [] then
    if let some h := Spine.shape s then
      match emitted : Spine.compile h.problem with
      | none => failure
      | some b =>
        return ⟨Spine.plan source b, Spine.inputs h.problem b, Spine.term h.problem b,none,
          ⟨_,rfl⟩,rfl,by
          intro inputs xs ready ok
          have proof := Spine.transfer emitted ready ok
          rw [Levels.accepts_eq,Quantitative.closed,decide_eq_true_eq] at proof
          rw [empty,h.goal]
          exact proof⟩
  let r ← derive s
  let n := r.bits
  let b := assemble r n
  return ⟨b.plan source n,b.project,b.term,some ⟨r,rfl,rfl,rfl⟩,
    ⟨prefixSlots n ++ b.slots ++ [none],by simp [Block.plan]⟩,
    rfl,fun ready ok => transfer r ready ok⟩

-- Both branches retain the source interpretation, including the
-- declaration order under which each reconstructed term is checked.
inductive Program (source : String) (h : EventText.Header) where
  | core (s : EventText.Signature) (parsed : EventText.core h = some s) (p : Compiler source s)
  | mixed (p : PlanTree.Program h)

namespace Program
variable {source : String} {h : EventText.Header}

def tape : Program source h → Plan
  | .core _ _ p => p.tape
  | .mixed p => p.plan source

-- Parsing sees the code. All three layout choices still append the
-- original UTF-8 source, including prose and literate markup.
theorem bound (p : Program source h) :
    ∃ front, p.tape.slots = front ++ Compare.publicWords source := by
  cases p with
  | core _ _ c => exact c.bound
  | mixed t => exact ⟨t.tree.slots,rfl⟩

def Reads (g : EventText.Graph) (v : Values) : Program source h → Prop
  | .core s _ p => CheckEvents.Reads (g.statement s) [] g.root (p.evidence v)
  | .mixed p => IndexEvents.Reads g [] g.root (p.evidence v)

-- Reads follows occurrences in their binder contexts. It does not
-- determine every annotation, such as the domain in Reads.app.
-- Pin the actual annotation chosen by the event checker as well.
def Annotated (g : EventText.Graph) (v : Values) : Program source h → Prop
  | .core s _ c => ∃ e, EventProof.program (g.statement s) = some e ∧ c.evidence v = e.term
  | .mixed c => ∃ globals target, IndexEvents.profile h (h.extra g) = some (globals,target) ∧
      ∃ e, IndexEvents.program ⟨g,globals,target⟩ = some e ∧ c.evidence v = e.term

-- A producer or a verifier with a graph can use the same projection.
structure Opening (tape : Plan) (reads : Values → Prop) where
  words : List Nat
  xs : List Nat
  ready : prepare tape words = some xs
  checked : Record.check tape words = true
  origin : reads (values xs)

private def project {α : Type} [DecidableEq α] (p : Plan)
    (encode : α → Option (List Nat)) (decode : Values → α)
    {reads : α → Prop} (term : α) (origin : reads term) :
    Option (Opening p (fun v => reads (decode v))) := do
  let words ← encode term
  match ready : prepare p words with
  | none => failure
  | some xs =>
    if ok : p.gates.all (test (values xs)) && decide (decode (values xs) = term) then
      return ⟨words,xs,ready,by
        rw [Record.check,ready]
        exact (Bool.and_eq_true_iff.mp ok).1,by
        rw [of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2]
        exact origin⟩
    else failure

private theorem exact_term {α : Type} [DecidableEq α] {p : Plan}
    {encode : α → Option (List Nat)} {decode : Values → α} {reads : α → Prop}
    {term : α} {origin : reads term} {o}
    (hit : project p encode decode term origin = some o) :
    decode (values o.xs) = term := by
  unfold project at hit
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp hit
  split at done <;> try contradiction
  split at done <;> try contradiction
  next ok =>
    cases done
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

def openGraph (p : Program source h) (g : EventText.Graph) :
    Option (Opening p.tape (fun v => p.Reads g v)) :=
  match p with
  | .core s _ c => do
    let e ← EventProof.program (g.statement s)
    project c.tape c.inputs c.evidence (reads:=CheckEvents.Reads (g.statement s) [] g.root)
      e.term e.source
  | .mixed c => do
    let (globals,target) ← IndexEvents.profile h (h.extra g)
    let e ← IndexEvents.program ⟨g,globals,target⟩
    project (c.plan source) c.tree.inputs c.evidence (reads:=IndexEvents.Reads g [] g.root)
      e.term e.source

theorem annotation (p : Program source h) {g o} (hit : p.openGraph g = some o) :
    p.Annotated g (values o.xs) := by
  cases p with
  | core s _ c =>
    obtain ⟨e,found,done⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨e,found,exact_term done⟩
  | mixed c =>
    obtain ⟨⟨globals,target⟩,decl,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨e,found,done⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨globals,target,decl,e,found,exact_term done⟩

theorem width (p : Program source h) : p.tape.width = 256 := by
  cases p with
  | core _ _ p => exact p.width
  | mixed _ => rfl

def Valid (v : Values) : Program source h → Prop
  | .core s _ p =>
    Quantitative.verify s.globals (List.replicate s.globals.length .many)
      s.target.ty (p.evidence v) [] = some [] ∧
    Has s.globals (erase (p.evidence v)) s.target.ty
  | .mixed p =>
    let Γ := p.declarations.map Index.normal
    let a := Index.normal p.target
    Index.verify Γ a (p.evidence v) = true ∧
    (∀ w R ρ δ μ, Index.Valid w R ρ Γ δ μ → Index.holds w R ρ a δ μ) ∧
    Usage.run ((p.evidence v).flow (Index.signature Γ)) [] = some []

theorem sound (p : Program source h) {words xs}
    (ready : prepare p.tape words = some xs)
    (ok : Record.check p.tape words = true) : p.Valid (values xs) := by
  cases p with
  | core _ _ p =>
    have proof := p.valid ready ok
    exact ⟨proof,(Quantitative.sound proof).1⟩
  | mixed p =>
    have proof := PlanTree.transfer (source:=source) p ready ok
    exact ⟨proof,Index.verifiedIn proof⟩
end Program

private structure Emission (source : String) (h : EventText.Header) where
  program : Program source h
  text : String
  rendered : text = Compare.render program.tape
  decoded : TextRecord.decodePlan text = some program.tape

private def emit {source h} (p : Program source h) : Option (Emission source h) := do
  guard (p.tape.slots.length ≤ 4096 ∧ p.tape.gates.length ≤ 16384)
  let text := Compare.render p.tape
  if ok : TextRecord.decodePlan text = some p.tape then
    return ⟨p,text,rfl,ok⟩
  else failure

-- Only the ordinary mixed compiler records an assignment here.
-- The existing Core and permutation producers have their own policies.
def Starts {source : String} {h : EventText.Header} :
    Program source h → PlanTree.Picker → Prop
  | .core ..,pick => pick () = none
  | .mixed p,pick => PlanTree.Origin p pick

private structure Selected (source : String) (h : EventText.Header)
    extends Emission source h where
  first : PlanTree.Picker
  origin : Starts program first

private theorem emitted {source h} {p : Program source h} {e}
    (ok : emit p = some e) : e.program = p := by
  unfold emit at ok
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at hit
  split at hit <;> cases hit
  rfl

private def retain {source h} (p : Program source h)
    (first : PlanTree.Picker) (ok : Starts p first) : Option (Selected source h) :=
  match found : emit p with
  | none => none
  | some e => some ⟨e,first,by
      have same := emitted found
      exact same.symm ▸ ok⟩

private def selectWith {α : Type} (source : String) (h : EventText.Header)
    (finish : (p : Program source h) → (first : PlanTree.Picker) → Starts p first → Option α) :
    Option α := do
  match parsed : EventText.core h with
  | some s =>
    if simple s.target.ty && s.globals.all simple then
      return ← finish (.core s parsed (← compileCore source s)) (fun _ => none) rfl
  | none => pure ()
  PlanTree.compileWith h (fun p pick ok => finish (.mixed p) pick ok)

private def buildTarget (source : String) (h : EventText.Header) :=
  selectWith source h (fun p _ _ => emit p)

private def withFirst (source : String) (h : EventText.Header) :=
  selectWith source h retain

private theorem forget_first (source : String) (h : EventText.Header) :
    (withFirst source h).map Selected.toEmission = buildTarget source h := by
  have same (p : Program source h) first ok :
      (retain p first ok).map Selected.toEmission = emit p := by
    unfold retain
    split <;> rename_i hit <;> exact hit.symm
  unfold withFirst buildTarget selectWith
  split
  · split
    · simp only [Option.bind_eq_bind,Option.pure_def]
      cases compileCore source _ <;> simp [same]
    · exact PlanTree.compile_map (fun p pick ok => same (.mixed p) pick ok)
  · exact PlanTree.compile_map (fun p pick ok => same (.mixed p) pick ok)

def compile (source : String) (h : EventText.Header) : Option (Program source h) :=
  (buildTarget source h).map Emission.program

theorem compile_origin {source h} {p : Program source h} (hit : compile source h = some p) :
    ∃ pick, Starts p pick := by
  rw [compile,← forget_first] at hit
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨chosen,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨_,chosen.origin⟩

#print axioms compile_origin
private theorem core_rule {source s} {c : Compiler source s}
    (chosen : compileCore source s = some c) (present : c.route.isSome) :
    derive s = some (c.route.get present).val := by
  unfold compileCore at chosen
  split at chosen
  · split at chosen
    · split at chosen <;> cases chosen
      contradiction
    simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some] at chosen
    obtain ⟨r,hit,eq⟩ := Option.bind_eq_some_iff.mp chosen
    cases eq; exact hit
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some] at chosen
  obtain ⟨r,hit,eq⟩ := Option.bind_eq_some_iff.mp chosen
  cases eq; exact hit

-- A retained Core rule came from the measured derivation. Neither
-- the compact permutation branch nor a mixed attempt stores one.
theorem route_derived {source h s} {parsed : EventText.core h = some s} {c : Compiler source s}
    (built : compile source h = some (.core s parsed c)) (present : c.route.isSome) :
    derive s = some (c.route.get present).val := by
  obtain ⟨e,found,eq⟩ := Option.map_eq_some_iff.mp built
  unfold buildTarget selectWith at found
  split at found
  · split at found
    · obtain ⟨t,made,done⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨u,ok,yes⟩ := Option.bind_eq_some_iff.mp done
      cases yes
      cases (emitted ok).symm.trans eq
      exact core_rule made present
    simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some,PlanTree.compileWith] at found
    repeat' split at found
    · rename_i ok
      cases found
      obtain ⟨_,_,yes⟩ := Option.bind_eq_some_iff.mp ok
      cases (emitted yes).symm.trans eq
    all_goals
      obtain ⟨_,_,yes⟩ := Option.bind_eq_some_iff.mp found
      cases (emitted yes).symm.trans eq
  · rename_i miss
    rw [parsed] at miss
    contradiction

#print axioms route_derived

-- File syntax affects the checked LF header only. An omitted path
-- denotes ordinary No for callers which already have source text.
def headerAt (path source : String) : Option EventText.Header := do
  guard (source.utf8ByteSize ≤ 262144)
  EventText.header (← (Literate.source path source).toOption)

theorem header_code {path source : String} {h : EventText.Header}
    (yes : headerAt path source = some h) :
    ∃ code, Literate.source path source = .ok code ∧
      code.utf8ByteSize = source.utf8ByteSize ∧ EventText.header code = some h := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨code,decoded,parsed⟩ := Option.bind_eq_some_iff.mp next
  cases e : Literate.source path source with
  | error => rw [e] at decoded; contradiction
  | ok text =>
    rw [e] at decoded
    cases decoded
    exact ⟨code,rfl,Literate.source_size e,parsed⟩

structure Target (source : String) (path : String := "") where
  header : EventText.Header
  program : Program source header
  text : String
  parsed : headerAt path source = some header
  built : compile source header = some program
  rendered : text = Compare.render program.tape
  decoded : TextRecord.decodePlan text = some program.tape
  first : PlanTree.Picker
  origin : Starts program first

def target (source : String) (path : String := "") : Option (Target source path) := do
  match parsed : headerAt path source with
  | none => failure
  | some s =>
    match built : withFirst source s with
    | none => failure
    | some e =>
      return ⟨s,e.program,e.text,parsed,by rw [compile,← forget_first,built]; rfl,
        e.rendered,e.decoded,e.first,e.origin⟩

-- Retaining an opening does not change target selection, the program
-- (including its graph inverse), or the exact public text.
theorem target_forget (source path : String) :
    (target source path).map (fun t =>
      ((⟨t.header,t.program⟩ : Σ h, Program source h),t.text)) =
    (do
      let h ← headerAt path source
      let p ← compile source h
      return ((⟨h,p⟩ : Σ h, Program source h),Compare.render p.tape)) := by
  unfold target
  split
  · rename_i off; rw [off]; rfl
  · rename_i h parsed
    simp only [parsed,Option.bind_eq_bind,Option.bind_some,compile,← forget_first]
    split
    · rename_i off; rw [off]; rfl
    · rename_i e hit
      simp [hit,e.rendered]

#print axioms target_forget

def planText (source : String) (path : String := "") : Option String := do
  let t ← target source path
  return t.text

-- Share the checked graph projection with clients which also need the plan.
def Target.record {source path : String} (t : Target source path) (dag : String) : Option String := do
  let g ← EventText.readGraph t.header dag
  let result ← t.program.openGraph g
  let record := Compare.words result.words ++ "\n"
  guard (Boundary.record t.program.tape record = some result.words)
  return record

def valuesText (dag source : String) (path : String := "") : Option String := do
  (← target source path).record dag

-- Use an already selected target when several source grammars share
-- a driver. No graph or record participates in the selection.
def Target.checkLink {source path} (t : Target source path) (tape record : String)
    (dag : Option String) : Option Bool := do
  guard (tape = t.text)
  let inputs ← Boundary.record t.program.tape record
  match dag with
  | none => return Record.check t.program.tape inputs
  | some text =>
    let g ← EventText.readGraph t.header text
    let projected ← t.program.openGraph g
    return decide (inputs = projected.words)

def linkText (source tape record : String) (dag : Option String := none)
    (path : String := "") : Bool :=
  ((target source path).bind fun t => t.checkLink tape record dag) == some true

def planFile (path source : String) := planText source path
def valuesFile (dag path source : String) := valuesText dag source path
def linkFile (path source tape record : String) (dag : Option String := none) :=
  linkText source tape record dag path

variable {path : String}

-- Full and compact texts agree precisely at the reconstructed input
-- vector. The graph itself does not participate in selecting the plan.
theorem graph_iff {source tape record dag} :
    linkText source tape record (some dag) path = true ↔
    ∃ t : Target source path, target source path = some t ∧ tape = t.text ∧
      ∃ g, EventText.readGraph t.header dag = some g ∧
        ∃ o, t.program.openGraph g = some o ∧
          Boundary.record t.program.tape record = some o.words := by
  simp [linkText,Target.checkLink,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t,built,eq,_,read,g,graph,o,projected,rfl⟩
    exact ⟨t,built,eq,g,graph,o,projected,read⟩
  · rintro ⟨t,built,eq,g,graph,o,projected,read⟩
    exact ⟨t,built,eq,o.words,read,g,graph,o,projected,rfl⟩

theorem graph_readback {source tape record dag}
    (ok : linkText source tape record (some dag) path = true) :
    ∃ t : Target source path, ∃ g words xs, target source path = some t ∧ tape = t.text ∧
      EventText.readGraph t.header dag = some g ∧
      Boundary.record t.program.tape record = some words ∧
      prepare t.program.tape words = some xs ∧
      t.program.Annotated g (values xs) ∧ t.program.Reads g (values xs) ∧
      t.program.Valid (values xs) ∧ linkText source tape record none path = true := by
  obtain ⟨t,built,rfl,g,graph,o,projected,read⟩ := graph_iff.mp ok
  exact ⟨t,g,o.words,o.xs,built,rfl,graph,read,o.ready,t.program.annotation projected,
    o.origin,t.program.sound o.ready o.checked,by simp [linkText,Target.checkLink,built,guard,read,o.checked]⟩

theorem graph_record {source dag full} (ok : valuesText dag source path = some full) :
    ∃ t : Target source path, ∃ words, target source path = some t ∧
      Boundary.record t.program.tape full = some words ∧
      ∀ record, linkText source t.text record (some dag) path = true ↔
        Boundary.record t.program.tape record = some words := by
  simp [valuesText,Target.record,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,built,g,graph,o,projected,read,rfl⟩ := ok
  refine ⟨t,o.words,built,read,fun record => ?_⟩
  rw [graph_iff]
  simp [built,graph,projected]

-- Projection recovers evidence for the supplied graph. Only the public
-- source, rendered plan and opening are needed to verify inhabitation.
theorem readback {source dag record} (ok : valuesText dag source path = some record) :
    ∃ t : Target source path, ∃ g words xs, target source path = some t ∧
      EventText.readGraph t.header dag = some g ∧
      Boundary.record t.program.tape record = some words ∧
      prepare t.program.tape words = some xs ∧
      t.program.Reads g (values xs) ∧ t.program.Valid (values xs) ∧
      linkText source t.text record none path = true := by
  simp [valuesText,Target.record,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,ht,g,graph,result,_,read,rfl⟩ := ok
  exact ⟨t,g,result.words,result.xs,ht,graph,read,result.ready,result.origin,
    t.program.sound result.ready result.checked,by simp [linkText,Target.checkLink,ht,read,result.checked,guard]⟩

theorem produced {dag source record} (ok : valuesText dag source path = some record) :
    ∃ tape, planText source path = some tape ∧ linkText source tape record none path = true := by
  obtain ⟨t,_,_,_,built,_,_,_,_,_,linked⟩ := readback ok
  exact ⟨t.text,by simp [planText,built],linked⟩

theorem text_evidence {source tape record} (ok : linkText source tape record none path = true) :
    ∃ s, ∃ p : Program source s, ∃ inputs xs, headerAt path source = some s ∧
      compile source s = some p ∧ tape = Compare.render p.tape ∧
      TextRecord.decodePlan tape = some p.tape ∧
      Boundary.record p.tape record = some inputs ∧
      prepare p.tape inputs = some xs ∧
      p.Valid (values xs) := by
  simp [linkText,Target.checkLink,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,_,rfl,inputs,data,checked⟩ := ok
  obtain ⟨xs,bind,ran,_⟩ := check_iff.mp checked
  have ready := prepare_iff.mpr (And.intro bind ran)
  exact ⟨t.header,t.program,inputs,xs,t.parsed,t.built,t.rendered,t.decoded,data,ready,
    t.program.sound ready checked⟩

-- Multiplication of two witness words has a 512-bit bound. Frequent
-- acceptance at three distinct, certified primes suffices under the
-- residual theorem's authentication and exact-definition hypotheses.
theorem frequent_link {source tape record p inputs xs qs}
    (built : planText source path = some tape)
    (decoded : TextRecord.decodePlan tape = some p)
    (opening : Boundary.record p record = some inputs)
    (ready : prepare p inputs = some xs)
    (exactDefs : Accept ((Boundary.definitions .affine p).map AffineTape.Def.gate) (values xs))
    (unique : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (Boundary.residuals p) (values xs) q)
    (many : 2 < qs.length) :
    linkText source tape record none path = true := by
  obtain ⟨sep,large⟩ := Candidates.bounds unique cert
  simp [planText,Option.bind_eq_some_iff] at built
  obtain ⟨t,ht,rfl⟩ := built
  obtain rfl := Option.some.inj (t.decoded.symm.trans decoded)
  have bound : Bridge.bits t.program.tape.width (Boundary.residuals t.program.tape) ≤ 512 := by
    rw [t.program.width]
    apply Bridge.bits_least.mpr
    intro g _
    cases g <;> simp [Bridge.exponent]
  have checked := Residual.frequent ready exactDefs sep large passes (by omega)
  simp [linkText,Target.checkLink,ht,opening,checked,guard]

#print axioms header_code
#print axioms Program.bound
#print axioms Program.annotation
#print axioms graph_iff
#print axioms graph_readback
#print axioms graph_record
#print axioms produced
#print axioms readback
#print axioms text_evidence
#print axioms frequent_link
end No.Applications
