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
  selection Γ a lin (if conditional then 0 else 1) 0

-- A projection may repeat a previously assembled prefix in both arms.
-- Charge unfolded blocks before allocating any plan slots.
private def measure {Γ a} (r : Rule Γ a) (conditional : Bool) (depth : Nat) : Work Unit := do
  guard (0 < depth)
  match r with
  | .read lin => spend (layout Γ a lin conditional).block.slots.length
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

-- The producer alone sees the graph. Zero is the absent event used
-- while filling a disabled subtree. Real graph addresses start at one.
private structure Output where
  cells : List Nat
  w : Nat
  c : Nat

private def Output.sequence (l r : Output) : Output :=
  let w := l.w + r.w
  let c := l.c + r.c
  ⟨w::c::(l.cells ++ r.cells),w,c⟩

private def Output.paired (l r : Output) : Output :=
  ⟨l.cells ++ r.cells,l.w,l.c⟩

private def visit (g : EventText.Graph) (i : Nat) (off : α)
    (k : CheckEvents.Node → Option α) : Option α :=
  if i = 0 then some off else (g.code i).bind k

private def access (g : EventText.Graph) (Γ : Scope) (a : Ty) (lin : Bool)
    (depth i : Nat) (conditional : Bool) : Option Output := do
  let num ← visit g i 0 fun
    | .var j => if j < depth then some j else none
    | .global j => some (depth+j)
    | _ => none
  if i != 0 then guard (Γ[num]? = some (a,lin))
  let j := if i = 0 then 0 else ((Γ.take num).filter fun b => b.2 == lin).length
  let words ← (layout Γ a lin conditional).inputs (if i = 0 then none else some j)
  let used := lin && i != 0
  return ⟨words,if used then 2^j else 0,if used then 1 else 0⟩

private def produce (g : EventText.Graph) {Γ a} (r : Rule Γ a)
    (depth i : Nat) (conditional : Bool) : Option Output := do
  match r with
  | .read q => access g Γ a q depth i conditional
  | .lam q t =>
    let child ← visit g i 0 fun | .lam b => some b | _ => none
    let b ← produce g t (depth+1) child conditional
    if !q then return b
    let w := b.w / 2
    let c := b.c - 1
    return ⟨w::c::(w+w)::b.cells, w, c⟩
  | .app q f x =>
    let (j,k) ← visit g i (0,0) fun | .app j k => some (j,k) | _ => none
    let l ← produce g f depth j conditional
    let r ← produce g x depth k conditional
    if !q then return ⟨l.cells ++ r.cells,l.w,l.c⟩
    return l.sequence r
  | .pair x y =>
    let (j,k) ← visit g i (0,0) fun | .pair j k => some (j,k) | _ => none
    let l ← produce g x depth j conditional
    let r ← produce g y depth k conditional
    return l.paired r
  | .fst p =>
    let j ← visit g i 0 fun | .proj true j => some j | _ => none
    produce g p depth j conditional
  | .snd p =>
    let j ← visit g i 0 fun | .proj false j => some j | _ => none
    produce g p depth j conditional
  | .inl p =>
    let j ← visit g i 0 fun | .inj true j => some j | _ => none
    produce g p depth j conditional
  | .inr p =>
    let j ← visit g i 0 fun | .inj false j => some j | _ => none
    produce g p depth j conditional
  | .cases subject left right =>
    let (j,k,m) ← visit g i (0,0,0) fun | .cases j k m => some (j,k,m) | _ => none
    let s ← produce g subject depth j conditional
    let l ← produce g left depth k conditional
    let r ← produce g right depth m conditional
    return s.sequence (l.paired r)
  | .choice x y =>
    let first := produce g x depth i true
    let l ← first <|> produce g x depth 0 true
    let r ← produce g y depth (if first.isSome then 0 else i) true
    let w := l.w + r.w
    let c := l.c + r.c
    let selectors := if i = 0 then [0,0] else if first.isSome then [1,0] else [0,1]
    return ⟨selectors ++ w::c::(l.cells ++ r.cells),w,c⟩


-- The compact and branching layouts implement the same contract. A
-- signature admitting only atomic argument reads can take the cheaper
-- path when there are no external object constants.
structure Compiler (s : EventText.Signature) where
  tape : Plan
  inputs : EventText.Graph → Option (List Nat)
  evidence : Values → Evidence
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

private def compileCore (source : String) (s : EventText.Signature) : Option (Compiler s) := do
  if empty : s.globals = [] then
    if let some h := Spine.shape s then
      match emitted : Spine.compile h.problem with
      | none => failure
      | some b =>
        return ⟨Spine.plan source b, Spine.inputs h.problem b, Spine.term h.problem b, rfl, by
          intro inputs xs ready ok
          have proof := Spine.transfer emitted ready ok
          rw [Levels.accepts_eq,Quantitative.closed,decide_eq_true_eq] at proof
          rw [empty,h.goal]
          exact proof⟩
  let r ← derive s
  return ⟨plan source r, fun g => do
      let result ← produce g r 0 g.root false
      return result.cells ++ [result.w + result.c],
    term r, rfl, fun ready ok => transfer r ready ok⟩

-- Both branches retain the source interpretation, including the
-- declaration order under which each reconstructed term is checked.
inductive Program (source : String) (h : EventText.Header) where
  | core (s : EventText.Signature) (parsed : EventText.core h = some s) (p : Compiler s)
  | mixed (p : PlanTree.Program h)

namespace Program
variable {source : String} {h : EventText.Header}

def tape : Program source h → Plan
  | .core _ _ p => p.tape
  | .mixed p => p.plan source

def inputs : Program source h → EventText.Graph → Option (List Nat)
  | .core _ _ p => p.inputs
  | .mixed p => p.inputs source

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

def compile (source : String) (h : EventText.Header) : Option (Program source h) := do
  match parsed : EventText.core h with
  | some s =>
    if simple s.target.ty && s.globals.all simple then
      return .core s parsed (← compileCore source s)
  | none => pure ()
  return .mixed (← PlanTree.compile h)

structure Target (source : String) where
  header : EventText.Header
  program : Program source header
  text : String
  parsed : EventText.header source = some header
  built : compile source header = some program
  rendered : text = Compare.render program.tape
  decoded : TextRecord.decodePlan text = some program.tape

def target (source : String) : Option (Target source) := do
  match parsed : EventText.header source with
  | none => failure
  | some s =>
    match built : compile source s with
    | none => failure
    | some p =>
      guard (p.tape.slots.length ≤ 4096 ∧ p.tape.gates.length ≤ 16384)
      let text := Compare.render p.tape
      if h : TextRecord.decodePlan text = some p.tape then
        return ⟨s,p,text,parsed,built,rfl,h⟩
      else failure

def planText (source : String) : Option String := do
  let t ← target source
  return t.text

def valuesText (dag source : String) : Option String := do
  let t ← target source
  let g ← EventText.readGraph t.header dag
  let inputs ← t.program.inputs g
  guard (Record.check t.program.tape inputs)
  let record := Compare.words inputs ++ "\n"
  guard (Boundary.record t.program.tape record = some inputs)
  return record

def linkText (source tape record : String) : Bool :=
  let result : Option Bool := do
    let t ← target source
    guard (tape = t.text)
    let inputs ← Boundary.record t.program.tape record
    return Record.check t.program.tape inputs
  result == some true

theorem produced {dag source record} (ok : valuesText dag source = some record) :
    ∃ tape, planText source = some tape ∧ linkText source tape record = true := by
  simp [valuesText,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,ht,g,_,js,_,valid,read,rfl⟩ := ok
  exact ⟨t.text, by simp [planText,ht], by simp [linkText,ht,read,valid,guard]⟩

-- The mixed producer has a stronger obligation than inhabitation.
-- Its reconstructed term must read the very graph it was given.
theorem mixed_readback {source dag record h} {p : PlanTree.Program h}
    (ok : valuesText dag source = some record)
    (parsed : EventText.header source = some h)
    (built : compile source h = some (.mixed p)) :
    ∃ g words xs, EventText.readGraph h dag = some g ∧
      Boundary.record (p.plan source) record = some words ∧
      prepare (p.plan source) words = some xs ∧
      IndexEvents.Reads g [] g.root (p.evidence (values xs)) ∧
      Index.verify (p.declarations.map Index.normal) (Index.normal p.target)
        (p.evidence (values xs)) = true := by
  simp [valuesText,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨s,program,_,hp,hb,_,_⟩,_,g,graph,words,inputs,valid,read,rfl⟩ := ok
  obtain rfl := Option.some.inj (hp.symm.trans parsed)
  obtain rfl := Option.some.inj (hb.symm.trans built)
  obtain ⟨xs,ready,reads⟩ := PlanTree.readback (source:=source) (p:=p) (g:=g) inputs
  exact ⟨g,words,xs,graph,read,ready,reads,PlanTree.transfer p ready valid⟩

theorem text_evidence {source tape record} (ok : linkText source tape record = true) :
    ∃ s, ∃ p : Program source s, ∃ inputs xs, EventText.header source = some s ∧
      compile source s = some p ∧ tape = Compare.render p.tape ∧
      TextRecord.decodePlan tape = some p.tape ∧
      Boundary.record p.tape record = some inputs ∧
      prepare p.tape inputs = some xs ∧
      p.Valid (values xs) := by
  simp [linkText,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,_,rfl,inputs,data,checked⟩ := ok
  obtain ⟨xs,bind,ran,_⟩ := check_iff.mp checked
  have ready := prepare_iff.mpr (And.intro bind ran)
  exact ⟨t.header,t.program,inputs,xs,t.parsed,t.built,t.rendered,t.decoded,data,ready,
    t.program.sound ready checked⟩

-- Multiplication of two witness words has a 512-bit bound. Frequent
-- acceptance at three distinct, certified primes suffices under the
-- residual theorem's authentication and exact-definition hypotheses.
theorem frequent_link {source tape record p inputs xs qs}
    (built : planText source = some tape)
    (decoded : TextRecord.decodePlan tape = some p)
    (opening : Boundary.record p record = some inputs)
    (ready : prepare p inputs = some xs)
    (exactDefs : Accept ((Boundary.definitions .affine p).map AffineTape.Def.gate) (values xs))
    (unique : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (Boundary.residuals p) (values xs) q)
    (many : 2 < qs.length) :
    linkText source tape record = true := by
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
  simp [linkText,ht,opening,checked,guard]

#print axioms produced
#print axioms mixed_readback
#print axioms text_evidence
#print axioms frequent_link
end No.Applications
