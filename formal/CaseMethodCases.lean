import DefinitionChain
import CaseChain
import MethodContinuation

/- Each observation shares one source, input graph, event table and
   immediate result across its nonempty list of negative candidates.
   The source proof suffices for typing. An optional second set of
   rows checks the result independently when it can be annotated. -/
open No

-- Both the argument order and intervening binders affect how much
-- syntax the substitution creates. Test the exact reader thresholds.
section
open No.Explicit (Raw)
open No.EventText.CoreReduct (fitsFields)

private def double : Nat → Raw → Raw
  | 0,x => x
  | n+1,x => let t := double n x; .pair t t

private def body : Raw := .proj true (double 7 (.var 1))
private def fields : List Raw := [double 7 (.var 2),.nat]
#guard fitsFields body fields
#guard !fitsFields body fields [.nat]
#guard !fitsFields (.neg body) fields
#guard fitsFields (.neg body) fields.reverse
#guard fitsFields (.pi .zero .universe (.var 1)) [EventText.closeLams 254 (.var 0)]
#guard !fitsFields (.pi .zero .universe (.var 1)) [EventText.closeLams 254 (.var 0)] [.nat]
#guard !fitsFields (.pi .zero .universe (.var 1)) [EventText.closeLams 255 (.var 0)]
#guard fitsFields (.pi .zero .universe (.var 0)) [EventText.closeLams 255 (.var 0)]

-- One raw variable can stand for an index, an object, or a type
-- argument. The observed application resolves its checked role.
private def armCall : Raw :=
  .app (.app (.proj true (.pair (.lam (.lam (.var 1))) .nat)) (.var 1)) (.var 0)
#guard decide (EventText.replayFields (some ⟨[.typeVar,.index],[]⟩) armCall = .var 1)
#guard decide (EventText.replayFields (some ⟨[.index,.index],[]⟩) armCall = .var 1)
#guard decide (EventText.replayFields (some ⟨[.index,.proof],[.object]⟩) armCall = .var 1)
#guard decide (EventText.replayFields (some ⟨[.index,.typeVar],[]⟩) armCall = .var 1)

-- Under otherwise identical roles, a bound natural type cannot be
-- treated as an object. An identity lambda is an object, while an
-- erased motive can refer to a surrounding type variable.
#guard decide (EventText.replayFields (some ⟨[.index,.proof],[.nat]⟩) armCall =
  EventText.selectMethod armCall)
#guard EventText.MixedReduct.eligible ⟨[],[]⟩ (.lam (.var 0))
#guard !EventText.MixedReduct.eligible ⟨[.typeVar],[]⟩ (.lam (.var 1))
#guard !EventText.MixedReduct.eligible ⟨[.motive],[]⟩ (.lam (.app (.var 1) (.var 0)))

-- The function field is the same in both calls. Its result comes
-- from the older captured slot, shifted through the new lambda.
private def captured : Raw :=
  .app (.lam (.proj true (.pair (.var 2) (.var 0)))) (.var 0)

private def capturesObject (k : EventText.MixedReduct.Shape) :=
  (EventText.MixedReduct.stableShape ⟨[.proof,.proof],[.fn .object,k]⟩ captured).knownObject

#guard capturesObject .object
#guard !capturesObject .nat
#guard !capturesObject .unknown
#guard !EventText.MixedReduct.usesOperand 0 (.app (.var 1) (.var 0))

end

-- Substituting 2 for i makes p (i+2) closed. The arithmetic operand
-- keeps its exact new syntax even though its result index normalizes.
section
open No.Index

private def fiber := Ty.pred 7 (.add (.var 0) (.lit 2))
private def usesIndex := Proof.atNat .one fiber (.localVar 0) (.var 0)
private def closedIndex := usesIndex.reindex (Core.cons (.lit 2) Ix.var)
#guard check [.pi .one fiber] fiber usesIndex
#guard check [.pi .one fiber] (Ty.pred 7 (.add (.lit 2) (.lit 2))) closedIndex
#guard !check [.pi .one fiber] (Ty.pred 7 (.lit 3)) closedIndex
#guard !check [.pi .many fiber] (Ty.pred 7 (.lit 4)) closedIndex
#guard match closedIndex with
  | .convert a (.atNat .one _ _ (.lit 2)) => decide (a = Ty.pred 7 (.lit 4))
  | _ => false
#guard match usesIndex.reindex (Ix.var ∘ Nat.succ) with
  | .atNat .one _ _ (.var 1) => true
  | _ => false

-- The first application normalizes an ordinary natural arrow to
-- a natural product. The next input is still an object variable in
-- the original body. Opening the wrong role would leave it unbound.
private def nat := Ty.base .nat
private def convertedCall (q : Kernel.Grade) : Proof :=
  .atNat .one nat (.atNat .zero (.arr .one nat nat)
    (.intro .zero (.lam q (.localVar 0))) (.lit 2)) (.lit 3)

private def numeral : Proof → Option Ix
  | .natural x => some x
  | .convert _ p => numeral p
  | _ => none

#guard verify [] nat (convertedCall .one)
#guard !verify [] nat (convertedCall .many)
#guard match EventText.MixedReduct.applyInputs [.index (.lit 2),.index (.lit 3)] (convertedCall .one) with
  | some p => verify [] nat p && decide (numeral p = some (.lit 3))
  | none => false

-- An ordinary erased type and a nullary motive have distinct
-- binders. Each can specialize an identity's domain to nat.
private def identityAt (a : Ty) : Ty := .arr .one a a
private def call (head : Proof) := Proof.atNat .one nat head (.lit 7)
private def through (f : Proof) :=
  verify [] nat (call f) &&
    match EventText.MixedReduct.applyInputs [.parameter,.index (.lit 7)] (call f) with
    | some p => verify [] nat p && decide (numeral p = some (.lit 7))
    | none => false
private def ident := Proof.lam .one (.localVar 0)
#guard through (.atTy (identityAt (.tvar 0)) nat (.introTy ident))
#guard through (.atMotive 0 (identityAt (.motive 0 [])) nat (.introMotive ident))
#guard !through (.atTy (identityAt (.tvar 0)) nat (.introMotive ident))
#guard !through (.atMotive 0 (identityAt (.motive 0 [])) nat (.introTy ident))
private def withArgument (width : Nat) :=
  Proof.atMotive width (identityAt (.motive 0 [.lit 0])) nat (.introMotive ident)
#guard !verify [] nat (call (withArgument 0))
#guard (EventText.MixedReduct.applyInputs [.parameter] (withArgument 0)).isNone
#guard through (withArgument 1)

-- For P i j = p (i + 3*j), P 2 3 is p 11. Transposing its arguments
-- would check a different identity, at p 9.
private def binary :=
  Proof.atMotive 2 (identityAt (.motive 0 [.lit 2,.lit 3]))
    (.pred 7 (.add (.var 1) (.mul (.lit 3) (.var 0)))) (.introMotive ident)
#guard verify [] (identityAt (.pred 7 (.lit 11))) binary
#guard match EventText.MixedReduct.applyInputs [.parameter] binary with
  | some p => verify [] (identityAt (.pred 7 (.lit 11))) p &&
      !verify [] (identityAt (.pred 7 (.lit 9))) p
  | none => false

end

private def checkRows (source dag rows : String) : Option Unit := do
  let plan ← EventProof.planText dag source
  let record ← EventProof.valuesText rows dag source
  guard (EventProof.linkText dag source plan record)

private def compareMethod (observes : String → String → String → Bool)
    (source dag rows actual : String) : Option Unit := do
  checkRows source dag rows
  guard (observes source dag actual)

-- The comparison also supplies the premises of the preservation theorem.
example {source dag rows actual}
    (ok : compareMethod EventText.observes source dag rows actual = some ()) :
    ∃ h g j r rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ EventText.readGraph h actual = some r ∧
      r.expand 256 r.root = some rhs ∧ EventText.TypedReduct g j rhs := by
  simp [compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen⟩ := ok
  obtain ⟨_,_,_,_,_,_,src,graph,built,_,_,output,exp,_,_,typed⟩ :=
    EventText.observed_reduct link seen
  exact ⟨_,_,_,_,_,src,graph,built,output,exp,typed⟩

-- Even a projected inline handler beneath lambdas can lose its
-- expected type. No event rows from the evaluator's result are needed.
example {source dag rows actual}
    (ok : compareMethod EventText.observesUnder source dag rows actual = some ()) :
    ∃ h g j r d rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ EventText.readGraph h actual = some r ∧
      r.expand 256 r.root = some rhs ∧ EventText.CaseUnder h g d rhs ∧
      EventText.TypedReduct g j rhs := by
  simp [compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen⟩ := ok
  exact EventText.observed_under link seen

private def compareDemand (source dag rows reached actual : String) : Option Unit :=
  compareMethod (fun s g => EventText.observesDemand s g reached) source dag rows actual

example {source dag rows reached actual}
    (ok : compareDemand source dag rows reached actual = some ()) :
    ∃ h g j q r p mid rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧
      EventText.readGraph h reached = some q ∧ q.expand 256 q.root = some mid ∧
      EventText.readGraph h actual = some r ∧ r.expand 256 r.root = some rhs ∧
      EventText.Demanded h g p mid rhs ∧ EventText.TypedReduct g j mid ∧
      EventText.TypedReduct g j rhs := by
  simp [compareDemand,compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen⟩ := ok
  exact EventText.observed_demand link seen

private def compareUnder (source dag rows actual output : String) : Option Unit := do
  compareMethod EventText.observesUnder source dag rows actual
  checkRows source actual output

example {source dag rows actual output}
    (ok : compareUnder source dag rows actual output = some ()) :
    ∃ h g j r k d rhs, EventText.header source = some h ∧
      EventText.readGraph h dag = some g ∧ EventProof.interpret h dag = some j ∧ j.valid ∧
      EventText.readGraph h actual = some r ∧ EventProof.interpret h actual = some k ∧ k.valid ∧
      r.expand 256 r.root = some rhs ∧ EventText.CaseUnder h g d rhs ∧
      EventText.TypedReduct g j rhs ∧ Usage.run k.flow = Usage.run j.flow := by
  simp [compareUnder,compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨_,_,_,_,link⟩,seen⟩,_,_,_,_,checked⟩ := ok
  exact EventText.compared_under link seen checked

-- A valid input graph may be neutral or lack its final handler.
-- Keep these controls in the same batch as the positive reductions.
private def blocked (src dag rows : String) : Option Unit := do
  checkRows src dag rows
  let h ← EventText.header src
  let g ← EventText.readGraph h dag
  guard (g.demandStep h).isNone

-- Keep the projected method, the selected arm and its field substitutions
-- separate. Every alternative must expand as a graph in the same header.
private def compareArm (src dag rows actual arm : String) : Option Unit := do
  compareDemand src dag rows dag actual
  guard (EventText.observesSelection src dag actual arm)

private def compareBeta (src dag rows actual arm result : String) : Option Unit := do
  compareArm src dag rows actual arm
  guard (EventText.observesBeta src dag arm result)

example {src dag rows actual arm result}
    (ok : compareBeta src dag rows actual arm result = some ()) :
    ∃ h g j op mid method x y, EventText.header src = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ h.expandGraph arm = some x ∧
      h.expandGraph result = some y ∧ EventText.TypedReduct g j x ∧ EventText.BetaReduct h g j op mid method x y := by
  simp [compareBeta,compareArm,compareDemand,compareMethod,checkRows,guard,
    Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨⟨_,_,_,_,link⟩,_⟩,selected⟩,beta⟩ := ok
  obtain ⟨h,g,j,op,mid,method,x,y,src,graph,built,valid,_,read,done,_,_,_,_,_,typed,reduced⟩ :=
    EventText.observed_beta link selected beta
  exact ⟨h,g,j,op,mid,method,x,y,src,graph,built,valid,read,done,typed,reduced⟩

private def blockedArm (opaqueArg : Bool) (src dag rows actual arm : String) : Option Unit := do
  compareArm src dag rows actual arm
  let h ← EventText.header src
  let g ← EventText.readGraph h dag
  let scope ← EventText.fieldLayout h g
  let selected := g.demandStep h EventText.selectMethod
  guard (selected = g.demandStep h (EventText.replayFields scope))
  guard (opaqueArg = decide (selected ≠ g.demandStep h (EventText.replayFields none)))

private def neutral (src dag rows actual : String) : Option Unit := do
  compareDemand src dag rows dag actual
  let h ← EventText.header src
  let g ← EventText.readGraph h dag
  guard (g.demandStep h EventText.selectMethod = g.demandStep h)

-- Each source has one observed result followed by all its negative
-- candidates. Graphs and event tables end with a single newline.
private abbrev Reader := StateT (List String) Option

private def takeBlock : Reader String := do
  let x :: xs ← get | failure
  set xs
  return x

private def graph : Reader String := do
  return (← takeBlock) ++ "\n"

-- Rejection must be due to a different term. A graph that cannot be
-- expanded against this header is not a negative observation.
private def reject (h : EventText.Header) (observe : String → Bool) : Reader String := do
  let other ← graph
  let _ ← liftM (h.expandGraph other)
  guard (!observe other)
  return other

private def declaredTerms {real raw source dag bodySource bodyDag : String}
    (d : EventText.Delta.Declaration real raw source dag bodySource bodyDag)
    (text : String) : Reader (No.Explicit.Raw × No.Explicit.Raw) := do
  let (g,k) ← liftM (EventText.readDefinition d.caller.header d.name d.slot text)
  return (← liftM (g.expand 256 g.root),← liftM (g.expand 256 k))

-- Check every opaque body first, including the circular one. Only the
-- matching body can discharge the declaration, and only a prefix free
-- of other object assumptions permits the closed conclusion.
private def closedDefinition (src dag rows : String) (closed : Bool) : Reader Unit := do
  let real ← takeBlock
  let raw ← graph
  let bodySource ← takeBlock
  let tape ← liftM (EventProof.planText dag src)
  let record ← liftM (EventProof.valuesText rows dag src)
  guard (EventProof.linkText dag src tape record)
  for matchesBody in [true,false,false] do
    let body ← graph
    let steps ← graph
    let bodyTape ← liftM (EventProof.planText body bodySource)
    let values ← liftM (EventProof.valuesText steps body bodySource)
    guard (EventProof.linkText body bodySource bodyTape values)
    let read := EventText.Delta.declaration real raw src dag bodySource body
    guard (read.isSome == matchesBody)
    if let some d := read then
      guard (IndexPositive.dataBefore d.caller.header d.slot == closed)
      guard (decide (d.caller.state.goal = .allTy (.tvar 0)) == !closed)
    let result := EventText.Delta.checkClosed real raw src dag bodySource body
      tape record bodyTape values
    guard (result.isSome == (matchesBody && closed))

-- The same expanded result can hide two different definitions.
private def changedDeclaration {real raw source dag bodySource bodyDag : String}
    (d : EventText.Delta.Declaration real raw source dag bodySource bodyDag)
    (original changed : String) : Reader No.Explicit.Raw := do
  let (term,payload) ← declaredTerms d original
  let (same,other) ← declaredTerms d changed
  guard (term = same ∧ payload = d.callee.term ∧ payload ≠ other)
  return term

-- Each changed definition also has a real Rust observation, a linked
-- body and the same caller. Crossing the two distinguishes equality
-- of the declaration from merely having the right type.
private def checkDefinition (selected retained : Bool)
    (h : EventText.Header) (src dag rows : String) : Reader Unit := do
  liftM (checkRows src dag rows)
  let bodySource ← takeBlock
  let checkedBody : Reader String := do
    let body ← graph
    liftM (checkRows bodySource body (← graph))
    return body
  let trace : Reader (String × String × String × Option String × String) := do
    let body ← checkedBody
    let real ← takeBlock
    let raw ← graph
    let method ← if selected then some <$> graph else pure none
    let reached ← graph
    return (real,raw,body,method,reached)
  let observe (input real raw body : String) (method : Option String) (after : String) : Bool :=
    match method with
    | none => EventText.observesDefinition real raw src input bodySource body after
    | some step => EventText.observesHandler real raw src input bodySource body step after
  let (real,raw,body,method,reached) ← trace
  let (changed,alternate,other,otherMethod,next) ← trace
  let seen (r g b : String) : String → Bool := observe dag r g b method
  guard (seen real raw body reached)
  guard (observe dag changed alternate other otherMethod next)
  guard (!seen changed raw body reached)
  guard (!seen real alternate body reached)
  guard (!seen real raw other reached)
  guard (!seen real raw body next)
  guard (!observe reached real raw body method reached)
  -- The opaque source alone permits a circular reference.
  let circular ← checkedBody
  guard (!seen real raw circular reached)
  let _ ← reject h (seen real raw body)
  let d ← liftM (EventText.Delta.declaration real raw src dag bodySource body)
  if let some step := method then
    let some different := otherMethod | failure
    let term ← changedDeclaration d step different
    guard (!observe dag real raw body otherMethod reached)
    let wrong ← graph
    let (opposite,payload) ← declaredTerms d wrong
    guard (term ≠ opposite ∧ payload = d.callee.term)
    guard (!observe dag real raw body (some wrong) reached)
  if retained then
    let forged ← graph
    let term ← changedDeclaration d reached forged
    guard (!seen real raw body forged)
    let dropped ← reject h (seen real raw body)
    guard (h.expandGraph dropped = some term)
  return ()

private def weakLeg (n : Nat) : Reader EventText.Delta.Leg := do
  guard (n ≤ 256)
  let method ← graph
  let steps ← (List.range n).mapM fun _ => do
    let action ← takeBlock
    return (action,← graph)
  let reached ← graph
  return ⟨method,steps,reached⟩

-- Only the original caller and the closed body have event openings.
-- Both definitions reach the same last graph, but the intermediate
-- caller determines exactly which proof can continue the path.
private def checkChain (n : Nat) (src dag rows : String) : Reader Unit := do
  liftM (checkRows src dag rows)
  let cert ← takeBlock
  let leg : Reader EventText.Delta.Leg := do weakLeg (← liftM (← takeBlock).toNat?)
  let read : Reader (String × String × String × EventText.Delta.Resume × EventText.Delta.Leg) := do
    let body ← graph
    liftM (checkRows cert body (← graph))
    let real ← takeBlock
    let raw ← graph
    let first ← leg
    let middle ← graph
    return (real,raw,body,⟨first,middle⟩,← leg)
  let (real,raw,body,first,last) ← read
  let (other,alt,changed,earlier,later) ← read
  guard (n = first.steps.length + last.steps.length + earlier.steps.length + later.steps.length)
  let run := EventText.observesChain real raw src dag cert body
  guard (run [first] last)
  guard (EventText.observesChain other alt src dag cert changed [earlier] later)
  guard (last.after = later.after ∧ first.shadow ≠ earlier.shadow)
  let shortened ← graph
  let stale ← liftM (EventText.Delta.readInput src shortened)
  guard (Index.verify stale.state.globals stale.state.goal stale.proof.term)
  guard (!run [{first with shadow := shortened}] last)
  guard (!run [{first with shadow := earlier.shadow}] last)
  guard (!run [{first with after := earlier.after}] later)
  guard (!run [first] later && !run [] last)
  guard (!EventText.observesWeak real raw src dag cert body first.method
    (first.steps ++ last.steps) last.after)

-- A supplied higher-order field can itself reduce before unfolding
-- the definition. Only the original caller and its body are linked.
private def checkWeak (n : Nat) (h : EventText.Header) (src dag rows : String) : Reader Unit := do
  guard (n ≤ 256)
  liftM (checkRows src dag rows)
  let bodySource ← takeBlock
  let body ← graph
  liftM (checkRows bodySource body (← graph))
  let real ← takeBlock
  let raw ← graph
  let ⟨method,steps,reached⟩ ← weakLeg n
  let observe (trace result) := EventText.observesChain real raw src dag bodySource body []
    ⟨method,trace,result⟩
  guard (observe steps reached)
  -- Swapping adjacent beta residuals preserves the entire label
  -- sequence and endpoint. Removing one also preserves the endpoint.
  let first :: x :: y :: tail := steps | failure
  guard (x.1 = "beta" ∧ x.1 = y.1 ∧ x.2 ≠ y.2 ∧ tail ≠ [])
  guard (!observe (first :: y :: x :: tail) reached)
  guard (!observe (first :: y :: tail) reached)
  let tag := if first.1 == "proj" then "beta" else "proj"
  guard (!observe ((tag,first.2) :: x :: y :: tail) reached)
  let forged ← graph
  let d ← liftM (EventText.Delta.declaration real raw src dag bodySource body)
  let _ ← changedDeclaration d first.2 forged
  guard (!observe ((first.1,forged) :: x :: y :: tail) reached)
  let wrong ← reject h (observe steps)
  -- Even changing both copies of the endpoint leaves the earlier
  -- caller intact. An inside argument cannot trade places with one
  -- outside the waiting subject.
  let last ← liftM steps.getLast?
  guard (!observe (steps.dropLast ++ [(last.1,wrong)]) wrong)
  return ()

-- Produce private slots only for the test. Replaying them goes
-- through the same plan decoder and gate checks as other openings.
private structure Slots where
  bits : Nat
  count : Nat
  tail : List Nat := []

private def Slots.words (r : Slots) := r.bits :: r.count :: r.tail

private def witness : Usage.Flow → Option Slots
  | .blocked => none
  | .skip | .erased _ => some ⟨0,0,[]⟩
  | .read i => some ⟨2^i,1,[]⟩
  | .many b => witness b
  | .bind b => do
    let child ← witness b
    let bits := child.bits / 2
    return ⟨bits,child.count-1,(bits+bits)::child.words⟩
  | .seq a b => do
    let l ← witness a
    let r ← witness b
    return ⟨l.bits+r.bits,l.count+r.count,r.words++l.words⟩
  | .alt a b => do
    let l ← witness a
    let r ← witness b
    return ⟨l.bits,l.count,r.words++l.words⟩

section
open EventText.Subject

private def prepare (tagged : Bool) (src dag actual : String) (mode : Eliminators.Rule) :
    Option (Σ s g, Replay.Receipt src dag actual s g) := do
  if tagged then
    let p ← Tag.program src dag actual mode
    return ⟨_,_,p.step⟩
  let p ← Replay.program src dag actual mode
  return ⟨_,_,p.step⟩

private def openings (tagged : Bool) (src dag actual : String) (mode : Eliminators.Rule)
    (repeatAt : Option String) :
    Option (Replay.Site × EventText.Subject.Graph × (String → Bool) × (String → Bool)) := do
  let ⟨site,g,p⟩ ← prepare tagged src dag actual mode
  let opens := if tagged then Tag.opens else Replay.opens
  let tape := Compare.render p.plan
  let full := (← witness p.flow).words
  let xs ← Record.prepare p.plan full
  let compact := Boundary.pack p.plan xs
  let ok := opens src dag actual mode tape
  let values := Compare.words full ++ "\n"
  let small := Boundary.render compact
  guard (ok values && ok small)
  guard (!ok (Compare.words (full.set 0 1) ++ "\n"))
  guard (!ok (Boundary.render (compact.set 0 1)))
  -- A different public statement with identical use still needs its
  -- own plan. Whitespace preserves the entire declaration telescope.
  let fresh := src ++ " "
  let _ ← prepare tagged fresh dag actual mode
  guard (!opens fresh dag actual mode tape small)
  if let some caller := repeatAt then
    let ⟨_,_,again⟩ ← prepare tagged src caller actual mode
    let other := Compare.render again.plan
    guard (caller ≠ dag ∧ other ≠ tape ∧ again.selected = p.selected)
    guard (opens src caller actual mode other small)
    guard (!opens src caller actual mode tape small && !opens src dag actual mode other small)
  return (site,g,(fun changed => opens src dag changed mode tape small),p.matchesSelection)

-- A source-level predicate retains the subject. A legitimate
-- neutral result still requires a checked input and a real open call.
private def named (src dag rule kind : String) (n : Nat) : Reader Unit := do
  let mode ← match rule with
    | "caseDep" => pure Eliminators.Rule.dependent
    | "ind" => pure Eliminators.Rule.induction
    | _ => failure
  let seen := EventText.Subject.observe src dag mode
  if n == 0 then
    guard (seen none && !seen (some dag))
    guard (EventText.Subject.Replay.program src dag dag mode).isNone
    return ()
  let repeatAt ← if kind == "tagged-repeat" then some <$> graph else pure none
  let actual ← graph
  let tagged := kind != "named"
  guard (seen (some actual) == !tagged && !seen none)
  let (s,input,reuse,selected) ← liftM (openings tagged src dag actual mode repeatAt)
  for i in [:n] do
    let changed ← graph
    guard (!seen (some changed) && !reuse changed)
    guard (prepare tagged src dag changed mode).isNone
    -- The first alternative is the actual method after projection.
    -- Its typing and use follow from the same opening. Independently
    -- check LF eligibility only for the deliberately altered terms.
    guard (selected changed == (i == 0))
    if i > 0 then
      let g ← liftM (EventText.Subject.read s.h s.extra changed)
      guard (g.name = s.h.name ∧ g.goal = s.goal ∧ g.binders = input.binders)
      let typed := s.check input g.term
      if kind == "tagged-unpaid" then
        let some u := typed | failure
        guard (Usage.run u [] = none)
      else
        guard (typed.isSome == (kind == "tagged-typed" || repeatAt.isSome))
        if let some u := typed then guard (Usage.run u [] = some [])

-- Two valid definitions have the same method type, lexical context and
-- record. The real graph and the returned body must each agree with
-- the supplied definition, including its permutation of open fields.
private def bodyPair (accept full : String → String → String → Bool) : Reader Unit := do
  let first ← takeBlock
  let a ← graph
  let u ← graph
  let second ← takeBlock
  let b ← graph
  let v ← graph
  guard (accept first a u && accept second b v)
  guard (full first a u)
  guard (!accept first b v && !accept first a v)

private def bodies (src dag current : String) : Reader Unit := do
  let some p := Tag.program src dag current .dependent | failure
  let some words := witness p.step.flow | failure
  let some full := Record.prepare p.step.plan words.words | failure
  let accept := p.step.opensBody (Compare.render p.step.plan)
  bodyPair (accept (Boundary.render (Boundary.pack p.step.plan full)))
    (accept (Compare.words words.words ++ "\n"))

private def directBodies (src dag current : String) : Reader Unit := do
  guard (Replay.program src dag current .dependent).isNone
  let some p := Replay.programWith 2 src dag current .dependent | failure
  let some words := witness p.step.flow | failure
  let some full := Record.prepare p.step.plan words.words | failure
  let tape := Compare.render p.step.plan
  let packed := Boundary.render (Boundary.pack p.step.plan full)
  bodyPair (p.opensDirect tape packed) (p.opensDirect tape (Compare.words words.words ++ "\n"))
  -- At the opposite subject the same term consumes the same slots,
  -- but it fails the checked caller's actual goal.
  let other ← graph
  let some swapped := read p.s.h p.s.ledger other | failure
  let localSig := Method.environment (Replay.site p.s) p.g
  let some charge := Replay.under {} localSig swapped.goal swapped.term | failure
  guard (Usage.run charge [] = some [])
  guard (Replay.under {} localSig p.g.goal swapped.term).isNone
  -- Unused declarations still determine the original header ordinals.
  let fresh ← takeBlock
  let some next := Replay.programWith 2 fresh dag current .dependent | failure
  guard (next.step.opens (Compare.render next.step.plan) packed)
  guard (!next.step.opens tape packed)


-- The wrong result has the same LF type, budget and earlier-global
-- layout. The observed expression must be the exact specialization.
private def directApplication (src dag current : String) : Reader Unit := do
  let mode ← match ← takeBlock with
    | "caseDep" => pure Eliminators.Rule.dependent
    | "ind" => pure Eliminators.Rule.induction
    | _ => failure
  let some p := Replay.programWith 2 src dag current mode | failure
  let some words := witness p.step.flow | failure
  let some full := Record.prepare p.step.plan words.words | failure
  let tape := Compare.render p.step.plan
  let packed := Boundary.render (Boundary.pack p.step.plan full)
  let real ← takeBlock
  let raw ← graph
  let actual ← graph
  let wrong ← graph
  let altered ← graph
  guard (p.opensDirect tape packed real raw actual)
  guard (p.opensDirect tape (Compare.words words.words ++ "\n") real raw actual)
  guard (!p.opensDirect tape packed real raw wrong)
  guard (!p.opensDirect tape packed real raw altered)


-- Each source adds one earlier definition. The one-step observation,
-- both two-step results and the full and compact records share one
-- opaque input. A well-typed body at another source is not a match.
private def directFollow (src dag current : String) : Reader Unit := do
  let some p := Replay.programWith 5 src dag current .dependent | failure
  let some words := witness p.step.flow | failure
  let some full := Record.prepare p.step.plan words.words | failure
  let tape := Compare.render p.step.plan
  let packed := Boundary.render (Boundary.pack p.step.plan full)
  let triple : Reader (String × String × String) := do
    return (← takeBlock,← graph,← graph)
  let (base,initial,first) ← triple
  let (more,a,x) ← triple
  let (last,b,y) ← triple
  let (other,c,z) ← triple
  let check := p.follows tape packed base initial first
  guard (check [more] a x && check [more,last] b y && check [more,other] c z)
  guard (p.follows tape (Compare.words words.words ++ "\n") base initial first [more,last] b y)
  guard (!check [more,last] c z && !check [more,last] b z)
  guard (!check [last] b y && !check [more,last] a y)
  -- A second duplicating body checks at the original product. It
  -- would copy the already expanded argument into every leaf. Check
  -- its size from the actual spine before materializing the result.
  let large ← takeBlock
  let site := Replay.site p.s
  let some start := Method.direct site p.g p.r.term src base initial first | failure
  let some one := Method.move site p.g start.start more | failure
  let some two := Method.move site p.g one.result last | failure
  let some defn := Method.text site two.j two.method more large | failure
  let some code := defn.term | failure
  let some term := EventText.strip one.result.args.length code | failure
  let some flow := Replay.under {} (Method.environment site p.g) two.method.ty code | failure
  guard (Usage.run flow [] = some [])
  guard (EventText.CoreReduct.fitsFields code [] one.result.args)
  guard (!EventText.CoreReduct.fitsClosed site.scope.length term one.result.args)
  guard (Method.move site p.g one.result large).isNone

end

-- The shared graph orders declarations by first use. Two distinct
-- source slots may have the same checked body node.
private def definitions (source dag : String) (n : Nat) : Reader Unit := do
  let some (h,defs) := EventText.definedHeader source | failure
  let some (_,sites) := EventText.definedGraph h defs dag | failure
  guard ((EventText.header source).isNone && (EventText.readGraph h dag).isNone)
  guard (defs.map EventText.SourceBody.slot != sites.map EventText.BodySite.slot)
  guard (¬ (sites.map EventText.BodySite.body).Nodup)
  guard (EventText.DefinitionChain.check source dag).isSome
  let some accepted := (← takeBlock).toNat? | failure
  for _ in [:accepted] do
    guard (EventText.DefinitionChain.check (← takeBlock) (← graph)).isSome
  for _ in [:n] do
    guard (EventText.DefinitionChain.check (← takeBlock) (← graph)).isNone

private def comparison : Reader Nat := do
  let [kind,count] := (← takeBlock).splitOn " " | failure
  let some n := count.toNat? | failure
  let src ← takeBlock
  let dag ← graph
  if kind == "definitions" then
    definitions src dag n
    return n
  if kind == "direct-follow" then
    guard (n = 5)
    directFollow src dag (← graph)
    return n
  if kind == "direct-apply" then
    guard (n = 2)
    directApplication src dag (← graph)
    return n
  if kind == "direct-body" then
    guard (n = 4)
    directBodies src dag (← graph)
    return n
  if kind == "named-body" then
    guard (n = 2)
    bodies src dag (← graph)
    return n
  if ["named","named-stuck","tagged","tagged-typed","tagged-unpaid","tagged-repeat"].contains kind then
    guard ((kind == "named-stuck") == (n == 0))
    named src dag (← takeBlock) kind n
    return n
  let rows ← graph
  if kind == "blocked" then
    guard (n = 0)
    liftM (blocked src dag rows)
    return 0
  guard (0 < n)
  let h ← liftM (EventText.header src)
  let negatives (observe : String → Bool) (more : String → Reader Unit := fun _ => pure ()) : Reader Unit := do
    for _ in [:n] do
      let changed ← reject h observe
      more changed
  match kind with
  | "defined" | "postulate" =>
    let closed := kind == "defined"
    guard (n = if closed then 2 else 3)
    closedDefinition src dag rows closed
  | "weak" => checkWeak n h src dag rows
  | "chain" => checkChain n src dag rows
  | "delta" | "retained" | "handler" | "handler-retained" =>
    let selected := kind == "handler" || kind == "handler-retained"
    let retained := kind == "retained" || kind == "handler-retained"
    guard (n = (if retained then 4 else 2) + selected.toNat)
    checkDefinition selected retained h src dag rows
  | "root" | "under" =>
    let observe := if kind == "root" then EventText.observes else EventText.observesUnder
    liftM (compareMethod observe src dag rows (← graph))
    negatives (observe src dag)
  | "replay" =>
    let output ← graph
    liftM (compareUnder src dag rows (← graph) output)
    negatives (EventText.observesUnder src dag)
  | "reached" =>
    let reached ← graph
    let wrong ← graph
    let actual ← graph
    liftM (compareDemand src dag rows reached actual)
    let _ ← liftM (h.expandGraph wrong)
    guard (!EventText.observesDemand src dag wrong actual)
    negatives (EventText.observesDemand src dag reached)
  | "demand" | "neutral" =>
    let actual ← graph
    if kind == "neutral" then liftM (neutral src dag rows actual)
    else liftM (compareDemand src dag rows dag actual)
    negatives (EventText.observesDemand src dag dag)
  | "partial" | "opaque" =>
    let actual ← graph
    let arm ← graph
    liftM (blockedArm (kind == "opaque") src dag rows actual arm)
    negatives (EventText.observesDemand src dag dag) fun _ => do
      let _ ← reject h (EventText.observesSelection src dag actual)
  | "beta" | "resume" | "stalled" =>
    let actual ← graph
    let arm ← graph
    let result ← graph
    liftM (compareBeta src dag rows actual arm result)
    -- A blocked observer still gets the actual reached graph from Rust.
    -- Require that it expands independently of the failed observation.
    let reached ← if kind == "beta" then pure none else do
      let next ← graph
      let _ ← liftM (h.expandGraph next)
      guard (EventText.observesResume src dag actual arm result next == (kind == "resume"))
      pure (some next)
    negatives (EventText.observesDemand src dag dag) fun changed => do
      let wrong ← reject h (EventText.observesSelection src dag actual)
      let other ← reject h (EventText.observesBeta src dag arm)
      guard (!EventText.observesBeta src dag wrong result)
      if let some next := reached then
        let _ ← reject h (EventText.observesResume src dag actual arm result)
        guard (!EventText.observesResume src dag actual arm other next)
        guard (!EventText.observesResume src dag actual wrong result next)
        guard (!EventText.observesResume src dag changed arm result next)
  | _ => failure
  return n

private def run (input : String) : IO Unit := do
  let header :: blocks := input.trim.splitOn "\n\n"
    | throw (IO.userError "missing method comparisons")
  let mut groups := 0
  let mut remaining := blocks
  let mut checks := 0
  let mut blocked := 0
  while !remaining.isEmpty do
    let some (n,tail) := comparison.run remaining
      | throw (IO.userError s!"method comparison {remaining.head!} failed after {checks} alternatives")
    groups := groups + 1
    remaining := tail
    if n == 0 then blocked := blocked + 1
    else checks := checks + n
  unless checks > 0 && blocked > 0 && header == s!"{groups} {checks} {blocked}" do
    throw (IO.userError "method comparison counts disagree")
  IO.println s!"Checked {checks} case comparisons and {blocked} blocked calls"

def main : IO Unit := do
  run (← (← IO.getStdin).readToEnd)
