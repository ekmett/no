import MethodSelection

/- A batch contains the original source, both graphs produced by Rust,
   the original event rows and a second well-formed candidate graph.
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
-- argument. The first two have substitution proofs. A type argument
-- remains pending, in its original lexical position.
private def armCall : Raw :=
  .app (.app (.proj true (.pair (.lam (.lam (.var 1))) .nat)) (.var 1)) (.var 0)
#guard decide (EventText.replayFields (some ⟨[.typeVar,.index],[]⟩) armCall =
  .app (.lam (.var 2)) (.var 0))
#guard decide (EventText.replayFields (some ⟨[.index,.index],[]⟩) armCall = .var 1)
#guard decide (EventText.replayFields (some ⟨[.index,.proof],[.object]⟩) armCall = .var 1)
#guard decide (EventText.replayFields (some ⟨[.index,.typeVar],[]⟩) armCall =
  EventText.selectMethod armCall)

-- Under otherwise identical roles, a bound natural type cannot be
-- treated as an object. An identity lambda is an object, while an
-- erased motive can refer to a surrounding type variable.
#guard decide (EventText.replayFields (some ⟨[.index,.proof],[.nat]⟩) armCall =
  EventText.selectMethod armCall)
#guard EventText.MixedReduct.eligible ⟨[],[]⟩ (.lam (.var 0))
#guard !EventText.MixedReduct.eligible ⟨[.typeVar],[]⟩ (.lam (.var 1))
#guard !EventText.MixedReduct.eligible ⟨[.motive],[]⟩ (.lam (.app (.var 1) (.var 0)))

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

end

private def checkRows (source dag rows : String) : Option Unit := do
  let plan ← EventProof.planText dag source
  let record ← EventProof.valuesText rows dag source
  guard (EventProof.linkText dag source plan record)

private def compareMethod (observes : String → String → String → Bool)
    (source dag rows actual other : String) : Option Unit := do
  checkRows source dag rows
  guard (observes source dag actual)
  let _ ← EventText.readGraph (← EventText.header source) other
  guard (!observes source dag other)

-- The comparison also supplies the premises of the preservation theorem.
example {source dag rows actual other}
    (ok : compareMethod EventText.observes source dag rows actual other = some ()) :
    ∃ h g j r rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ EventText.readGraph h actual = some r ∧
      r.expand 256 r.root = some rhs ∧ EventText.TypedReduct g j rhs := by
  simp [compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,src,graph,built,_,_,output,exp,_,_,typed⟩ :=
    EventText.observed_reduct link seen
  exact ⟨_,_,_,_,_,src,graph,built,output,exp,typed⟩

-- Even a projected inline handler beneath lambdas can lose its
-- expected type. No event rows from the evaluator's result are needed.
example {source dag rows actual other}
    (ok : compareMethod EventText.observesUnder source dag rows actual other = some ()) :
    ∃ h g j r d rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ EventText.readGraph h actual = some r ∧
      r.expand 256 r.root = some rhs ∧ EventText.CaseUnder h g d rhs ∧
      EventText.TypedReduct g j rhs := by
  simp [compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen,_⟩ := ok
  exact EventText.observed_under link seen

private def compareDemand (source dag rows reached actual other : String) : Option Unit :=
  compareMethod (fun s g => EventText.observesDemand s g reached) source dag rows actual other

example {source dag rows reached actual other}
    (ok : compareDemand source dag rows reached actual other = some ()) :
    ∃ h g j q r p mid rhs, EventText.header source = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧
      EventText.readGraph h reached = some q ∧ q.expand 256 q.root = some mid ∧
      EventText.readGraph h actual = some r ∧ r.expand 256 r.root = some rhs ∧
      EventText.Demanded h g p mid rhs ∧ EventText.TypedReduct g j mid ∧
      EventText.TypedReduct g j rhs := by
  simp [compareDemand,compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_,_,_,link⟩,seen,_⟩ := ok
  exact EventText.observed_demand link seen

-- Both alternatives are readable. Changing the reached call alone
-- must fail even when the final result is the one Rust observed.
private def compareSelection (src dag rows actual other reached wrong : String) : Option Unit := do
  compareDemand src dag rows reached actual other
  let _ ← EventText.readGraph (← EventText.header src) wrong
  guard (!EventText.observesDemand src dag wrong actual)

private def compareUnder (source dag rows actual other output : String) : Option Unit := do
  compareMethod EventText.observesUnder source dag rows actual other
  checkRows source actual output

example {source dag rows actual other output}
    (ok : compareUnder source dag rows actual other output = some ()) :
    ∃ h g j r k d rhs, EventText.header source = some h ∧
      EventText.readGraph h dag = some g ∧ EventProof.interpret h dag = some j ∧ j.valid ∧
      EventText.readGraph h actual = some r ∧ EventProof.interpret h actual = some k ∧ k.valid ∧
      r.expand 256 r.root = some rhs ∧ EventText.CaseUnder h g d rhs ∧
      EventText.TypedReduct g j rhs ∧ Usage.run k.flow = Usage.run j.flow := by
  simp [compareUnder,compareMethod,checkRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨_,_,_,_,link⟩,seen,_⟩,_,_,_,_,checked⟩ := ok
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
private def compareArm (src dag rows actual other arm wrong : String) : Option Unit := do
  compareDemand src dag rows dag actual other
  let _ ← (← EventText.header src).expandGraph wrong
  guard (EventText.observesSelection src dag actual arm)
  guard (!EventText.observesSelection src dag actual wrong)

private def compareBeta (src dag rows actual other arm wrong result alternate : String) :
    Option Unit := do
  compareArm src dag rows actual other arm wrong
  let _ ← (← EventText.header src).expandGraph alternate
  guard (EventText.observesBeta src dag arm result)
  guard (!EventText.observesBeta src dag arm alternate)
  guard (!EventText.observesBeta src dag wrong result)

example {src dag rows actual other arm wrong result alternate}
    (ok : compareBeta src dag rows actual other arm wrong result alternate = some ()) :
    ∃ h g j op mid method x y, EventText.header src = some h ∧ EventText.readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ h.expandGraph arm = some x ∧
      h.expandGraph result = some y ∧ EventText.TypedReduct g j x ∧ EventText.BetaReduct h g j op mid method x y := by
  simp [compareBeta,compareArm,compareDemand,compareMethod,checkRows,guard,
    Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨⟨_,_,_,_,link⟩,_⟩,_,_,_,selected,_⟩,_,_,_,beta,_⟩ := ok
  obtain ⟨h,g,j,op,mid,method,x,y,src,graph,built,valid,_,read,done,_,_,_,_,_,typed,reduced⟩ :=
    EventText.observed_beta link selected beta
  exact ⟨h,g,j,op,mid,method,x,y,src,graph,built,valid,read,done,typed,reduced⟩

private def blockedArm (opaqueArg : Bool) (src dag rows actual other arm wrong : String) : Option Unit := do
  compareArm src dag rows actual other arm wrong
  let h ← EventText.header src
  let g ← EventText.readGraph h dag
  let scope ← EventText.fieldLayout h g
  let selected := g.demandStep h EventText.selectMethod
  guard (selected = g.demandStep h (EventText.replayFields scope))
  guard (opaqueArg = decide (selected ≠ g.demandStep h (EventText.replayFields none)))

private def neutral (src dag rows actual other : String) : Option Unit := do
  compareDemand src dag rows dag actual other
  let h ← EventText.header src
  let g ← EventText.readGraph h dag
  guard (g.demandStep h EventText.selectMethod = g.demandStep h)

private def compare : List String → Nat → Nat → IO Unit
  | [],i,n => IO.println s!"Checked {i} case comparisons and {n} blocked calls"
  | src :: dag :: rows :: "blocked" :: tail,i,n => do
    if (blocked src (dag ++ "\n") (rows ++ "\n")).isNone then
      throw (IO.userError s!"expected no case step in control {n}")
    compare tail i (n+1)
  | src :: dag :: rows :: actual :: other :: "reached" :: reached :: wrong :: tail,i,n => do
    let check := compareSelection src (dag ++ "\n") (rows ++ "\n") (actual ++ "\n")
      (other ++ "\n") (reached ++ "\n") (wrong ++ "\n")
    if check.isNone then throw (IO.userError s!"case observation disagreed in batch {i}")
    compare tail (i+1) n
  | src :: dag :: rows :: actual :: other :: kind@"partial" :: arm :: wrong :: tail,i,n
  | src :: dag :: rows :: actual :: other :: kind@"opaque" :: arm :: wrong :: tail,i,n => do
    if (blockedArm (kind == "opaque") src (dag ++ "\n") (rows ++ "\n") (actual ++ "\n") (other ++ "\n")
        (arm ++ "\n") (wrong ++ "\n")).isNone then
      throw (IO.userError s!"blocked handler disagreed in batch {i}")
    compare tail (i+1) n
  | src :: dag :: rows :: actual :: other :: "beta" :: arm :: wrong :: result :: alt :: tail,i,n => do
    if (compareBeta src (dag ++ "\n") (rows ++ "\n") (actual ++ "\n") (other ++ "\n")
        (arm ++ "\n") (wrong ++ "\n") (result ++ "\n") (alt ++ "\n")).isNone then
      throw (IO.userError s!"handler substitution disagreed in batch {i}")
    compare tail (i+1) n
  | src :: dag :: rows :: actual :: other :: output :: tail,i,n => do
    let dag := dag ++ "\n"
    let rows := rows ++ "\n"
    let actual := actual ++ "\n"
    let other := other ++ "\n"
    let comparison := if output = "root" then
        compareMethod EventText.observes src dag rows actual other
      else if output = "under" then
        compareMethod EventText.observesUnder src dag rows actual other
      else if output = "neutral" then
        neutral src dag rows actual other
      else if output = "demand" then
        compareDemand src dag rows dag actual other
      else compareUnder src dag rows actual other (output ++ "\n")
    if comparison.isNone then
      throw (IO.userError s!"case reduction disagreed in batch {i}")
    compare tail (i+1) n
  | _,_,_ => throw (IO.userError "incomplete case comparison")

def main : IO Unit := do
  compare ((← (← IO.getStdin).readToEnd).trim.splitOn "\n\n") 0 0
