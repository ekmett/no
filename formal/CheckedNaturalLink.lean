import SignedGraph
import SourceText

/- A natural AIR opening and an LF derivation meet at the same source
   tuple. Only the graph comparison is shared with signed plans. -/
namespace No.CheckedNaturalLink
open No.Record No.TextRecord

def integers (xs : List Nat) := (xs.map Int.ofNat).toArray

-- The original plan fixes the positions of the natural inputs. The
-- comparison compiler appends a uniquely determined scratch suffix.
def recover (source original expanded record : String) :
    Option (SourceText.Problem × List Nat × List Nat) := do
  let p ← decodePlan expanded
  let full ← Boundary.record p record
  let d ← SourceText.problemWith source original full
  guard (0 < d.plan.width ∧ p = Compare.compile d.plan ∧ check p full)
  let (shown,hidden) ← SourceText.readback d (full.take (d.plan.slots.count none))
  return (d,shown,hidden)

def Opening (source original expanded record : String)
    (d : SourceText.Problem) (shown hidden : List Nat) : Prop :=
  let orig := d.inputs.take (d.plan.slots.count none)
  SourceText.problemWith source original d.inputs = some d ∧
    decodePlan expanded = some (Compare.compile d.plan) ∧
    Boundary.record (Compare.compile d.plan) record = some d.inputs ∧
    check (Compare.compile d.plan) d.inputs = true ∧
    Compare.expand d.plan orig = some d.inputs ∧
    Source.certified d.query d.plan d.formula = true ∧ check d.plan orig = true ∧
    (∃ cells, prepare d.plan orig = some cells ∧ Source.answer d.query cells = shown ∧
      d.hidden.map (values cells) = hidden) ∧
    ∀ v R, Index.holds v R (values shown) d.query.body

theorem recover_ok {source original expanded record d shown hidden}
    (ok : recover source original expanded record = some (d,shown,hidden)) :
    Opening source original expanded record d shown hidden := by
  simp [recover,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨p,plan,full,read,d,src,⟨pos,rfl,valid⟩,_,_,hit,rfl,rfl,rfl⟩ := ok
  rw [← SourceText.problemWith_inputs src] at read valid hit src
  obtain ⟨certified,accepted,⟨xs,prep,pub,priv⟩,truth⟩ := SourceText.readback_ok hit
  refine ⟨src,plan,read,valid,?_,certified,accepted,⟨xs,prep,pub,priv⟩,truth⟩
  apply Compare.expand_iff.mpr
  let n := d.plan.slots.count none
  have suffix := (Compare.compile_iff prep pos (d.inputs.drop n)).mp
    (by simpa [n] using valid)
  exact ⟨xs,prep,pos,accepted,by rw [← suffix.2]; exact (List.take_append_drop n _).symm⟩

-- Read the exact graph tuple. Converting negative input literals to
-- naturals is not injective, so both parts must round-trip separately.
def fields (graph source : String) : Option (String × List Nat × List Nat) := do
  let q ← SignedText.Application.parse source
  let (g,display) ← SignedGraph.readGraph q graph
  let shown := display.toList.map Int.toNat
  let hidden := g.inputs.toList.map Int.toNat
  guard (q.family.sorts.all id ∧ q.arity = shown.length)
  guard (integers shown = display ∧ integers hidden = g.inputs)
  guard (SignedText.Statement q.query (display ++ g.inputs))
  return (q.family.name,shown,hidden)

theorem fields_ok {graph source name shown hidden}
    (ok : fields graph source = some (name,shown,hidden)) :
    ∃ q g, SignedText.Application.parse source = some q ∧ q.family.name = name ∧
      q.family.sorts.all id = true ∧ q.Realizes (integers shown ++ integers hidden) ∧
      SignedGraph.decode q graph = some g ∧
      SignedGraph.Applied g.symbols g.family q.family.sorts.toList.reverse g.goal (integers shown) ∧
      g.inputs = integers hidden ∧ g.means q (integers shown) := by
  simp [fields,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨q,read,g,display,decoded,⟨nats,arity⟩,⟨pub,priv⟩,stmt,rfl,rfl,rfl⟩ := ok
  have real := (SignedText.Application.realizes_iff read).mp stmt
  have matched : SignedGraph.matchGraph q (display ++ g.inputs) graph = some g := by
    simp [SignedGraph.matchGraph,decoded,guard,SignedText.Application.shown,
      SignedText.Application.hidden,arity]
  obtain ⟨decode,args,_,_,truth⟩ := SignedGraph.matchGraph_ok real matched
  refine ⟨q,g,read,rfl,by simpa using nats,?_,decode,?_,priv.symm,?_⟩
  · rwa [pub,priv]
  · simpa [SignedText.Application.shown,arity,pub] using args
  · simpa [SignedText.Application.shown,arity,pub] using truth

def link (graph source original expanded record : String) : Option String := do
  let (d,shown,hidden) ← recover source original expanded record
  guard (fields graph source = some (d.name,shown,hidden))
  return SourceText.render d.name shown hidden

theorem linked {graph source original expanded record claim}
    (ok : link graph source original expanded record = some claim) :
    ∃ d shown hidden q g, recover source original expanded record = some (d,shown,hidden) ∧
      Opening source original expanded record d shown hidden ∧
      SignedText.Application.parse source = some q ∧ q.family.name = d.name ∧
      q.family.sorts.all id = true ∧ q.Realizes (integers shown ++ integers hidden) ∧
      SignedGraph.decode q graph = some g ∧
      SignedGraph.Applied g.symbols g.family q.family.sorts.toList.reverse g.goal (integers shown) ∧
      g.inputs = integers hidden ∧ g.means q (integers shown) ∧
      claim = SourceText.render d.name shown hidden := by
  simp [link,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,shown,hidden,opened,same,rfl⟩ := ok
  obtain ⟨q,g,read,name,nats,real,decode,args,inputs,truth⟩ := fields_ok same
  exact ⟨d,shown,hidden,q,g,opened,recover_ok opened,read,name,nats,real,decode,
    args,inputs,truth,rfl⟩

def graphValues (source original graph : String) : Option (List Nat) := do
  let (name,shown,hidden) ← fields graph source
  let d ← SourceText.problemWith source original []
  guard (d.name = name)
  SourceText.reconstruct d shown hidden

-- Supplying a graph as an answer and reopening the resulting record
-- uses the very same graph, including any original private operands.
theorem graphValues_ok {source original graph row}
    (ok : graphValues source original graph = some row) :
    ∃ d shown hidden, SourceText.problemWith source original [] = some d ∧
      fields graph source = some (d.name,shown,hidden) ∧
      SourceText.readback d row = some (shown,hidden) ∧
      check d.plan row = true ∧
      ∀ expanded record full, decodePlan expanded = some (Compare.compile d.plan) →
        Compare.expand d.plan row = some full →
        Boundary.record (Compare.compile d.plan) record = some full →
        link graph source original expanded record = some (SourceText.render d.name shown hidden) := by
  simp [graphValues,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,shown,hidden,decoded,d,read,rfl,built⟩ := ok
  have actual := SourceText.reconstructed built
  refine ⟨d,shown,hidden,read,decoded,actual,(SourceText.readback_ok actual).2.1,?_⟩
  intro expanded record full plan extension opened
  obtain ⟨xs,prep,pos,valid,rfl⟩ := Compare.expand_iff.mp extension
  let scratch := Compare.witness (values xs) d.plan.gates
  have checked := (Compare.compile_iff prep pos scratch).mpr ⟨valid,rfl⟩
  have count := Compare.count (Record.prepare_iff.mp prep).1
  have frame := SourceText.problemWith_replace read (row ++ scratch)
  have same : SourceText.readback {d with inputs := row ++ scratch} row = some (shown,hidden) := actual
  change link graph source original expanded record = _
  simp [link,recover,plan,opened,frame,pos,checked,guard,← count,same,decoded,scratch]

-- A competing graph with the same displayed tuple cannot substitute
-- a different ordered list of inputs at this opening.
theorem fixed_inputs {graph other source original expanded record claim next}
    (first : link graph source original expanded record = some claim)
    (second : link other source original expanded record = some next) :
    claim = next ∧ ∃ q g h, SignedText.Application.parse source = some q ∧
      SignedGraph.decode q graph = some g ∧ SignedGraph.decode q other = some h ∧
      g.inputs = h.inputs := by
  obtain ⟨_,_,_,q,g,a,_,read,_,_,_,ga,_,ia,_,rfl⟩ := linked first
  obtain ⟨_,_,_,_,h,b,_,again,_,_,_,gb,_,ib,_,rfl⟩ := linked second
  obtain rfl := Option.some.inj (read.symm.trans again)
  rw [a,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at b
  obtain ⟨rfl,rfl,rfl⟩ := b
  exact ⟨rfl,q,g,h,read,ga,gb,ia.trans ib.symm⟩

#print axioms fields_ok
#print axioms graphValues_ok
#print axioms fixed_inputs
#print axioms recover_ok
#print axioms linked
end No.CheckedNaturalLink
