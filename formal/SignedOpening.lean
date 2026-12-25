import SignedGraph
import DestinationOrder

/- Opt-in destination ordering for a signed query. The source determines
   the plan and both maps. The actual statement must decode to that plan.
   The byte string paired with the certificate is the ordered integer
   body. Commitment and proof verification remain separate obligations. -/
namespace No.SignedOpening
open SignedText

def target (d : Problem) := DestinationOrder.order d.ring

-- A legal in-memory order can still exceed the wire format's byte bound.
def statement (d : Problem) : Option String := do
  let q := (target d).plan
  let wire := Compare.render q
  guard (TextRecord.decodePlan wire = some q)
  return wire

theorem statement_iff {d wire} :
    statement d = some wire ↔ wire = Compare.render (target d).plan ∧
      TextRecord.decodePlan wire = some (target d).plan := by
  simp [statement,guard,Option.bind_eq_some_iff]
  grind

-- Apply the inverse to a checked original assignment to produce the
-- candidate's full variable vector. Literals occupy no record fields.
def produce (d : Problem) (full : List Nat) := do
  let wire ← statement d
  let xs ← Record.prepare d.ring full
  guard (Record.check d.ring full)
  let t := target d
  return (wire,DestinationOrder.unorder t.plan t.inverse xs)

theorem produced {d full wire moved} (ok : produce d full = some (wire,moved)) :
    let q := (target d).plan
    statement d = some wire ∧ TextRecord.decodePlan wire = some q ∧
    ∃ xs, Record.prepare d.ring full = some xs ∧ Record.check d.ring full = true ∧
      Boundary.reconstruct q (Boundary.pack d.ring xs) = some moved ∧
      Record.check q moved = true := by
  simp [produce,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,src,xs,ready,valid,rfl,rfl⟩ := ok
  have accepted : Relabel.accepted d.ring (Boundary.pack d.ring xs) xs :=
    ⟨full,Boundary.roundtrip ready valid,ready,valid⟩
  have maps := DestinationOrder.correct d.ring
  exact ⟨src,(statement_iff.mp src).2,xs,ready,valid,
    DestinationOrder.restore maps.2.2 maps.2.1 accepted⟩

-- A source association records the actual moved words and the readback
-- in the original declaration order. Both use the same compact numbers.
def Association (d : Problem) (text : String) (body : Encoding.Bytes) (a : Array Int) :=
  let t := target d
  ∃ data ys, Boundary.compactFields text = some (data.map toString) ∧
    (data.map toString).mapM TextRecord.number = some data ∧
    ExactSweep.replayExact t.plan (ExactAllocation.allocate t.plan) data = some ys ∧
    body = Encoding.cells (t.plan.width/16) ys ∧
    ExactSweep.replayExact d.ring (ExactAllocation.allocate d.ring) data =
      some (DestinationOrder.restoreCells d.ring t.forward ys) ∧
    let full := DestinationOrder.unorder d.ring t.forward ys
    Boundary.record d.ring text = some full ∧ Boundary.reconstruct d.ring data = some full ∧
    SignedText.build d a = some full ∧
      SignedText.recover d full = some a ∧ Statement d.query a ∧ d.call.Realizes a

theorem associated {width source d wire raw body}
    (src : problem width source = some d)
    (plan : TextRecord.decodePlan wire = some (target d).plan)
    (opened : RecordLimbs.compactBytes wire raw = some body) :
    ∃ text a, String.fromUTF8? raw = some text ∧
      SignedText.link width source (Compare.render d.ring) text = some (d,a) ∧
      Association d text body a := by
  obtain ⟨q,text,full,ys,decoded,read,frame,record,ready,checked,rfl⟩ :=
    RecordLimbs.compactBytes_iff.mp opened
  obtain rfl := Option.some.inj (decoded.symm.trans plan)
  obtain ⟨tokens,fields⟩ := Option.isSome_iff_exists.mp frame
  simp [Boundary.record,fields,guard,Option.bind_eq_some_iff] at record
  obtain ⟨data,nums,rfl,built⟩ := record
  let t := target d
  have accepted : Relabel.accepted t.plan data ys := ⟨full,built,ready,checked⟩
  have moved := (ExactSweep.replay_iff (ExactAllocation.checked plan)).mpr accepted
  obtain ⟨reconstructed,a,answer,old,claim⟩ := DestinationOrder.source (d:=d) accepted
  have original := problem_ok src
  have originalRecord : Boundary.record d.ring text =
      some (DestinationOrder.unorder d.ring t.forward ys) := by
    simp only [Boundary.record,fields,nums,Option.bind_eq_bind,Option.bind_some]
    simpa [guard] using reconstructed
  have linked := SignedText.link_build_iff.mpr ⟨src,original.2.2,_,originalRecord,old⟩
  have replay : ExactSweep.replayExact d.ring (ExactAllocation.allocate d.ring) data =
      some (DestinationOrder.restoreCells d.ring t.forward ys) := by
    unfold target at moved
    rw [← DestinationOrder.replay original.2.2,moved]; rfl
  have realized := (Application.realizes_iff original.1).mp
    (d.source ▸ claim : Statement d.call.query a)
  exact ⟨text,a,read,linked,data,ys,fields,nums,moved,rfl,replay,
    originalRecord,reconstructed,old,answer,claim,realized⟩

-- Keep the usual signed graph checker bound to its original plan. Only
-- the compact words cross the renaming. The first component returned
-- below belongs to the exact statement supplied by the caller.
def link (width source wire : String) (raw : ByteArray) (graph : String) :
    Option (Encoding.Bytes × String) := do
  let d ← problem width source
  guard (TextRecord.decodePlan wire = some (target d).plan)
  let body ← RecordLimbs.compactBytes wire raw
  let text ← String.fromUTF8? raw
  let out ← SignedGraph.validate width source (Compare.render d.ring) text graph
  return (body,out)

theorem linked {width source wire raw graph body claim}
    (ok : link width source wire raw graph = some (body,claim)) :
    ∃ d text a g, problem width source = some d ∧
      TextRecord.decodePlan wire = some (target d).plan ∧
      RecordLimbs.compactBytes wire raw = some body ∧ String.fromUTF8? raw = some text ∧
      SignedText.link width source (Compare.render d.ring) text = some (d,a) ∧
      Association d text body a ∧ SignedGraph.decode d.call graph = some g ∧
      SignedGraph.Applied g.symbols g.family d.call.family.sorts.toList.reverse
        g.goal (d.call.shown a) ∧
      g.inputs = d.call.hidden a ∧ g.means d.call (d.call.shown a) ∧
      claim = certificate d a := by
  simp [link,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,src,plan,_,bytes,text,read,proof,rfl⟩ := ok
  obtain ⟨input,a,frame,binding,trace⟩ := associated src plan bytes
  obtain rfl := Option.some.inj (frame.symm.trans read)
  obtain ⟨d',a',g,fromGraph,decoded,_,_,applied,inputs,_,meaning,out⟩ := SignedGraph.linked proof
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (fromGraph.symm.trans binding))
  exact ⟨_,_,_,_,src,plan,bytes,read,binding,trace,decoded,applied,inputs,meaning,out⟩

-- A different final newline can spell the same compact payload. What
-- identifies an answer is the pair of displayed and hidden coordinates.
theorem coordinates {d text next body more a b}
    (first : Association d text body a) (second : Association d next more b) :
    Boundary.compactFields text = Boundary.compactFields next ↔
      d.call.shown a = d.call.shown b ∧ d.call.hidden a = d.call.hidden b := by
  obtain ⟨data,_,left,nums,_,_,_,_,built,answer,_⟩ := first
  obtain ⟨other,_,right,digits,_,_,_,_,copied,again,_⟩ := second
  rw [left,right,Option.some.injEq,← SignedText.payload_iff (build_ok answer) (build_ok again) built copied]
  constructor
  · intro same
    rw [same,digits] at nums
    exact (Option.some.inj nums).symm
  · exact congrArg _

-- The ordinary query checker can accept both graphs when a displayed
-- tuple has multiple completions. One compact opening fixes the inputs.
theorem wrong_hidden {width source wire raw text d a graph g}
    (src : problem width source = some d)
    (read : String.fromUTF8? raw = some text)
    (recorded : SignedText.link width source (Compare.render d.ring) text = some (d,a))
    (decoded : SignedGraph.decode d.call graph = some g)
    (miss : g.inputs ≠ d.call.hidden a) : link width source wire raw graph = none := by
  cases hit : link width source wire raw graph with
  | none => rfl
  | some out =>
    obtain ⟨body,claim⟩ := out
    obtain ⟨d',text',a',g',src',_,_,read',recorded',_,decoded',_,matchInputs,_⟩ := linked hit
    obtain rfl := Option.some.inj (src'.symm.trans src)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    obtain rfl := (Prod.mk.inj (Option.some.inj (recorded'.symm.trans recorded))).2
    obtain rfl := Option.some.inj (decoded'.symm.trans decoded)
    exact (miss matchInputs).elim

theorem wrong_plan {width source wire d} (src : problem width source = some d)
    (miss : TextRecord.decodePlan wire ≠ some (target d).plan) (raw graph) :
    link width source wire raw graph = none := by
  simp [link,src,guard,miss]

#print axioms coordinates
#print axioms wrong_hidden
#print axioms wrong_plan
#print axioms statement_iff
#print axioms produced
#print axioms associated
#print axioms linked
end No.SignedOpening
