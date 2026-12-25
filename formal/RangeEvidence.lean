import RangeReplay
import DrawOpening

/- A terminal supplies its address, ordered choice requests and either
   an LF graph or a completed failure. No interval is supplied. Replay
   of the public tape is independent of every private address. -/
namespace No.WeightedTable.GraphEvidence
open RangeBound Exposure PathMass DyadicExposure FrontierCut SignedText

abbrev Trace (α : Type) := Window.Bits × List Request × Option α

def annotate (d : Application) (x : Trace String) : Option (Trace Proof) := do
  return (x.1,x.2.1,← terminal d x.2.2)

abbrev Callbacks := List (Callback Proof)

def events (cs : Callbacks) := normalize (frames cs)
def depth (cs : Callbacks) := precision (frames cs)

-- Only deliveries appear here. Suspension and retry leave the
-- persistent frontier unchanged. Replay derives its state from
-- the original delivered callbacks.
def terminalWatch (cs : Callbacks) := (frames cs).foldlM (fun w e => Watch.commit w e) Watch.root

def paid (s : Watch Store) (cs : Callbacks) :=
  s.persistent.live.isEmpty && (collect (fun _ => true) cs).any isOne

def withRange {α : Type} (d : Application) (traces : List (Trace String))
    (use : Evidence Proof → Option α) := do
  let ts ← traces.mapM (annotate d)
  let cs ← ts.mapM receive
  let s ← terminalWatch cs
  guard (paid s cs && matchesCensus d Proof.assignment (events cs))
  use (evidence d Proof.assignment (events cs))

def drawRange (d : Application) (traces : List (Trace String)) (t : BitTape.Tape) :=
  withRange d traces (·.draw t)

variable {d : Application} {traces : List (Trace String)} {ts : List (Trace Proof)}
    {cs : Callbacks} {s : Watch Store} {t u : BitTape.Tape} {p : Proof} {k : AnswerShuffle.Key}

theorem stored (cs : Callbacks) : ∃ s, terminalWatch cs = some s ∧ s.Stored (frames cs) := by
  have commits (ys : List (Observation Proof)) {s : Watch Store} {xs : List (Observation Proof)}
      (state : s.Stored xs) :
      ∃ r, ys.foldlM (fun w e => Watch.commit w e) s = some r ∧ r.Stored (xs ++ ys) := by
    induction ys generalizing xs s with
    | nil => exact ⟨s,rfl,by simpa⟩
    | cons y ys ih =>
      obtain ⟨next,step,valid⟩ := state.commit y
      obtain ⟨r,run,done⟩ := ih valid
      exact ⟨r,by rw [List.foldlM_cons,step]; exact run,by simpa using done⟩
  exact commits (frames cs) Watch.begin

-- Replay keeps the supplied order, including failures and repeated
-- successes. No sorting or deduplication participates in this lookup.
theorem arrival (decoded : traces.mapM (annotate d) = some ts)
    (got : ts.mapM receive = some cs) :
    cs.length = traces.length ∧ ∀ (i : Nat) c, cs[i]? = some c →
      ∃ bits requests cursor,
        traces[i]? = some (bits,requests,c.answer.map Proof.text) ∧
        replay bits requests = some cursor ∧ c = cursor.receipt c.answer ∧
        terminal d (c.answer.map Proof.text) = some c.answer := by
  induction traces generalizing ts cs with
  | nil =>
    cases decoded
    cases got
    simp
  | cons arg rest ih =>
    rw [List.mapM_cons] at decoded
    obtain ⟨⟨bits,requests,answer⟩,one,later⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨tail,more,eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    obtain ⟨decodedAnswer,checked,made⟩ := Option.bind_eq_some_iff.mp one
    cases made
    rw [List.mapM_cons] at got
    obtain ⟨c,ok,restDone⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨cursor,run,receipt⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨after,done,result⟩ := Option.bind_eq_some_iff.mp restDone
    cases result
    cases receipt
    obtain ⟨len,atIndex⟩ := ih more done
    refine ⟨by simp [len],?_⟩
    intro i c hit
    cases i with
    | succ i => exact atIndex i c hit
    | zero =>
      cases hit
      have back : answer.map Proof.text = arg.2.2 := by
        cases raw : arg.2.2 <;> simp [terminal,raw,Option.bind_eq_some_iff] at checked
        · subst answer; rfl
        · obtain ⟨_,_,_,rfl⟩ := checked
          rfl
      exact ⟨arg.1,arg.2.1,cursor,by simp [Cursor.receipt,back],run,rfl,
        by simpa only [Cursor.receipt,back] using checked⟩

-- The frontier and the carry loop replace the separate endpoint sort.
-- The comparison with the original source rows is still required.
theorem complete_range (got : ts.mapM receive = some cs) (state : s.Stored (frames cs)) :
    (paid s cs && matchesCensus d Proof.assignment (events cs)) =
      complete d Proof.assignment (depth cs) (events cs) := by
  have released := RangeBound.published (d:=d) (row:=Proof.assignment)
    (t:=table d Proof.assignment (events cs)) got state
  rw [DyadicExposure.release,WeightedTable.released] at released
  simp only [events,and_true] at released
  rw [Bool.eq_iff_iff,Bool.and_eq_true,matchesCensus_iff]
  exact released.symm

def AtTrace (traces : List (Trace String)) (depth index : Nat) (e : Path Proof) :=
  ∃ bits requests cursor,
    traces[index]? = some (bits,requests,e.answer.map Proof.text) ∧
    replay bits requests = some cursor ∧ cursor.Valid bits ∧
    aligned depth (cursor.receipt e.answer).observation = e

-- The longest reconstructed endpoint sets the common scale. All
-- paths retain their original position, including terminal failures.
theorem ordered (decoded : traces.mapM (annotate d) = some ts)
    (got : ts.mapM receive = some cs) :
    (events cs).length = traces.length ∧
      ∀ (i : Nat) e, (events cs)[i]? = some e →
        AtTrace traces (depth cs) i e ∧ terminal d (e.answer.map Proof.text) = some e.answer := by
  obtain ⟨len,locate⟩ := arrival decoded got
  refine ⟨by simp [events,normalize,frames,len],?_⟩
  intro i e hit
  simp only [events,normalize,frames,List.getElem?_map] at hit
  obtain ⟨obs,first,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨c,atC,rfl⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨bits,ops,cursor,found,played,eq,valid⟩ := locate i c atC
  exact ⟨⟨bits,ops,cursor,found,played,replayed played,
    congrArg (fun z => aligned (depth cs) (Callback.observation z)) eq.symm⟩,valid⟩

-- Replaying one supplied terminal stream gives exactly the graph
-- draw with its derived intervals. No interval geometry is trusted.
theorem draw_eq (decoded : traces.mapM (annotate d) = some ts)
    (got : ts.mapM receive = some cs) (t : BitTape.Tape) :
    drawRange d traces t =
      draw d (depth cs) ((events cs).map forget) t := by
  obtain ⟨s,built,ok⟩ := stored cs
  have back : read d ((events cs).map forget) = some (events cs) := by
    apply read_forget
    intro e mem
    obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
    exact ((ordered decoded got).2 i e here).2
  simp only [drawRange,withRange,decoded,got,built,draw,back,Option.bind_eq_bind,Option.bind_some,
    complete_range (d:=d) got ok]

-- A sequence of requests can be supplied in a different order from
-- the sorted key ranks. Select the first proof in actual callback
-- order and locate its precise original private address and suffix.
theorem selected_trace {source all} (parsed : Application.parse source all = some d)
    (hit : drawRange d traces t = some (k,p,u)) :
    ∃ ts cs s i e slot rank,
      traces.mapM (annotate d) = some ts ∧ ts.mapM receive = some cs ∧
      terminalWatch cs = some s ∧ paid s cs ∧
      (events cs)[i]? = some e ∧ AtTrace traces (depth cs) i e ∧
      (bucket d Proof.assignment (events cs) k).head? = some e ∧ e.answer = some p ∧
      (evidence d Proof.assignment (events cs)).classes[k]? = some slot ∧
      (evidence d Proof.assignment (events cs)).saved[slot]? = some p ∧
      BitTape.below (publicDeck d Proof.assignment (events cs)).keys.length t = some (rank,u) ∧
      (publicDeck d Proof.assignment (events cs)).key? rank = some k ∧
      (publicDeck d Proof.assignment (events cs)).witness k = some p.assignment ∧
      d.Realizes p.assignment.toArray ∧ k ++ (d.hidden p.assignment.toArray).toList = p.assignment := by
  simp [drawRange,withRange,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨ts,decoded,cs,got,s,built,⟨verified,matched⟩,drawn⟩ := hit
  obtain ⟨other,state,ready⟩ := stored cs
  obtain rfl := Option.some.inj (state.symm.trans built)
  have valid : complete d Proof.assignment (depth cs) (events cs) := by
    rw [← complete_range got ready,Bool.and_eq_true]
    exact ⟨verified,matched⟩
  obtain ⟨⟨rank,bits,site⟩,e,first,answer⟩ := (first_draw parsed valid).mp drawn
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp (bucket_iff.mp (List.mem_of_head? first)).1
  obtain ⟨slot,_,_,loc,saved,_,_,_,real,coords,witness,_⟩ := publication parsed valid drawn
  exact ⟨ts,cs,other,i,e,slot,rank,decoded,got,state,verified,pos,
    ((ordered decoded got).2 i e pos).1,first,answer,loc,saved,bits,site,witness,real,coords⟩

-- A byte-level opening belongs to the proof selected at that original
-- callback. Its private range address is distinct from the public tape.
theorem opened_trace {width source wire raw body claim} {problem : Problem}
    (src : SignedText.problem width source = some problem)
    (hit : drawRange problem.call traces t = some (k,p,u))
    (accepted : SignedOpening.link width source wire raw p.text = some (body,claim)) :
    ∃ i : Nat, ∃ bits requests cursor text full,
      traces[i]? = some (bits,requests,some p.text) ∧
      replay bits requests = some cursor ∧ cursor.Valid bits ∧
      k = p.visible.toList ∧ problem.call.hidden p.assignment.toArray = p.inputs ∧
      claim = certificate problem p.assignment.toArray ∧
      String.fromUTF8? raw = some text ∧
      SignedOpening.Association problem text body p.assignment.toArray ∧
      SignedGraph.graphValues width source p.text = some full ∧
      Boundary.record problem.ring text = some full ∧
      Accepted problem p.assignment.toArray full := by
  obtain ⟨ts,cs,_,i,e,_,_,decoded,got,_,_,_,⟨bits,ops,cursor,original,played,valid,_⟩,
    _,answer,_⟩ := selected_trace (problem_ok src).1 hit
  rw [draw_eq decoded got] at hit
  obtain ⟨key,hidden,out,_,_,text,full,read,association,checked⟩ := opened src hit accepted
  rw [answer,Option.map_some] at original
  exact ⟨i,bits,ops,cursor,text,full,original,played,valid,key,hidden,out,read,association,checked⟩

#print axioms ordered
#print axioms complete_range
#print axioms draw_eq
#print axioms selected_trace
#print axioms opened_trace
end No.WeightedTable.GraphEvidence
