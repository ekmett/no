import EvidenceDraw
import ProbeOpening
import SignedCertificate

/- The first proof for a drawn key has already chosen the private
   coordinates. Check the signed opening of this particular graph. -/
namespace No.WeightedTable.GraphEvidence
open SignedText Exposure BitTape
open AnswerShuffle (Key)

variable {q : Application} {depth next : Nat} {paths other : List (Path String)}
    {k : Key} {p : Proof} {t u : Tape}
    {width source wire : String} {d : Problem} {raw : ByteArray}
    {body : Encoding.Bytes} {claim : String}

-- Recover the actual graph read from the saved terminal, including
-- its ordered input rows. The key alone would lose these coordinates.
theorem draw_coordinates {all} (parsed : Application.parse source all = some q)
    (hit : draw q depth paths t = some (k,p,u)) :
    SignedGraph.coordinates q p.text = some (p.visible,p.inputs) := by
  obtain ⟨events,readAll,_,_,path,first,answer⟩ := (draw_iff parsed).mp hit
  exact (read_ok readAll).2 path (bucket_iff.mp (List.mem_of_head? first)).1 p answer

private theorem selected (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u)) :
    k = p.visible.toList ∧ d.call.shown p.assignment.toArray = p.visible ∧
    d.call.hidden p.assignment.toArray = p.inputs ∧
    ∃ g, SignedGraph.readGraph d.call p.text = some (g,p.visible) ∧ g.inputs = p.inputs := by
  have parsed := (problem_ok src).1
  have coords := draw_coordinates parsed hit
  obtain ⟨_,_,_,args,_⟩ := SignedGraph.coordinates_ok parsed coords
  have arity : d.call.arity = p.visible.size := by
    simpa [Application.arity] using args.size
  refine ⟨(draw_ok parsed hit).1,?_,?_,?_⟩
  · rw [Proof.assignment,Array.toArray_toList]
    simp [Application.shown,arity]
  · rw [Proof.assignment,Array.toArray_toList]
    simp [Application.hidden,arity]
  · simp [SignedGraph.coordinates,Option.bind_eq_some_iff,guard] at coords
    obtain ⟨g,_,read,_,eq,inputs⟩ := coords
    exact ⟨g,by rwa [←eq],inputs⟩

theorem graph_values (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u)) :
    SignedGraph.graphValues width source p.text = build d p.assignment.toArray := by
  obtain ⟨_,_,_,g,read,inputs⟩ := selected src hit
  rw [Proof.assignment,Array.toArray_toList]
  simp [SignedGraph.graphValues,src,read,inputs]

-- This criterion uses the same plan parser, byte reader and original
-- signed record checker as SignedOpening.link. The hidden suffix is
-- fixed even when a different preimage displays the same key.
theorem opening_iff (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u)) :
    SignedOpening.link width source wire raw p.text = some (body,claim) ↔
      TextRecord.decodePlan wire = some (SignedOpening.target d).plan ∧
      RecordLimbs.compactBytes wire raw = some body ∧
      ∃ text, String.fromUTF8? raw = some text ∧
        SignedText.link width source (Compare.render d.ring) text =
          some (d,p.assignment.toArray) ∧
        claim = certificate d p.assignment.toArray := by
  obtain ⟨_,shown,hidden,g,graph,inputs⟩ := selected src hit
  constructor
  · intro ok
    obtain ⟨e,text,a,_,parsed,plan,bytes,utf,recorded,_,_,_,_,_,out⟩ :=
      SignedOpening.linked ok
    obtain rfl := Option.some.inj (parsed.symm.trans src)
    simp [SignedOpening.link,parsed,plan,bytes,utf,SignedGraph.validate,recorded,
      SignedGraph.matchGraph,graph,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨eq,privateEq⟩,_⟩ := ok
    have same : a = p.assignment.toArray := by
      rw [← e.call.rejoin a,←eq,←privateEq,inputs,Proof.assignment,Array.toArray_toList]
    subst a
    exact ⟨plan,bytes,text,utf,recorded,out⟩
  · rintro ⟨plan,bytes,text,utf,recorded,rfl⟩
    simp [SignedOpening.link,src,plan,bytes,utf,SignedGraph.validate,recorded,
      SignedGraph.matchGraph,graph,shown,hidden,inputs,guard]

-- A successful opening checks the drawn tuple in the original ring
-- and in destination order. Each private input has both its literal
-- graph position and its source-level interpretation.
theorem opened (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u))
    (accepted : SignedOpening.link width source wire raw p.text = some (body,claim)) :
    k = p.visible.toList ∧ d.call.hidden p.assignment.toArray = p.inputs ∧
    claim = certificate d p.assignment.toArray ∧ within d p.assignment.toArray = true ∧
    (∃ g, SignedGraph.decode d.call p.text = some g ∧ SignedCertificate.Located d.call p.text g ∧
      g.inputs = p.inputs ∧ ∀ i x, p.inputs[i]? = some x →
        SignedCertificate.Origin d.call p.assignment.toArray i x) ∧
    ∃ text full, String.fromUTF8? raw = some text ∧
      SignedOpening.Association d text body p.assignment.toArray ∧
      SignedGraph.graphValues width source p.text = some full ∧
      Boundary.record d.ring text = some full ∧ Accepted d p.assignment.toArray full := by
  obtain ⟨plan,bytes,text,read,link,out⟩ := (opening_iff src hit).mp accepted
  obtain ⟨_,_,full,record,built⟩ := link_build_iff.mp link
  obtain ⟨original,a,utf,linked,assoc⟩ := SignedOpening.associated src plan bytes
  obtain rfl := Option.some.inj (utf.symm.trans read)
  obtain rfl := (Prod.mk.inj (Option.some.inj (linked.symm.trans link))).2
  obtain ⟨key,_,hidden,_⟩ := selected src hit
  obtain ⟨real,fit⟩ := (application_iff src _).mp (Option.isSome_iff_exists.mpr ⟨_,built⟩)
  obtain ⟨_,_,⟨g,decoded,_,inputs,_⟩,_⟩ := draw_ok (problem_ok src).1 hit
  refine ⟨key,hidden,out,within_iff.mpr fit,⟨g,decoded,SignedCertificate.located decoded,
    inputs,fun _ _ h => SignedCertificate.input_origin real (by rwa [hidden])⟩,
    original,full,utf,assoc,?_,record,build_ok built⟩
  rwa [graph_values src hit]

-- The complete census certifies the mathematical assignment. Its fit
-- at this width is checked separately, before issuing any bytes.
theorem issue_iff (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u))
    (chosen : SignedOpening.statement d = some wire) :
    (∃ bytes result, ProbeOpening.write d p.assignment.toArray = some (wire,bytes) ∧
      SignedOpening.link width source wire bytes p.text =
        some (result,certificate d p.assignment.toArray)) ↔
    within d p.assignment.toArray = true := by
  constructor
  · rintro ⟨_,_,_,accepted⟩
    exact (opened src hit accepted).2.2.2.1
  · intro fit
    have real := (draw_ok (problem_ok src).1 hit).2.1
    obtain ⟨full,built⟩ := Option.isSome_iff_exists.mp
      ((application_iff src _).mpr ⟨real,within_iff.mp fit⟩)
    obtain ⟨bytes,text,result,wrote,utf,checked,record,_⟩ := ProbeOpening.issue src chosen built
    exact ⟨bytes,result,wrote,(opening_iff src hit).mpr
      ⟨(SignedOpening.statement_iff.mp chosen).2,checked,text,utf,record,rfl⟩⟩

theorem too_wide (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u))
    (miss : within d p.assignment.toArray = false) (wire : String) (raw : ByteArray) :
    SignedOpening.link width source wire raw p.text = none := by
  cases accepted : SignedOpening.link width source wire raw p.text with
  | none => rfl
  | some pair =>
    obtain ⟨result,out⟩ := pair
    exact (Bool.false_ne_true (miss.symm.trans (opened src hit accepted).2.2.2.1)).elim

-- An independently filtered key can survive a failed opening. In
-- that case every fitting preimage has another private input tuple.
theorem alternative_iff {deck} (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u))
    (miss : within d p.assignment.toArray = false)
    (filtered : AnswerSupport.support d.call (within d) = some deck) :
    k ∈ deck.keys.filter deck.accepts ↔
      ∃ a full, build d a = some full ∧ (d.call.shown a).toList = k ∧
        d.call.hidden a ≠ p.inputs := by
  rw [support_iff filtered]
  constructor
  · rintro ⟨a,full,built,displayed⟩
    refine ⟨a,full,built,displayed,?_⟩
    intro same
    have shown := Array.toList_inj.mp (displayed.trans (selected src hit).1)
    have eq : a = p.assignment.toArray := by
      rw [←d.call.rejoin a,shown,same,Proof.assignment,Array.toArray_toList]
    subst a
    have fits := ((application_iff src _).mp (Option.isSome_iff_exists.mpr ⟨_,built⟩)).2
    exact Bool.false_ne_true (miss.symm.trans (within_iff.mpr fits))
  · rintro ⟨a,full,built,displayed,_⟩
    exact ⟨a,full,built,displayed⟩

-- The source census is independent of the selected bit width. Changing
-- the legal partition preserves the key and unused tape, while the new
-- graph must supply its own assignment to the arithmetic builder.
theorem redraw {events} (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u))
    (decoded : read d.call other = some events)
    (valid : complete d.call Proof.assignment next events) :
    ∃ b, draw d.call next other t = some (k,b,u) ∧ b.visible = p.visible ∧
      SignedGraph.graphValues width source b.text = build d b.assignment.toArray := by
  have parsed := (problem_ok src).1
  have first := hit
  simp [draw,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨xs,_,ok,picked⟩ := hit
  obtain ⟨b,chosen,_⟩ := rescheduled parsed ok valid picked
  have second : draw d.call next other t = some (k,b,u) := by
    simp [draw,decoded,guard,valid,chosen]
  exact ⟨b,second,Array.toList_inj.mp
    ((selected src second).1.symm.trans (selected src first).1),graph_values src second⟩

-- With the source and key fixed, the very same compact bytes can be
-- used for a second proof precisely when the ordered inputs coincide.
theorem reuse_iff {b : Proof} (src : problem width source = some d)
    (hit : draw d.call depth paths t = some (k,p,u))
    (second : draw d.call next other t = some (k,b,u))
    (ok : SignedOpening.link width source wire raw p.text = some (body,claim)) :
    (∃ result, SignedOpening.link width source wire raw b.text = some result) ↔
      b.inputs = p.inputs := by
  obtain ⟨plan,bytes,text,utf,record,out⟩ := (opening_iff src hit).mp ok
  constructor
  · rintro ⟨⟨payload,cert⟩,accepted⟩
    obtain ⟨_,_,nextText,read,otherRecord,_⟩ := (opening_iff src second).mp accepted
    obtain rfl := Option.some.inj (utf.symm.trans read)
    have same := (Prod.mk.inj (Option.some.inj (otherRecord.symm.trans record))).2
    rw [← (selected src second).2.2.1,← (selected src hit).2.2.1,same]
  · intro equal
    have same : b.visible = p.visible :=
      Array.toList_inj.mp ((selected src second).1.symm.trans (selected src hit).1)
    have rows : b.assignment = p.assignment := by simp [Proof.assignment,same,equal]
    exact ⟨(body,claim),(opening_iff src second).mpr
      ⟨plan,bytes,text,utf,by rw [rows,record],by rw [rows,out]⟩⟩

#print axioms opening_iff
#print axioms graph_values
#print axioms opened
#print axioms issue_iff
#print axioms too_wide
#print axioms alternative_iff
#print axioms redraw
#print axioms reuse_iff
end No.WeightedTable.GraphEvidence
