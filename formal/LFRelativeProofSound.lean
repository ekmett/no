import LFRelativeSearchSound
import LFRelativeProof
import LFRelativeReadbackSound
import LFRelativeRouteSound

/- A record may be well typed even when its caller cannot be displayed.
   Rejection at the display step does not reject the assignment. -/
namespace No.LFRelativeProof
set_option autoImplicit false
open LFRelativeRoute (select linkFile)
open LFRelativeSearch (lookup lookup_iff Target available)
open LFProducer

variable {source path output record : String} {t : Target source path}

theorem prepared {showRecord : String → Except Failure String}
    (ok : prepare path source = .ok showRecord) :
    fromRecord path source record = showRecord record := by
  rw [fromRecord,ok]
  rfl

private theorem read_at (selected : select path source = some t.selection) :
    fromRecord path source record =
      match Boundary.record t.tape record with
      | some words =>
        if Record.check t.tape words then showWords t words else .error .invalid
      | none => .error .invalid := by
  rw [fromRecord,prepare,lookup_iff.mpr selected,prepareAt]
  cases parsed : Boundary.record t.tape record
  · simp [bind,Except.bind,parsed]; rfl
  · rename_i words
    cases checked : Record.check t.tape words <;>
      simp [bind,Except.bind,parsed,checked] <;> rfl

theorem record_iff (selected : select path source = some t.selection) :
    fromRecord path source record = .ok output ↔
      ∃ words, Boundary.record t.tape record = some words ∧ t.render words = some output := by
  rw [read_at selected]
  cases Boundary.record t.tape record with
  | none => simp
  | some words =>
    cases h : Record.check t.tape words <;>
      cases d : t.display words <;> simp [showWords,Target.render,h,d]

theorem invalid_iff (selected : select path source = some t.selection) :
    fromRecord path source record = .error .invalid ↔
      linkFile path source t.text record = false := by
  rw [read_at selected,Bool.eq_false_iff,ne_eq,LFRelativeRoute.checked selected]
  cases Boundary.record t.tape record with
  | none => simp
  | some words =>
    cases h : Record.check t.tape words <;> cases d : t.display words <;>
      simp [showWords,h,d]

theorem display_iff (selected : select path source = some t.selection) :
    fromRecord path source record = .error .display ↔
      ∃ words, Boundary.record t.tape record = some words ∧
        Record.check t.tape words = true ∧ t.render words = none := by
  rw [read_at selected]
  cases Boundary.record t.tape record with
  | none => simp
  | some words =>
    cases h : Record.check t.tape words <;>
      cases d : t.display words <;> simp [showWords,Target.render,h,d]

theorem same_record {other : String} (selected : select path source = some t.selection)
    (same : Boundary.record t.tape record = Boundary.record t.tape other) :
    fromRecord path source record = fromRecord path source other := by
  rw [read_at selected,read_at selected,same]

-- Resolve a displayed term with the same source namespace as its
-- evidence. Ordinary names use the object slots of the original header.
private def relativeText (s : LFRelative.Source) (out : String) (e : Explicit.Raw) :=
  LFRelative.Readback.readProof s out = some e ∧
    out.utf8ByteSize ≤ 262144 ∧ LFRelative.Readback.Sized s out

private def indexedText (h : EventText.Header) (out : String) (e : Explicit.Raw) :=
  IndexedCaller.readProof h out = some e ∧ out.utf8ByteSize ≤ 262144

def Readback (out : String) (e : Explicit.Raw) : Target source path → Prop
  | .relative t => relativeText t.s out e
  | .ground t => relativeText t.s out e
  | .bridge old p _ => relativeText p.s out e ∨ indexedText old.header out e
  | .indexed old _ _ => indexedText old.header out e
  | .ordinary old _ _ =>
    LFProducer.CoreCaller.readProof old.header out = some e ∧ out.utf8ByteSize ≤ 262144

private theorem indexed_display {old : Applications.Target source path} {ws : List Nat}
    (hit : IndexedCaller.display old ws = some output) :
    ∃ e, IndexedCaller.recover old ws = some e ∧ IndexedCaller.Origin old ws e ∧
      indexedText old.header output e := by
  obtain ⟨term,found,shown⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨term,found,IndexedCaller.recovered found,IndexedCaller.read_render shown⟩

-- The original reader has priority even when it recovers an LF term
-- whose implicit arguments cannot safely be printed.
theorem bridge_preserved {old : Applications.Target source path}
    {p : LFRelative.Preflight source path} {ready ws e}
    (first : LFProducer.recover old p ws = some e) :
    (Target.bridge old p ready).display ws = LFProducer.display old p ws := by
  simp [Target.display,LFProducer.display,first]

-- This applies both outside relative preflight and after a bridge miss.
theorem indexed_unique {old : Applications.Target source path} {ws other}
    (l : IndexedCaller.display old ws = some output)
    (r : IndexedCaller.display old other = some output) : ws = other := by
  obtain ⟨_,_,a,left,_⟩ := indexed_display l
  obtain ⟨_,_,b,right,_⟩ := indexed_display r
  cases Option.some.inj (left.symm.trans right)
  exact IndexedCaller.unique_words a b

#print axioms bridge_preserved
#print axioms indexed_unique

theorem printed (selected : select path source = some t.selection)
    (ok : fromRecord path source record = .ok output) :
    linkFile path source t.text record = true ∧
    ∃ words term, Boundary.record t.tape record = some words ∧
      t.read words = some term ∧ t.Solution term ∧
      Readback output term t := by
  obtain ⟨words,read,hit⟩ := (record_iff selected).mp ok
  have checked : Record.check t.tape words = true := by
    unfold Target.render at hit
    split at hit <;> first | assumption | contradiction
  refine ⟨(LFRelativeRoute.checked selected).mpr ⟨rfl,words,read,checked⟩,?_⟩
  cases t with
  | relative t | ground t =>
    change t.render words = some output at hit
    obtain ⟨term,raw,sol,rest⟩ := t.renderedCaller hit
    exact ⟨words,term,read,raw,sol,rest⟩

  | bridge old p _ =>
    rw [Target.render,if_pos checked,Target.display] at hit
    cases first : LFProducer.recover old p words with
    | some e =>
      simp only [first] at hit
      exact ⟨words,e,read,by simp [Target.read,first],.inl (LFProducer.recovered checked first),
        .inl (LFRelative.Readback.read_render p.parsed hit)⟩
    | none =>
      simp only [first] at hit
      obtain ⟨term,raw,sol,rest⟩ := indexed_display (old:=old) (ws:=words) hit
      exact ⟨words,term,read,by simp [Target.read,first,raw],.inr ⟨words,first,sol⟩,.inr rest⟩
  | indexed old _ _ =>
    rw [Target.render,if_pos checked] at hit
    obtain ⟨term,raw,sol,rest⟩ := indexed_display (old:=old) (ws:=words) hit
    exact ⟨words,term,read,raw,⟨words,sol⟩,rest⟩

  | ordinary old off supported =>
    rw [Target.render,if_pos checked,Target.display] at hit
    obtain ⟨term,readTerm,shown⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨words,term,read,readTerm,⟨_,LFProducer.CoreCaller.recovered readTerm⟩,
      LFProducer.CoreCaller.read_render shown⟩

private def relativeGraph (code : String) (s : LFRelative.Source) (dag out : String) :=
  LFRelative.verify code dag = true ∧
    ∃ g, LFRelative.read s dag = some g ∧ LFRelative.Readback.readProof s out = some g.term

private def legacyGraph (old : Applications.Target source path) (dag record : String)
    (related : List Nat → List Nat → Prop) :=
  ∃ g, EventText.readGraph old.header dag = some g ∧
    ∃ o, old.program.openGraph g = some o ∧
      Boundary.record old.program.tape record = some o.words ∧
      related o.words o.xs ∧ old.program.Reads g (Record.values o.xs) ∧
        old.program.Annotated g (Record.values o.xs)

-- The public plan determines which graph reader and which annotations
-- must agree. A legacy graph must project to the actual supplied words.
private def indexedGraph (old : Applications.Target source path) (output : String) (ws : List Nat) :=
  ∃ e, IndexedCaller.readProof old.header output = some e ∧ IndexedCaller.Origin old ws e

def Matches (dag record output : String) : Target source path → Prop
  | .relative t => relativeGraph t.code t.s dag output
  | .ground t => relativeGraph t.code t.s dag output
  | .bridge old p _ => legacyGraph old dag record fun ws xs =>
    (∃ e, LFRelative.Readback.readProof p.s output = some e ∧ LFProducer.Origin old p ws xs e) ∨
      (LFProducer.recover old p ws = none ∧ indexedGraph old output ws)
  | .indexed old _ _ => legacyGraph old dag record fun ws _ => indexedGraph old output ws
  | .ordinary old _ _ => legacyGraph old dag record fun ws _ =>
    ∃ e, LFProducer.CoreCaller.readProof old.header output = some e ∧
      LFProducer.CoreCaller.Origin old ws e

private theorem legacy_iff {old : Applications.Target source path} {dag : String}
    {related : List Nat → List Nat → Prop}
    (selected : select path source = some (.legacy old))
    (agree : ∀ g o, old.program.openGraph g = some o →
      Boundary.record old.program.tape record = some o.words → related o.words o.xs) :
    linkFile path source old.text record (some dag) = true ↔ legacyGraph old dag record related := by
  have built := LFRelativeRoute.legacy_iff.mp selected
  rw [(LFRelativeRoute.preserved built).2.2,Applications.linkFile,Applications.graph_iff]
  constructor
  · rintro ⟨a,actual,_,g,graph,o,projected,wordsEq⟩
    cases Option.some.inj (actual.symm.trans built)
    exact ⟨g,graph,o,projected,wordsEq,agree g o projected wordsEq,o.origin,
      old.program.annotation projected⟩
  · rintro ⟨g,graph,o,projected,wordsEq,_⟩
    exact ⟨old,built,rfl,g,graph,o,projected,wordsEq⟩

theorem graph_iff {dag : String} (selected : select path source = some t.selection)
    (ok : fromRecord path source record = .ok output) :
    linkFile path source t.text record (some dag) = true ↔ Matches dag record output t := by
  obtain ⟨words,read,hit⟩ := (record_iff selected).mp ok
  cases t with
  | relative t | ground t =>
    change t.render words = some output at hit
    change Boundary.record t.tape record = some words at read
    rw [linkFile,selected]
    simp only [Matches,relativeGraph]
    rw [← t.rendered_graph hit]
    change t.link t.text record (some dag) = true ↔ _
    change (t.text == t.text && (Boundary.record t.tape record).any
      (fun ws => t.inputs dag == some ws)) = true ↔ _
    simp [read]

  | bridge old p ready =>
    rw [Matches,Target.text,Target.selection,LFRelativeRoute.Selection.text]
    apply legacy_iff selected
    intro g o projected wordsEq
    change Boundary.record old.program.tape record = some words at read
    cases Option.some.inj (read.symm.trans wordsEq)
    simp only [Target.render,Target.tape,Target.selection,LFRelativeRoute.Selection.tape,
      o.checked,↓reduceIte,Target.display] at hit
    cases first : LFProducer.recover old p o.words with
    | some e =>
      simp only [first] at hit
      exact .inl ⟨e,(LFRelative.Readback.read_render p.parsed hit).1,
        (LFProducer.projected projected first).2.1⟩
    | none =>
      simp only [first] at hit
      obtain ⟨e,_,origin,shown,_⟩ := indexed_display (old:=old) (ws:=o.words) hit
      exact .inr ⟨rfl,e,shown,origin⟩
  | indexed old off mixed =>
    rw [Matches,Target.text,Target.selection,LFRelativeRoute.Selection.text]
    apply legacy_iff selected
    intro _ _ _ wordsEq
    obtain ⟨_,ws,e,parsed,found,_,shown,_⟩ := printed (t:=.indexed old off mixed) selected ok
    change Boundary.record old.program.tape record = some ws at parsed
    cases Option.some.inj (parsed.symm.trans wordsEq)
    exact ⟨e,shown,IndexedCaller.recovered found⟩
  | ordinary old off supported =>
    rw [Matches,Target.text,Target.selection,LFRelativeRoute.Selection.text]
    apply legacy_iff selected
    intro _ _ _ wordsEq
    obtain ⟨_,ws,e,parsed,found,_,shown,_⟩ := printed (t:=.ordinary old off supported) selected ok
    change Boundary.record old.program.tape record = some ws at parsed
    cases Option.some.inj (parsed.symm.trans wordsEq)
    exact ⟨e,shown,LFProducer.CoreCaller.recovered found⟩

-- In the ordinary grammar, even two distinct graph derivations
-- printing the same caller must select precisely the same words.
theorem ordinary_unique {old : Applications.Target source path} {off supported} {other : String}
    (selected : select path source = some (Target.ordinary old off supported).selection)
    (l : fromRecord path source record = .ok output)
    (r : fromRecord path source other = .ok output) :
    Boundary.record old.program.tape record = Boundary.record old.program.tape other := by
  obtain ⟨_,_,_,left,hl,_,a,_⟩ := printed (t:=.ordinary old off supported) selected l
  obtain ⟨_,_,_,right,hr,_,b,_⟩ := printed (t:=.ordinary old off supported) selected r
  cases Option.some.inj (a.symm.trans b)
  have same := LFProducer.CoreCaller.unique_words
    (LFProducer.CoreCaller.recovered hl) (LFProducer.CoreCaller.recovered hr)
  exact left.trans ((congrArg some same).trans right.symm)

#print axioms ordinary_unique

theorem source_record (s : LFRelativeSearch.Solution path source) :
    fromSource path source = fromRecord path source s.text := by
  rw [fromSource,s.chosen,read_at s.selected,s.record]
  simp [s.checked]

theorem legacy {a : Applications.Target source path} (old : Applications.target source path = some a)
    (off : available (.legacy a) = none) :
    fromSource path source = .error (.source .legacy) ∧
    fromRecord path source record = .error .unavailable := by
  obtain ⟨fixed,no⟩ := LFRelativeSearch.legacy old off
  rw [fromSource,no,fromRecord,prepare,fixed]
  exact ⟨rfl,rfl⟩

#print axioms prepared
#print axioms record_iff
#print axioms invalid_iff
#print axioms display_iff
#print axioms same_record
#print axioms printed
#print axioms graph_iff
#print axioms source_record
#print axioms legacy
end No.LFRelativeProof
