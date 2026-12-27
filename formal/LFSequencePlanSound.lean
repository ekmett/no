import PlanLayout
import LFSequencePlan
import LFSequenceTapeSound
import LFSequencePortSound
import ChoiceResolvedSound
import ChoiceResolvedPairSound

/- Successful arithmetic replay recovers all the selected bodies
   before any LF claims are made. Conversely, every feasible selection
   has an exact record. Graph linkage compares the bodies as written. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative.Sequence (Schedule Root)
open Explicit (Raw)

variable {source path code dag : String} {s : Schedule}
    {words js cells : List Nat} {roots : List Root} {ts gs : List Raw}

private theorem authenticated (ok : authenticate s dag = some roots)
    (parsed : LFRelative.Sequence.parseAny code = some s) :
    (∃ us, LFRelative.Sequence.Certificate code dag s roots us) ∧
    (∃ n, LFRelative.Sequence.assess code dag = .ok n) := by
  unfold authenticate at ok
  obtain ⟨rs,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases hit : LFRelative.Sequence.derive s rs with
  | error err => rw [hit] at rest; contradiction
  | ok result =>
    obtain ⟨us,n⟩ := result
    simp [hit,Except.toOption,guard,Option.bind_eq_some_iff] at rest
    obtain ⟨paid,rfl⟩ := rest
    refine ⟨⟨us,LFRelative.Sequence.parseAny_iff.mp parsed,read,LFRelative.Sequence.authenticated read,
      (LFRelative.Sequence.derive_ok hit).2,by simpa [LFRelative.Sequence.paid,List.all_eq_true] using paid⟩,n,?_⟩
    simp [LFRelative.Sequence.assess,parsed,read,hit,paid,bind,Except.bind,pure,Except.pure]

theorem authenticate_ok (ok : authenticate s dag = some roots)
    (parsed : LFRelative.Sequence.parseAny code = some s) :
    ∃ us, LFRelative.Sequence.Certificate code dag s roots us :=
  (authenticated ok parsed).1

namespace Target
variable (t : Target source path)

theorem physical :
    ∃ w : ChoiceRelation.Pairing.View, ∃ b, ChoiceRelation.build w.sizes w.tests = some b ∧
      t.tape = ChoiceRelation.framed b (LFRelative.Tagged.frameData 13 source path) := by
  obtain ⟨w,b,built,plan,_⟩ := Encoding.physical t.built
  exact ⟨w,b,built,by rw [t.layout]; simp only [ChoiceRelation.framed,plan]⟩

theorem encode_iff : (t.block.encode js).isSome ↔
    ChoiceRelation.Valid t.problem.sizes t.problem.tests js :=
  Encoding.encode_iff t.built

theorem exact_record : t.block.encode js = some words ↔ ∃ cells,
    Record.prepare t.tape words = some cells ∧ Record.check t.tape words = true ∧
    t.block.decode (Record.values cells) = js := by
  rw [t.layout]
  exact Encoding.exact_iff t.built
    (LFRelative.Tagged.frame_bound 13 (by decide) t.sourceSize path)

theorem solved (ok : t.solve = .ok words) : Record.check t.tape words = true := by
  unfold solve at ok
  split at ok <;> try contradiction
  rename_i js _ _
  cases hit : t.block.encode js <;> rw [hit] at ok <;> try contradiction
  cases ok
  exact ((t.exact_record.mp hit).choose_spec).2.1

-- A checked record determines every ordinal, including any choices
-- of individual operands. No projection to the head rows happens here.
theorem received (ok : Record.check t.tape words = true) :
    ∃ full, ChoiceRelation.Valid t.problem.sizes t.problem.tests full ∧
      t.block.encode full = some words := by
  obtain ⟨xs,b,r,_⟩ := Record.check_iff.mp ok
  have encoded := t.exact_record.mpr ⟨xs,Record.prepare_iff.mpr ⟨b,r⟩,ok,rfl⟩
  exact ⟨_,t.encode_iff.mp (Option.isSome_iff_exists.mpr ⟨_,encoded⟩),encoded⟩

theorem logical_iff :
    (∃ ws, Record.check t.tape ws = true) ↔
      ∃ js, ChoiceRelation.Valid t.problem.sizes t.problem.tests js := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨_,valid,_⟩ := t.received ok
    exact ⟨_,valid⟩
  · rintro ⟨_,valid⟩
    obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp (t.encode_iff.mpr valid)
    exact ⟨ws,(t.exact_record.mp hit).choose_spec.2.1⟩

#print axioms physical
#print axioms encode_iff
#print axioms logical_iff

private theorem read_encoded (hit : t.block.encode js = some words) :
    t.decodePair words = t.problem.opening js := by
  obtain ⟨xs,ready,_,same⟩ := t.exact_record.mp hit
  simp [decodePair,ready,same]

-- In particular, unpacking the physical record restores the index of
-- the selected caller, including its original operand positions.
theorem restored (ready : Record.prepare t.tape words = some cells)
    (ok : Record.check t.tape words = true) :
    let full := t.block.decode (Record.values cells)
    t.block.encode full = some words ∧ ∃ gs ts, t.decodePair words = some (gs,ts) ∧
      t.problem.index gs ts = some full ∧ Answers t.s t.problem.start ts gs := by
  intro full
  have hit : t.block.encode full = some words := t.exact_record.mpr ⟨cells,ready,ok,rfl⟩
  have valid := t.encode_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
  obtain ⟨gs,ts,read,index,typed⟩ := t.problem.decoded valid
  exact ⟨hit,gs,ts,(t.read_encoded hit).trans read,index,typed⟩

#print axioms restored

theorem opened (ok : Record.check t.tape words = true) :
    ∃ gs ts, t.decodePair words = some (gs,ts) ∧ Answers t.s t.problem.start ts gs := by
  obtain ⟨xs,b,r,_⟩ := Record.check_iff.mp ok
  obtain ⟨_,gs,ts,read,_,typed⟩ := t.restored (Record.prepare_iff.mpr ⟨b,r⟩) ok
  exact ⟨gs,ts,read,typed⟩

theorem answers (ok : Record.check t.tape words = true) :
    ∃ ts gs, t.decode words = some ts ∧ t.actuals words = some gs ∧ Answers t.s t.problem.start ts gs := by
  obtain ⟨gs,ts,read,typed⟩ := t.opened ok
  exact ⟨ts,gs,by simp [decode,read],by simp [actuals,read],typed⟩

theorem sound (ok : Record.check t.tape words = true) : Established t.s :=
  ⟨_,_,_,(t.opened ok).choose_spec.choose_spec.2⟩

-- Every valid choice of individual operands has its own record.
-- No enumeration of the combinations is needed to open that record.
theorem complete_draw {ds : List (List Nat)}
    (valid : t.problem.tier.Valid (Label.base t.problem.start) (factors t.problem.rows) js)
    (rendered : Template.draw (table t.problem.rows) js ds = some (gs,ts)) :
    ∃ ws, Record.check t.tape ws = true ∧ t.decodePair ws = some (gs,ts) := by
  obtain ⟨all,read,_⟩ := t.problem.complete_draw valid rendered
  obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp (t.encode_iff.mpr all)
  exact ⟨ws,(t.exact_record.mp hit).choose_spec.2.1,(t.read_encoded hit).trans read⟩

theorem complete_ports {ds : List (List Nat)}
    (valid : t.problem.tier.Valid (Label.base t.problem.start) (factors t.problem.rows) js)
    (ports : ChoiceRelation.Port.Rows (dimensions t.problem.rows) js ds) :
    ∃ gs ts ws, Template.draw (table t.problem.rows) js ds = some (gs,ts) ∧
      Record.check t.tape ws = true ∧ t.decodePair ws = some (gs,ts) := by
  obtain ⟨gs,ts,draw⟩ := Template.draw_exists (table:=table t.problem.rows) ports
  obtain ⟨ws,ok,read⟩ := t.complete_draw valid draw
  exact ⟨gs,ts,ws,draw,ok,read⟩

-- Every previously represented tuple still opens to the exact goals
-- and terms selected by its original rows.
theorem completeAt (valid : t.problem.tier.Valid (Label.base t.problem.start) (factors t.problem.rows) js) :
    ∃ ws, Record.check t.tape ws = true ∧ t.decode ws = choose t.problem.rows js ∧
      t.actuals ws = goals t.problem.rows js := by
  obtain ⟨full,gs,ts,valid,opened,chosen,actual⟩ := t.problem.anchor valid
  obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp (t.encode_iff.mpr valid)
  have read := (t.read_encoded hit).trans opened
  exact ⟨ws,(t.exact_record.mp hit).choose_spec.2.1,
    by simp [decode,read,chosen],by simp [actuals,read,actual]⟩

theorem complete (valid : t.problem.tier.Valid (Label.base t.problem.start) (factors t.problem.rows) js)
    (opened : choose t.problem.rows js = some ts) :
    ∃ ws, Record.check t.tape ws = true ∧ t.decode ws = some ts := by
  obtain ⟨ws,ok,read,_⟩ := t.completeAt valid
  exact ⟨ws,ok,read.trans opened⟩

theorem canonical (ok : Record.check t.tape words = true)
    (display : t.decode words = some ts) (actual : t.actuals words = some gs) : ∃ full,
    t.problem.index gs ts = some full ∧ t.block.encode full = some words := by
  obtain ⟨full,valid,encoded⟩ := t.received ok
  obtain ⟨_,_,found,index,_⟩ := t.problem.decoded valid
  have read := (t.read_encoded encoded).trans found
  simp only [decode,actuals,read,Option.map_some,Option.some.injEq] at display actual
  exact ⟨full,by rw [←display,←actual]; exact index,encoded⟩

theorem record_iff :
    (∃ full, t.problem.index gs ts = some full ∧ t.block.encode full = some words) ↔
      Record.check t.tape words = true ∧ t.decode words = some ts ∧ t.actuals words = some gs := by
  constructor
  · rintro ⟨full,index,encoded⟩
    have valid := t.encode_iff.mp (Option.isSome_iff_exists.mpr ⟨_,encoded⟩)
    have read := (t.read_encoded encoded).trans (t.problem.index_ok index valid)
    exact ⟨(t.exact_record.mp encoded).choose_spec.2.1,
      by simp [decode,read],by simp [actuals,read]⟩
  · rintro ⟨ok,terms,actuals⟩
    exact t.canonical ok terms actuals

-- A single proof can inhabit different convertible goals. Recover
-- the exact ordinals only after both components are known.
theorem unique {other : List Nat} (ok : Record.check t.tape words = true)
    (valid : Record.check t.tape other = true)
    (same : t.actuals words = t.actuals other ∧ t.decode words = t.decode other) :
    words = other := by
  obtain ⟨ts,gs,hit,actual,_⟩ := t.answers ok
  obtain ⟨j,h,a⟩ := t.canonical ok hit actual
  obtain ⟨k,g,b⟩ := t.canonical valid (same.2.symm.trans hit) (same.1.symm.trans actual)
  grind

theorem project_iff : t.project dag = some words ↔
    ∃ roots, authenticate t.s dag = some roots ∧ Record.check t.tape words = true ∧
      t.decode words = some (roots.map Root.term) ∧
      t.actuals words = some (roots.map Root.actual) := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,t.record_iff]

theorem projected (ok : t.project dag = some words) : Record.check t.tape words = true :=
  (t.project_iff.mp ok).choose_spec.2.1

theorem supplied (ok : t.project dag = some words) :
    ∃ roots us, LFRelative.Sequence.Certificate t.code dag t.s roots us ∧
      t.decode words = some (roots.map Root.term) ∧
      t.actuals words = some (roots.map Root.actual) := by
  obtain ⟨rs,hit,_,same⟩ := t.project_iff.mp ok
  obtain ⟨us,auth⟩ := authenticate_ok hit t.parsed
  exact ⟨_,_,auth,same⟩

-- When the old source grammar does not apply, the clear checker
-- and projection read precisely the same supplied graph.
theorem projected_file (ok : t.project dag = some words) (miss : LFRelative.parse t.code = none) :
    ∃ left, LFRelative.Sequence.file path source dag = .ok left := by
  obtain ⟨rs,hit,_⟩ := t.project_iff.mp ok
  obtain ⟨n,accepted⟩ := (authenticated hit t.parsed).2
  refine ⟨n,?_⟩
  simp [LFRelative.Sequence.file,t.loaded,LFRelative.Sequence.checkSource,miss,accepted,
    bind,Except.bind,Except.mapError]

#print axioms projected_file

theorem chosen : target source path = some t := by
  obtain ⟨_,_,_,_,limit,_⟩ := TextRecord.decoded_layout t.decoded
  have room : t.block.plan.slots.length + ((source.utf8ByteSize+30)/31 + 2) ≤ 4096 := by
    rw [t.layout] at limit
    change (t.block.plan.slots ++ LFRelative.Tagged.frame 13 source path).length ≤ 4096 at limit
    rwa [List.length_append,LFRelative.Tagged.frame_length] at limit
  have frame : (source.utf8ByteSize+30)/31 + 2 ≤ 4096 :=
    Nat.le_trans (Nat.le_add_left ..) room
  have built : publish t.loaded t.parsed t.eligible = some (.ready t) := by
    simp [publish,t.sourceSize,guard,frame,Option.bind_eq_some_iff]
    refine ⟨t.problem,t.compiled,?_⟩
    rw [dif_neg t.active]
    simp [Option.bind_eq_some_iff]
    obtain ⟨⟨block,text,rendered,decoded⟩,out,eq⟩ := Option.map_eq_some_iff.mp t.built
    change block = t.block at eq
    subst block
    subst text
    refine ⟨_,out,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,_,rfl,_⟩ := t
    rfl
  unfold target select chooseFile header
  split
  · rename_i err
    rw [t.loaded] at err; contradiction
  rename_i code loaded
  cases Except.ok.inj (t.loaded.symm.trans loaded)
  split
  · rename_i miss; rw [t.parsed] at miss; contradiction
  rename_i s parsed
  cases Option.some.inj (t.parsed.symm.trans parsed)
  rw [chooseAt]
  split
  · rw [built]; rfl
  rename_i one
  split
  · rename_i prior
    have miss := t.eligible.resolve_left one
    rw [LFRelativeRoute.select,prior] at miss
    exact False.elim (Option.some_ne_none _ miss)
  · dsimp only
    rw [built]
    rfl

-- A formerly admissible logical table still publishes, with exactly
-- the same domain of authenticated graphs. Only record words can change.
theorem preserved {p : Problem s} {old : ChoiceRelation.Tape}
    (small : source.utf8ByteSize ≤ 262144)
    (loaded : Literate.source path source = .ok code)
    (parsed : LFRelative.Sequence.parseAny code = some s)
    (eligible : s.multiple = true ∨ LFRelativeRoute.select path source = none)
    (compiled : compile s ((source.utf8ByteSize+30)/31 + 2) = some p)
    (active : p.coverage ≠ .stalled)
    (built : ChoiceRelation.build p.sizes p.tests = some old)
    (room : old.plan.slots.length + (LFRelative.Tagged.frameData 13 source path).length ≤ 4096)
    (read : let plan := ChoiceRelation.framed old (LFRelative.Tagged.frameData 13 source path)
            TextRecord.decodePlan (Compare.render plan) = some plan) :
    ∃ t, target source path = some t ∧ ∀ dag, (t.project dag).isSome ↔
      (∃ rs js, authenticate s dag = some rs ∧
        p.index (rs.map Root.actual) (rs.map Root.term) = some js ∧
        (old.encode js).isSome) := by
  obtain ⟨a,placed,_,_,same⟩ := Encoding.preserved (v:=⟨p.sizes,p.tests⟩) built room read
  let t : Target source path :=
    ⟨small,code,loaded,s,parsed,eligible,p,compiled,a.block,by rw [placed]; rfl,
      _,rfl,a.text,a.rendered,a.decoded,active⟩
  refine ⟨t,t.chosen,fun dag => ?_⟩
  cases hit : authenticate s dag with
  | none => simp [project,t,hit]
  | some rs =>
    cases index : p.index (rs.map Root.actual) (rs.map Root.term) <;> simp [project,t,hit,index,same]

#print axioms preserved

theorem linked {plan record : String} {graph : Option String} :
    t.link plan record graph = true ↔ plan = t.text ∧ ∃ ws,
      Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true ∧
      ∀ g, graph = some g → t.project g = some ws := by
  unfold link
  cases graph <;> cases h : Boundary.record t.tape record <;> simp
  intro _ hit
  exact t.projected hit

#print axioms chosen
#print axioms opened
#print axioms record_iff
#print axioms answers
#print axioms sound
#print axioms exact_record
#print axioms complete
#print axioms complete_draw
#print axioms complete_ports
#print axioms completeAt
#print axioms project_iff
#print axioms projected
#print axioms solved
#print axioms supplied
#print axioms linked
#print axioms unique
end Target
open ChoiceRelation

variable {rows : List Row} {ts : List Raw} {js : List Nat} {base : Nat}

-- Filter indexed rows so each retained position still refers to the
-- exact occurrence on which a mandatory check was performed.
private theorem recover {r : Row} {keep : Candidate → Bool} {j : Nat} {c : Candidate}
    (hit : (r.filter keep)[j]? = some c) :
    ∃ k, r[k]? = some c ∧ (r.zipIdx.filter (keep ∘ Prod.fst))[j]? = some (c,k) := by
  have same : r.zipIdx.map Prod.fst = r := by
    apply List.ext_getElem?
    intro i
    simp
  rw [← same,List.filter_map,List.getElem?_map] at hit
  obtain ⟨⟨x,k⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨k,List.mk_mem_zipIdx_iff_getElem?.mp
    (List.mem_filter.mp (List.mem_of_getElem? found)).1,found⟩

private abbrev Located (keep : Candidate → Bool) (rows : List Row) (js ks : List Nat) :=
  ∀ (i : Nat) (r : Row) (k : Nat) (c : Candidate),
    rows[i]? = some r → ks[i]? = some k → r[k]? = some c →
      ∃ j, js[i]? = some j ∧ (r.filter keep)[j]? = some c ∧
        (r.zipIdx.filter (keep ∘ Prod.fst))[j]? = some (c,k)

-- Recover every ordinal in the table used for the fixed checks.
-- Keep the positions of repeated candidates distinct even when their
-- terms, or the results of running them, are equal.
def Fixed.original (keep : Candidate → Bool) : List Row → List Nat → Option (List Nat)
  | [],[] => some []
  | row::rows,j::js => do
      let (_,k) ← (row.zipIdx.filter (keep ∘ Prod.fst))[j]?
      return k::(← original keep rows js)
  | _,_ => none

-- Adding alternatives can move a digit. Locate the original
-- occurrence in its containing row and keep the entire candidate,
-- including all requirements on earlier occurrences.
private theorem lift_digits (keep : Candidate → Bool) (hit : choose (rows.map (List.filter keep)) js = some ts) :
    ∃ ks, choose rows ks = some ts ∧ goals rows ks = goals (rows.map (List.filter keep)) js ∧
      ChoiceTape.Within (rows.map List.length) ks ∧
      Located keep rows js ks ∧ Fixed.original keep rows js = some ks := by
  induction rows generalizing js ts with
  | nil =>
    cases js <;> cases hit
    exact ⟨[],rfl,rfl,.nil,by simp [Located],rfl⟩
  | cons r rs ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      rw [List.map_cons,choose] at hit
      simp [Option.bind_eq_some_iff] at hit
      obtain ⟨c,read,rest,next,rfl⟩ := hit
      obtain ⟨ks,chooseTail,goalTail,small,located,digits⟩ := ih next
      obtain ⟨k,pos,original⟩ := recover read
      refine ⟨k::ks,by simp [choose,pos,chooseTail],?_,
        .cons (List.getElem?_eq_some_iff.mp pos).choose small,?_,?_⟩
      · simp [goals,pos,read,goalTail]
      · rintro (_|i) row l d slot digit sel
        · cases slot; cases digit; cases Option.some.inj (pos.symm.trans sel)
          exact ⟨j,rfl,read,original⟩
        exact located i row l d slot digit sel
      · simp [Fixed.original,original,digits]

private theorem guards_follow (keep : Candidate → Bool) {ks keys}
    (located : Located keep rows js ks)
    (met : Active (demands (rows.map (List.filter keep))) js keys) :
    Active (demands rows) ks keys := by
  intro check mem active
  obtain ⟨⟨row,i⟩,inRows,cs⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨c,k⟩,inRow,gs⟩ := List.mem_flatMap.mp cs
  obtain ⟨g,guarded,rfl⟩ := List.mem_map.mp gs
  have site := List.mk_mem_zipIdx_iff_getElem?.mp inRows
  obtain ⟨j,digit,pick,_⟩ := located i row k c site active (List.mk_mem_zipIdx_iff_getElem?.mp inRow)
  refine met ⟨i,j,g⟩ (List.mem_flatMap.mpr ⟨(row.filter keep,i),?_,?_⟩) digit
  · exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [site])
  · exact List.mem_flatMap.mpr ⟨(c,j),List.mk_mem_zipIdx_iff_getElem?.mpr pick,
      List.mem_map.mpr ⟨g,guarded,rfl⟩⟩

-- Reindex both ends of a sample. The selected proof still asks the
-- same question, and the inspected row still chooses the same body.
private theorem observations_follow (keep : Candidate → Bool) {ks}
    (chosen : choose rows ks = some ts)
    (located : Located keep rows js ks)
    (met : Observe.Holds (observations (rows.map (List.filter keep))) js) :
    Observe.Holds (observations rows) ks := by
  intro check mem active
  obtain ⟨⟨row,i⟩,inRows,cs⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨c,k⟩,inRow,ss⟩ := List.mem_flatMap.mp cs
  obtain ⟨s,sampled,rfl⟩ := List.mem_map.mp ss
  have site := List.mk_mem_zipIdx_iff_getElem?.mp inRows
  obtain ⟨j,digit,candidate,_⟩ := located i row k c site active (List.mk_mem_zipIdx_iff_getElem?.mp inRow)
  obtain ⟨_,was,answer⟩ := met _ (List.mem_flatMap.mpr ⟨(row.filter keep,i),
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [site]),
    List.mem_flatMap.mpr ⟨(c,j),List.mk_mem_zipIdx_iff_getElem?.mpr candidate,
      List.mem_map.mpr ⟨s,sampled,rfl⟩⟩⟩) digit
  cases prev : rows[s.row]? with
  | none => simp [prev] at answer
  | some r =>
    obtain ⟨n,b,now,read,_⟩ := pick chosen prev
    obtain ⟨_,old,selected,_⟩ := located s.row r n b prev now read
    cases Option.some.inj (was.symm.trans old)
    exact ⟨n,now,by simpa [prev,read,selected] using answer⟩

-- Restrict a mask by its original ordinals. Recomputing the checks
-- on a smaller row could change each body's share of the work budget.
def Fixed.restrict (rows : List Row) (keep : Candidate → Bool) (mask : List Bool) :=
  let flags := mask.toArray
  ((rows[0]?.getD []).zipIdx.filter (keep ∘ Prod.fst)).map fun p =>
    decide (flags[p.2]? = some true)

-- The mixed-radix index uses the original widths and positions.
-- Filtering does not re-run the checks or redistribute their fuel.
def Tier.Wide (rows : List Row) (keep : Candidate → Bool) (js : List Nat) : Tier → Prop
  | .immediate => False
  | .joint prior ns mask => prior.Wide rows keep js ∧
      ∃ ks, Fixed.original keep rows js = some ks ∧ Joint.Accepted ns mask ks
  | .unary prior i mask => prior.Wide rows keep js ∧
      ∃ ks, Fixed.original keep rows js = some ks ∧ Joint.AtRow i mask ks
  | _ => True

-- With just one binding the previous filtered flag and the joint
-- mask at the recovered ordinal ask exactly the same question.
theorem Tier.wide_single (prior : Tier) (keep : Candidate → Bool) (n : Nat) (mask : List Bool)
    (nonempty : rows ≠ []) (hit : choose (rows.map (List.filter keep)) js = some ts) :
    (prior.joint [n] mask).Wide rows keep js ↔
      prior.Wide rows keep js ∧ Fixed.Accepted (Fixed.restrict rows keep mask) js := by
  obtain ⟨ks,_,_,_,_,original⟩ := lift_digits keep hit
  rw [Tier.Wide,original]
  apply and_congr_right'
  cases rows with
  | nil => contradiction
  | cons r rs =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [Fixed.original,Option.bind_eq_some_iff] at original
      obtain ⟨c,k,pos,tail,_,rfl⟩ := original
      simp [Joint.Accepted,ChoiceTape.pack,Fixed.Accepted,Fixed.restrict,pos,and_assoc]

#print axioms Tier.wide_single

private theorem restore_tier {tier : Tier} {ks q} {keep : Candidate → Bool}
    (wide : tier.Wide rows keep js)
    (ordered : tier.lower base (factors rows) = some q)
    (kept : Resolved.Valid base (factors rows) ks)
    (guarded : Resolved.Earlier base (factors rows) →
      Active tier.checks ks (Resolved.computed base (factors rows) ks))
    (seen : Observe.Holds tier.observers ks)
    (original : Fixed.original keep rows js = some ks) :
    tier.Valid base (factors rows) ks := by
  induction tier generalizing q with
  | immediate => exact False.elim wide
  | resolved => exact kept
  | guarded => exact ⟨kept,guarded (Resolved.pairLower_earlier ordered)⟩
  | observed =>
    obtain ⟨_,_,lower,_⟩ := Tier.observed_lower ordered
    exact ⟨kept,guarded (Resolved.pairLower_earlier lower),seen⟩
  | joint prior _ _ ih | unary prior _ _ ih =>
    have ok : ∃ p, prior.lower base (factors rows) = some p := by
      first
      | exact (Tier.joint_lower ordered).imp fun _ h => h.1
      | exact (Tier.unary_lower ordered).2.imp fun _ h => h.1
    obtain ⟨_,lower⟩ := ok
    obtain ⟨_,same,accepted⟩ := wide.2
    cases Option.some.inj (original.symm.trans same)
    exact ⟨ih wide.1 lower guarded seen,accepted⟩

private theorem earlier_filter {keep : Candidate → Bool}
    (ordered : Resolved.Earlier base (factors rows)) :
    Resolved.Earlier base (factors (rows.map (List.filter keep))) := by
  refine ⟨ordered.1,?_⟩
  intro i r selected v mem
  simp only [factors,List.getElem?_map,Option.map_map,Option.map_eq_some_iff] at selected
  obtain ⟨row,read,rfl⟩ := selected
  obtain ⟨c,inRow,rfl⟩ := List.mem_map.mp mem
  exact ordered.2 i _ (by unfold factors; rw [List.getElem?_map,read]; rfl) _
    (List.mem_map.mpr ⟨c,(List.mem_filter.mp inRow).1,rfl⟩)

private theorem transport (keep : Candidate → Bool) {ks}
    (valid : Resolved.Valid base (factors (rows.map (List.filter keep))) js)
    (small : ChoiceTape.Within (rows.map List.length) ks)
    (located : Located keep rows js ks) :
    Resolved.Valid base (factors rows) ks ∧
      (Resolved.Earlier base (factors rows) →
        Resolved.computed base (factors rows) ks =
          Resolved.computed base (factors (rows.map (List.filter keep))) js) := by
  obtain ⟨keys,good⟩ := valid
  suffices moved : Resolved.Realizes base (factors rows) ks keys by
    exact ⟨⟨keys,moved⟩,fun prior =>
      (Resolved.unique prior moved.within ⟨moved.length,moved.values⟩).trans
        (Resolved.unique (earlier_filter prior) good.within ⟨good.length,good.values⟩).symm⟩
  refine ⟨?_,?_,?_,?_⟩
  · simpa [Resolved.widths,factors,Function.comp_def] using small
  · simpa [factors] using good.length
  · intro i r k v slot digit value
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ slot)
    obtain ⟨c,pick,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ value)
    obtain ⟨j,old,read,_⟩ := located i row k c atRow digit pick
    exact good.values i _ j c.label
      (by unfold factors; rw [List.getElem?_map,List.getElem?_map,atRow]; rfl)
      old (by simp [read])
  · intro i r k xs slot digit asks
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ slot)
    obtain ⟨c,pick,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ asks)
    obtain ⟨j,old,read,_⟩ := located i row k c atRow digit pick
    exact good.requests i _ j c.links
      (by unfold factors; rw [List.getElem?_map,List.getElem?_map,atRow]; rfl)
      old (by simp [read])

theorem extend_selection (keep : Candidate → Bool)
    (valid : Resolved.Valid base (factors (rows.map (List.filter keep))) js)
    (hit : choose (rows.map (List.filter keep)) js = some ts) :
    ∃ ks, Resolved.Valid base (factors rows) ks ∧ choose rows ks = some ts ∧
      goals rows ks = goals (rows.map (List.filter keep)) js := by
  obtain ⟨ks,selected,sameGoals,small,located,_⟩ := lift_digits keep hit
  exact ⟨ks,(transport keep valid small located).1,selected,sameGoals⟩

-- Reindex only the branch. Its operand digits still denote exactly
-- the same actual goal, head, and ordered names in the larger table.
private theorem redraw (keep : Candidate → Bool)
    {ks gs ds}
    (small : ChoiceTape.Within (rows.map List.length) ks)
    (located : Located keep rows js ks)
    (shown : Template.draw (table (rows.map (List.filter keep))) js ds = some (gs,ts)) :
    Template.draw (table rows) ks ds = some (gs,ts) := by
  induction rows generalizing ks js ds gs ts with
  | nil =>
    cases small
    cases js <;> cases ds <;> cases shown
    rfl
  | cons r rows ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      cases ds with
      | nil => contradiction
      | cons d ds =>
        cases small with
        | @cons k _ _ ks bound tail =>
          have chosen := List.getElem?_eq_getElem bound
          obtain ⟨_,first,slot,_⟩ := located 0 r k _ rfl rfl chosen
          cases first
          rw [List.map_cons,table,List.map_cons,Template.draw,List.getElem?_map,slot] at shown
          simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,
            Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at shown
          obtain ⟨term,render,gs,ts,rest,eq⟩ := shown
          have next := ih tail (fun i => located (i+1)) rest
          cases eq
          rw [table,List.map_cons,Template.draw,List.getElem?_map,chosen]
          simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,render]
          rw [show (rows.map fun row => row.map fun c => (c.actual,c.form)) = table rows from rfl,next]
          rfl

theorem extend_draw (keep : Candidate → Bool) {gs ds}
    (valid : Resolved.Valid base (factors (rows.map (List.filter keep))) js)
    (drawn : Template.draw (table (rows.map (List.filter keep))) js ds = some (gs,ts)) :
    ∃ ks, Resolved.Valid base (factors rows) ks ∧
      Template.draw (table rows) ks ds = some (gs,ts) := by
  obtain ⟨_,hit⟩ := can_open (rows:=rows.map (List.filter keep)) (js:=js) (by
    simpa [Resolved.widths,factors,Function.comp_def] using valid.choose_spec.within)
  obtain ⟨ks,_,_,small,located,_⟩ := lift_digits keep hit
  exact ⟨ks,(transport keep valid small located).1,redraw keep small located drawn⟩

-- Keep the same goals and port digits. Only selected branches
-- impose comparisons or observations in the larger rows.
theorem Target.guarded_ports {source path : String} (t : Target source path)
    (keep : Candidate → Bool) (wide : t.problem.tier.Wide t.problem.rows keep js) {gs ds}
    (valid : Resolved.Valid (Label.base t.problem.start) (factors (t.problem.rows.map (List.filter keep))) js)
    (met : Active (demands (t.problem.rows.map (List.filter keep))) js
      (Resolved.computed (Label.base t.problem.start) (factors (t.problem.rows.map (List.filter keep))) js))
    (seen : Observe.Holds (observations (t.problem.rows.map (List.filter keep))) js)
    (drawn : Template.draw (table (t.problem.rows.map (List.filter keep))) js ds = some (gs,ts)) :
    ∃ words, Record.check t.tape words = true ∧ t.decodePair words = some (gs,ts) := by
  obtain ⟨_,hit⟩ := can_open (rows:=t.problem.rows.map (List.filter keep)) (js:=js) (by
    simpa [Resolved.widths,factors,Function.comp_def] using valid.choose_spec.within)
  obtain ⟨ks,chosen,_,small,located,original⟩ := lift_digits keep hit
  obtain ⟨kept,same⟩ := transport keep valid small located
  apply t.complete_draw (js:=ks) _ (redraw keep small located drawn)
  refine restore_tier wide t.problem.lowered kept ?_ ?_ original
  · intro prior
    rw [t.problem.activation,same prior]
    exact guards_follow keep located met
  · rw [t.problem.watching]
    exact observations_follow keep chosen located seen

theorem Target.guarded_graph {source path dag : String} (t : Target source path)
    (keep : Candidate → Bool) (wide : t.problem.tier.Wide t.problem.rows keep js) {ds}
    (valid : Resolved.Valid (Label.base t.problem.start) (factors (t.problem.rows.map (List.filter keep))) js)
    (met : Active (demands (t.problem.rows.map (List.filter keep))) js
      (Resolved.computed (Label.base t.problem.start) (factors (t.problem.rows.map (List.filter keep))) js))
    (seen : Observe.Holds (observations (t.problem.rows.map (List.filter keep))) js)
    {roots : List LFRelative.Sequence.Root}
    (auth : authenticate t.s dag = some roots)
    (drawn : Template.draw (table (t.problem.rows.map (List.filter keep))) js ds =
      some (roots.map LFRelative.Sequence.Root.actual,roots.map LFRelative.Sequence.Root.term)) :
    ∃ words, t.project dag = some words := by
  obtain ⟨ws,ok,pair⟩ := t.guarded_ports keep wide valid met seen drawn
  exact ⟨ws,t.project_iff.mpr ⟨_,auth,ok,by simp [Target.decode,pair],by simp [Target.actuals,pair]⟩⟩

#print axioms Target.guarded_ports
#print axioms Target.guarded_graph

theorem Target.restricted_ports {source path : String} (t : Target source path)
    (keep : Candidate → Bool) (wide : t.problem.tier = .resolved) {gs ds}
    (valid : Resolved.Valid (Label.base t.problem.start) (factors (t.problem.rows.map (List.filter keep))) js)
    (drawn : Template.draw (table (t.problem.rows.map (List.filter keep))) js ds = some (gs,ts)) :
    ∃ words, Record.check t.tape words = true ∧ t.decodePair words = some (gs,ts) := by
  obtain ⟨ks,kept,shown⟩ := extend_draw keep valid drawn
  exact t.complete_draw (js:=ks) (by rw [wide]; exact kept) shown

theorem Target.restricted_port_graph {source path dag : String} (t : Target source path)
    (keep : Candidate → Bool) (wide : t.problem.tier = .resolved) {ds}
    (valid : Resolved.Valid (Label.base t.problem.start) (factors (t.problem.rows.map (List.filter keep))) js)
    {roots : List LFRelative.Sequence.Root}
    (auth : authenticate t.s dag = some roots)
    (drawn : Template.draw (table (t.problem.rows.map (List.filter keep))) js ds =
      some (roots.map LFRelative.Sequence.Root.actual,roots.map LFRelative.Sequence.Root.term)) :
    ∃ words, t.project dag = some words := by
  obtain ⟨ws,ok,pair⟩ := t.restricted_ports keep wide valid drawn
  exact ⟨ws,t.project_iff.mpr ⟨_,auth,ok,by simp [Target.decode,pair],by simp [Target.actuals,pair]⟩⟩

#print axioms extend_draw
#print axioms Target.restricted_ports
#print axioms Target.restricted_port_graph
theorem immediate_preserved
    (valid : Immediate.Valid base (factors (directRows rows)) js)
    (hit : choose (directRows rows) js = some ts) :
    ∃ ks, Resolved.Valid base (factors rows) ks ∧ choose rows ks = some ts ∧
      goals rows ks = goals (directRows rows) js := by
  exact extend_selection Candidate.direct (Immediate.valid valid) hit

theorem Target.direct_complete {source path : String} (t : Target source path)
    (wide : t.problem.tier = .resolved)
    (valid : Immediate.Valid (Label.base t.problem.start) (factors (directRows t.problem.rows)) js)
    (hit : choose (directRows t.problem.rows) js = some ts) :
    ∃ words, Record.check t.tape words = true ∧ t.decode words = some ts := by
  obtain ⟨_,kept,found,_⟩ := immediate_preserved valid hit
  exact t.complete (by rw [wide]; exact kept) found

theorem Target.restricted_graph {source path dag : String} (t : Target source path)
    (keep : Candidate → Bool) (wide : t.problem.tier = .resolved)
    (valid : Resolved.Valid (Label.base t.problem.start) (factors (t.problem.rows.map (List.filter keep))) js)
    {roots : List LFRelative.Sequence.Root}
    (auth : authenticate t.s dag = some roots)
    (hit : choose (t.problem.rows.map (List.filter keep)) js = some (roots.map LFRelative.Sequence.Root.term))
    (actual : goals (t.problem.rows.map (List.filter keep)) js = some (roots.map LFRelative.Sequence.Root.actual)) :
    ∃ words, t.project dag = some words := by
  obtain ⟨ks,kept,terms,selected⟩ := extend_selection keep valid hit
  obtain ⟨ws,ok,read,seen⟩ := t.completeAt (js:=ks) (by rw [wide]; exact kept)
  exact ⟨ws,t.project_iff.mpr ⟨_,auth,ok,read.trans terms,seen.trans (selected.trans actual)⟩⟩

theorem Target.direct_graph {source path dag : String} (t : Target source path)
    (wide : t.problem.tier = .resolved)
    (valid : Immediate.Valid (Label.base t.problem.start) (factors (directRows t.problem.rows)) js)
    {roots : List LFRelative.Sequence.Root}
    (auth : authenticate t.s dag = some roots)
    (hit : choose (directRows t.problem.rows) js = some (roots.map LFRelative.Sequence.Root.term))
    (actual : goals (directRows t.problem.rows) js = some (roots.map LFRelative.Sequence.Root.actual)) :
    ∃ words, t.project dag = some words := by
  exact t.restricted_graph Candidate.direct wide (Immediate.valid valid) auth hit actual

#print axioms Target.restricted_graph
#print axioms immediate_preserved
#print axioms Target.direct_complete
#print axioms Target.direct_graph
end No.LFSequencePlan
