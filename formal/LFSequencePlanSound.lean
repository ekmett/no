import PlanLayout
import LFSequencePlan
import LFSequenceRowsSound
import ChoiceResolvedSound

/- Successful arithmetic replay recovers all the selected bodies
   before any LF claims are made. Conversely, every feasible selection
   has an exact record. Graph linkage compares the bodies as written. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative.Sequence (Schedule Root)
open Tier (lower_complete lower_exact lower_prefix)
open Explicit (Raw)

variable {source path code dag : String} {s : Schedule}
    {words js cells : List Nat} {roots : List Root} {ts : List Raw}

theorem authenticate_ok (ok : authenticate s dag = some roots)
    (parsed : LFRelative.Sequence.bindings code = some s) :
    ∃ us, LFRelative.Sequence.Certificate code dag s roots us := by
  unfold authenticate at ok
  obtain ⟨rs,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases hit : LFRelative.Sequence.derive s rs with
  | error err => rw [hit] at rest; contradiction
  | ok result =>
    obtain ⟨us,n⟩ := result
    simp [hit,Except.toOption,guard,Option.bind_eq_some_iff] at rest
    obtain ⟨paid,rfl⟩ := rest
    exact ⟨us,LFRelative.Sequence.parse_iff.mp (LFRelative.Sequence.bindings_iff.mp parsed).1,read,LFRelative.Sequence.authenticated read,
      (LFRelative.Sequence.derive_ok hit).2,by simpa [LFRelative.Sequence.paid,List.all_eq_true] using paid⟩

namespace Target
variable (t : Target source path)

theorem exact_record : t.block.encode js = some words ↔ ∃ cells,
    Record.prepare t.tape words = some cells ∧ Record.check t.tape words = true ∧
    t.block.decode (Record.values cells) = js := by
  rw [t.layout]
  exact ChoiceRelation.framed_exact_iff t.built
    (LFRelative.Tagged.frame_bound 13 (by decide) t.sourceSize path)

theorem solved (ok : t.solve = .ok words) : Record.check t.tape words = true := by
  unfold solve at ok
  split at ok <;> try contradiction
  rename_i js _ _
  cases hit : t.block.encode js <;> rw [hit] at ok <;> try contradiction
  cases ok
  exact ((t.exact_record.mp hit).choose_spec).2.1

theorem received (ok : Record.check t.tape words = true) :
    ∃ js, t.problem.tier.Valid (t.problem.start+3) (factors t.problem.rows) js ∧
      t.block.encode (t.problem.reduced.lift js) = some words ∧
      t.decode words = choose t.problem.rows js := by
  obtain ⟨xs,b,r,_⟩ := Record.check_iff.mp ok
  have ready := Record.prepare_iff.mpr ⟨b,r⟩
  have encoded := (t.exact_record.mpr ⟨xs,ready,ok,rfl⟩)
  have valid := (ChoiceRelation.encode_iff t.built).mp (Option.isSome_iff_exists.mpr ⟨_,encoded⟩)
  have proof := (lower_exact t.problem.lowered).mp valid
  simp only [factors,List.length_map] at proof
  exact ⟨_,proof.1,by rw [proof.2]; exact encoded,by simp [decode,ready]⟩

theorem answers (ok : Record.check t.tape words = true) :
    ∃ ts, t.decode words = some ts ∧ Answers t.s t.problem.start ts := by
  obtain ⟨js,valid,_,same⟩ := t.received ok
  obtain ⟨ts,hit⟩ := can_open (rows:=t.problem.rows) (js:=js) (by
    simpa [ChoiceRelation.Resolved.widths,factors,Function.comp_def] using (Tier.valid valid).choose_spec.within)
  exact ⟨ts,same.trans hit,t.problem.answers (Tier.valid valid) hit⟩

theorem sound (ok : Record.check t.tape words = true) : Established t.s :=
  ⟨_,_,(t.answers ok).choose_spec.2⟩

theorem complete (valid : t.problem.tier.Valid (t.problem.start+3) (factors t.problem.rows) js)
    (opened : choose t.problem.rows js = some ts) :
    ∃ ws, Record.check t.tape ws = true ∧ t.decode ws = some ts := by
  obtain ⟨full,short⟩ := lower_complete t.problem.lowered valid
  obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp ((ChoiceRelation.encode_iff t.built).mpr full)
  obtain ⟨xs,bind,ok,same⟩ := t.exact_record.mp hit
  simp only [factors,List.length_map] at short
  exact ⟨ws,ok,by simp [decode,bind,same,short,opened]⟩

theorem canonical (ok : Record.check t.tape words = true)
    (display : t.decode words = some ts) : ∃ js,
    positions t.problem.rows ts = some js ∧ t.block.encode (t.problem.reduced.lift js) = some words := by
  obtain ⟨js,_,enc,choose⟩ := t.received ok
  exact ⟨js,t.problem.position.mpr (choose.symm.trans display),enc⟩

theorem unique {other : List Nat} (ok : Record.check t.tape words = true)
    (valid : Record.check t.tape other = true) (same : t.decode words = t.decode other) :
    words = other := by
  obtain ⟨ts,hit,_⟩ := t.answers ok
  obtain ⟨j,h,a⟩ := t.canonical ok hit
  obtain ⟨k,g,b⟩ := t.canonical valid (same.symm.trans hit)
  grind

theorem project_iff : t.project dag = some words ↔
    ∃ roots, authenticate t.s dag = some roots ∧ Record.check t.tape words = true ∧
      t.decode words = some (roots.map Root.term) := by
  simp [project,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨roots,read,js,pos,enc⟩
    obtain ⟨xs,bind,ok,same⟩ := t.exact_record.mp enc
    have choose := t.problem.position.mp pos
    have len := (chosen_size choose).2
    have first : (t.problem.reduced.lift js).take t.problem.rows.length = js := by
      have count : js.length = (factors t.problem.rows).length := by simp [factors,len]
      simpa [factors] using lower_prefix t.problem.lowered count
    exact ⟨roots,read,ok,by simp [decode,bind,same,first,choose]⟩
  · rintro ⟨roots,read,ok,same⟩
    exact ⟨roots,read,t.canonical ok same⟩

theorem projected (ok : t.project dag = some words) : Record.check t.tape words = true :=
  (t.project_iff.mp ok).choose_spec.2.1

theorem supplied (ok : t.project dag = some words) :
    ∃ roots us, LFRelative.Sequence.Certificate t.code dag t.s roots us ∧
      t.decode words = some (roots.map Root.term) := by
  obtain ⟨rs,hit,_,same⟩ := t.project_iff.mp ok
  obtain ⟨us,auth⟩ := authenticate_ok hit t.parsed
  exact ⟨_,_,auth,same⟩

theorem chosen : target source path = some t := by
  obtain ⟨_,_,_,_,limit,_⟩ := TextRecord.decoded_layout t.decoded
  have room : t.block.plan.slots.length + ((source.utf8ByteSize+30)/31 + 2) ≤ 4096 := by
    rw [t.layout] at limit
    change (t.block.plan.slots ++ LFRelative.Tagged.frame 13 source path).length ≤ 4096 at limit
    rwa [List.length_append,LFRelative.Tagged.frame_length] at limit
  have frame : (source.utf8ByteSize+30)/31 + 2 ≤ 4096 :=
    Nat.le_trans (Nat.le_add_left ..) room
  unfold target select
  split
  · rename_i err
    rw [t.loaded] at err; contradiction
  rename_i code loaded
  cases Except.ok.inj (t.loaded.symm.trans loaded)
  split
  · rename_i miss; rw [t.parsed] at miss; contradiction
  rename_i s parsed
  cases Option.some.inj (t.parsed.symm.trans parsed)
  simp [publish,t.sourceSize,guard,frame,Option.bind_eq_some_iff]
  refine ⟨t.problem,t.compiled,t.block,t.built,room,t.built,?_⟩
  have decoded := t.decoded
  rw [t.rendered,t.layout] at decoded
  rw [dif_pos decoded]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_,rfl,_⟩ := t
  rfl

theorem linked {plan record : String} {graph : Option String} :
    t.link plan record graph = true ↔ plan = t.text ∧ ∃ ws,
      Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true ∧
      ∀ g, graph = some g → t.project g = some ws := by
  unfold link
  cases graph <;> cases h : Boundary.record t.tape record <;> simp
  intro _ hit
  exact t.projected hit

#print axioms chosen
#print axioms answers
#print axioms sound
#print axioms exact_record
#print axioms complete
#print axioms projected
#print axioms solved
#print axioms supplied
#print axioms linked
#print axioms unique
end Target
open ChoiceRelation

variable {rows : List Row} {ts : List Raw} {js : List Nat} {base : Nat}

-- Adding alternatives can move a digit. Locate the original
-- occurrence in its containing row and keep the entire candidate,
-- including all requirements on earlier occurrences.
private theorem lift_digits (hit : choose (directRows rows) js = some ts) :
    ∃ ks, choose rows ks = some ts ∧ ChoiceTape.Within (rows.map List.length) ks ∧
      ∀ (i : Nat) (r : Row) (k : Nat) (c : Candidate), rows[i]? = some r → ks[i]? = some k → r[k]? = some c →
        ∃ j, js[i]? = some j ∧ (r.filter Candidate.direct)[j]? = some c := by
  induction rows generalizing js ts with
  | nil =>
    cases js <;> cases hit
    exact ⟨[],rfl,.nil,by simp⟩
  | cons r rs ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      rw [directRows,List.map_cons,choose] at hit
      simp [Option.bind_eq_some_iff] at hit
      obtain ⟨c,read,rest,next,rfl⟩ := hit
      obtain ⟨ks,chooseTail,small,located⟩ := ih next
      obtain ⟨k,pos⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp (List.mem_of_getElem? read)).1
      refine ⟨k::ks,by simp [choose,pos,chooseTail],
        .cons (List.getElem?_eq_some_iff.mp pos).choose small,?_⟩
      rintro (_|i) row l d slot digit sel
      · cases slot; cases digit; cases Option.some.inj (pos.symm.trans sel)
        exact ⟨j,rfl,read⟩
      exact located i row l d slot digit sel

theorem immediate_preserved
    (valid : Immediate.Valid base (factors (directRows rows)) js)
    (hit : choose (directRows rows) js = some ts) :
    ∃ ks, Resolved.Valid base (factors rows) ks ∧ choose rows ks = some ts := by
  obtain ⟨keys,good⟩ := Immediate.valid valid
  obtain ⟨ks,selected,small,located⟩ := lift_digits hit
  refine ⟨ks,⟨keys,?_,?_,?_,?_⟩,selected⟩
  · simpa [Resolved.widths,factors,Function.comp_def] using small
  · simpa [factors,directRows] using good.length
  · intro i r k v slot digit value
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ slot)
    obtain ⟨c,pick,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ value)
    obtain ⟨j,old,read⟩ := located i row k c atRow digit pick
    exact good.values i _ j c.label
      (by unfold factors directRows; rw [List.getElem?_map,List.getElem?_map,atRow]; rfl)
      old (by simp [read])
  · intro i r k xs slot digit asks
    obtain ⟨row,atRow,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ slot)
    obtain ⟨c,pick,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ asks)
    obtain ⟨j,old,read⟩ := located i row k c atRow digit pick
    exact good.requests i _ j c.needs
      (by unfold factors directRows; rw [List.getElem?_map,List.getElem?_map,atRow]; rfl)
      old (by simp [read])

theorem Target.direct_complete {source path : String} (t : Target source path)
    (wide : t.problem.tier = .resolved)
    (valid : Immediate.Valid (t.problem.start+3) (factors (directRows t.problem.rows)) js)
    (hit : choose (directRows t.problem.rows) js = some ts) :
    ∃ words, Record.check t.tape words = true ∧ t.decode words = some ts := by
  obtain ⟨_,kept,found⟩ := immediate_preserved valid hit
  exact t.complete (by rw [wide]; exact kept) found

theorem Target.direct_graph {source path dag : String} (t : Target source path)
    (wide : t.problem.tier = .resolved)
    (valid : Immediate.Valid (t.problem.start+3) (factors (directRows t.problem.rows)) js)
    {roots : List LFRelative.Sequence.Root}
    (auth : authenticate t.s dag = some roots)
    (hit : choose (directRows t.problem.rows) js = some (roots.map LFRelative.Sequence.Root.term)) :
    ∃ words, t.project dag = some words := by
  obtain ⟨ws,ok,read⟩ := t.direct_complete wide valid hit
  exact ⟨ws,t.project_iff.mpr ⟨_,auth,ok,read⟩⟩

#print axioms immediate_preserved
#print axioms Target.direct_complete
#print axioms Target.direct_graph
end No.LFSequencePlan
