import LFRelativeTape
import LFRelativeSupport
import LFRelativeSelectSound
import LFRelativeSound
import GoldValuesRecord

/- The decoded term fixes every private word. Conversely every choice
   admitted by the public rows and linear budget has a checked encoding.
   The statement concerns this compiled family of terms only. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Record (Plan values)
open Select (Pick)

-- A public suffix consumes no input words and no gate reads it.
private theorem checked_tail {a b : Plan} {ds ws : List Nat}
    (slots : b.slots = a.slots ++ ds.map some) (gates : b.gates = a.gates)
    (width : b.width = a.width) (small : ∀ d ∈ ds, d < 2^a.width)
    (room : ∀ g ∈ a.gates, ∀ j ∈ g.reads, j < a.slots.length) :
    Record.check b ws = true ↔ Record.check a ws = true := by
  have eq {xs : List Nat} (bind : Record.Binds a.slots ws xs) :
      Accept b.gates (values (xs ++ ds)) ↔ Accept a.gates (values xs) := by
    rw [gates]
    exact forall_congr' fun g => forall_congr' fun mem => congr_gate g fun i hit => by
      have lt := room g mem i hit
      rw [← bind.width] at lt
      simp [values,List.getElem?_append_left lt]
  have append {xs} (bind : Record.Binds a.slots ws xs) :
      Record.Binds b.slots ws (xs ++ ds) := by
    rw [slots]
    simpa only [List.append_nil] using PermutationTape.bind_append bind (PermutationTape.public_bind ds)
  rw [Record.check_iff,Record.check_iff]
  constructor
  · rintro ⟨cells,h,fit,ok⟩
    have tail := h
    rw [slots] at tail
    have count : ws.length = a.slots.count none := by
      have nil : (ds.map some).count none = 0 := List.count_eq_zero_of_not_mem (by simp)
      simpa [List.count_append,nil] using Compare.count tail
    have core := Compare.take_binding tail
    rw [← count,List.take_length] at core
    have same := h.unique (append core)
    rw [same] at ok
    refine ⟨_,core,⟨?_,?_⟩,(eq core).mp ok⟩
    · rw [← width]
      exact fun x mem => fit.1 _ (List.mem_of_mem_take mem)
    · rw [core.width]; exact room
  · rintro ⟨xs,h,fit,ok⟩
    refine ⟨_,append h,⟨?_,?_⟩,(eq h).mpr ok⟩
    · rw [width]
      exact List.forall_mem_append.mpr ⟨fit.1,small⟩
    · rw [gates,List.length_append]
      exact fun g mem i hit => Nat.lt_of_lt_of_le (fit.2 g mem i hit) (Nat.le_add_right ..)

theorem Framed.checked {base : Nat} {source path : String} {b : Select.Tape}
    (out : Framed base source path b) {n : Nat} {l : Select.Layout}
    (built : Select.build n l = some b) (tag : base + 1 < 2^256)
    (size : source.utf8ByteSize ≤ 262144) {ws : List Nat} :
    Record.check out.tape ws = true ↔ Record.check b.plan ws = true := by
  apply checked_tail (ds:=Tagged.frameData base source path) out.slots out.gates
    (out.width.trans (Select.width built).symm) _ (Select.limits built).2.2
  rw [Select.width built]
  exact Tagged.frame_bound base tag size path

#print axioms Framed.checked

private theorem certified_branch {s : Source} {bs : List Branch} {fuel rest : Nat} {b : Branch}
    (hit : certifyAll s bs fuel = some rest) (mem : b ∈ bs) :
    ∃ n m, Call.certify s b n = some m := by
  induction bs generalizing fuel with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨_,ok,tail⟩ := Option.bind_eq_some_iff.mp hit
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,_,ok⟩
    · exact ih tail later

-- A filter may change all the branch ordinals. Identify the witness by
-- the selected declaration, the chosen operands and the resulting term.
def Possible (s : Source) (bs : List Branch) (e : Raw) :=
  ∃ p, Select.Valid s.linear (layout bs) p ∧ instantiatePick s bs p = some e

private theorem readdress {s : Source} {bs cs : List Branch} {e : Raw}
    {p : Pick} {b : Branch} (slot : bs[p.branch]? = some b) (inside : b ∈ cs)
    (valid : Select.Valid s.linear (layout bs) p) (typed : instantiatePick s bs p = some e) :
    Possible s cs e := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp inside
  refine ⟨⟨i,p.choices⟩,?_,?_⟩
  · simpa only [Select.Valid,layout,List.getElem?_map,hit,slot] using valid
  · simpa only [instantiatePick,hit,slot] using typed

theorem possible_filter {s : Source} {bs : List Branch} {e : Raw} (keep : Branch → Bool)
    (needed : ∀ p b, Select.Valid s.linear (layout bs) p → bs[p.branch]? = some b → keep b) :
    Possible s (bs.filter keep) e ↔ Possible s bs e := by
  constructor
  · rintro ⟨p,valid,typed⟩
    obtain ⟨b,hit,_⟩ := Option.bind_eq_some_iff.mp typed
    have mem := List.mem_filter.mp (List.mem_of_getElem? hit)
    exact readdress hit mem.1 valid typed
  · rintro ⟨p,valid,typed⟩
    obtain ⟨b,hit,_⟩ := Option.bind_eq_some_iff.mp typed
    exact readdress hit
      (List.mem_filter.mpr ⟨List.mem_of_getElem? hit,needed p b valid hit⟩) valid typed

#print axioms possible_filter

-- Checking support on complete port rows preserves all admissible LF
-- terms. Bounds on catalog construction are separate from this law.
theorem support_filter (s : Source) (bs : List Branch) (e : Raw) :
    Possible s (bs.filter fun b => supported s.linear b.ports) e ↔ Possible s bs e :=
  possible_filter _ fun _ _ valid slot => supported_of_valid valid slot

-- Without a possible provider for a linear slot, no combination of
-- these checked operands can yield empty final usage.
theorem no_provider {s : Source} {b : Branch} {fuel left i : Nat}
    {js : List Nat} {xs : List Operand} (ok : Call.certify s b fuel = some left)
    (inside : i < s.linear) (missing : ∀ row ∈ b.ports, ∀ x ∈ row, i ∉ x.reads)
    (picked : Select.selected b.ports js = some xs) :
    ¬ ∃ u, s.signature.check s.goal
      (EventText.closeLams s.arity (Eliminators.apps (.atom b.head) (xs.map Operand.term))) = some u ∧
      Usage.run u [] = some [] := by
  rintro ⟨u,typed,used⟩
  obtain ⟨_,known,usage⟩ := Call.accounting ok picked
  cases Option.some.inj (typed.symm.trans known)
  obtain ⟨row,present,x,hit,read⟩ :=
    supported_covers (supported_of_pick picked (usage.mp used)) i inside
  exact missing row present x hit read

#print axioms support_filter
#print axioms no_provider

-- The typing and usage hypothesis is on the Raw term itself. There
-- is no requirement that an old assignment or ordinal still match.
theorem typed_filter {s : Source} {bs : List Branch} {e : Raw} {u : Usage.Flow}
    {fuel left : Nat} (certified : certifyAll s bs fuel = some left)
    (typed : s.signature.check s.goal e = some u) (used : Usage.run u [] = some []) :
    (∃ p, instantiatePick s (bs.filter fun b => supported s.linear b.ports) p = some e) ↔
      ∃ p, instantiatePick s bs p = some e := by
  constructor
  · rintro ⟨p,hit⟩
    obtain ⟨b,slot,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨i,original⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp (List.mem_of_getElem? slot)).1
    exact ⟨⟨i,p.choices⟩,by simpa only [instantiatePick,original,slot] using hit⟩
  · rintro ⟨p,hit⟩
    have actual := hit
    simp only [instantiatePick,Option.bind_eq_bind,Option.bind_eq_some_iff,
      pure,Option.some.injEq] at actual
    obtain ⟨b,slot,xs,picked,rfl⟩ := actual
    obtain ⟨_,_,ok⟩ := certified_branch certified (List.mem_of_getElem? slot)
    obtain ⟨_,check,usage⟩ := Call.accounting ok picked
    cases Option.some.inj (typed.symm.trans check)
    have valid : Select.Valid s.linear (layout bs) p :=
      ⟨_,_,(List.getElem?_map).trans (congrArg (Option.map _) slot),
        (selected_reads _ _).trans (congrArg (Option.map _) picked),usage.mp used⟩
    obtain ⟨new,_,same⟩ := (support_filter s bs _).mpr ⟨p,valid,hit⟩
    exact ⟨new,same⟩

#print axioms typed_filter

namespace Target
variable {source path dag full : String} (t : Target source path) {p : Pick} {ws : List Nat}
  {e : Raw}

theorem validSource : ValidSource t.s := LFRelative.validSource t.valid

theorem checked :
    Record.check t.tape ws = true ↔ Record.check t.block.plan ws = true :=
  Framed.checked (base:=3) (path:=path)
    ⟨t.tape,t.text,t.slots,t.gates,t.width,t.rendered,t.decoded⟩ t.built (by decide) t.size

private theorem certified_at {b : Branch} (atB : t.bs[p.branch]? = some b) :
    ∃ n m, Call.certify t.s b n = some m := by
  obtain ⟨_,yes⟩ := Option.isSome_iff_exists.mp t.certified
  exact certified_branch yes (List.mem_of_getElem? atB)

theorem realize (valid : Select.Valid t.s.linear (layout t.bs) p) :
    ∃ term, instantiatePick t.s t.bs p = some term ∧ Solution t term := by
  obtain ⟨ports,rs,found,picked,used⟩ := valid
  rw [layout,List.getElem?_map] at found
  obtain ⟨b,atB,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [selected_reads] at picked
  obtain ⟨xs,choice,rfl⟩ := Option.map_eq_some_iff.mp picked
  obtain ⟨_,_,good⟩ := t.certified_at atB
  have term : instantiatePick t.s t.bs p = some
      (EventText.closeLams t.s.arity (Eliminators.apps (.atom b.head) (xs.map Operand.term))) := by
    simp [instantiatePick,atB,choice]
  refine ⟨_,term,⟨p,?_,term⟩,Call.sound good choice used⟩
  exact ⟨_,_,(List.getElem?_map).trans found,(selected_reads _ _).trans picked,used⟩

theorem extract (ok : Record.check t.tape ws = true) :
    ∃ term, t.read ws = some term ∧ Solution t term := by
  have before := t.checked.mp ok
  obtain ⟨_,bind,fit,_⟩ := Record.check_iff.mp before
  have ready := Record.prepare_iff.mpr (And.intro bind fit)
  obtain ⟨valid,_⟩ := Select.sound t.built ready before
  obtain ⟨e,picked,typed⟩ := t.realize valid
  exact ⟨e,by simp [read,ready,picked],typed⟩

theorem sound (ok : Record.check t.tape ws = true) : ∃ term, Solution t term := by
  obtain ⟨e,_,solution⟩ := t.extract ok
  exact ⟨e,solution⟩

-- The compiler checked every operand in strict mode. For any actual
-- selection the graph checker therefore infers exactly that same flow,
-- even before we test linear usage. This implication is local to the
-- certified rows and does not assume that all graph terms are strict.
theorem accounting (term : instantiatePick t.s t.bs p = some e) :
    ∃ u, t.s.signature.check t.s.goal e = some u ∧
      t.s.signature.check t.s.goal e true = some u ∧
      (Usage.run u [] = some [] ↔ Select.Valid t.s.linear (layout t.bs) p) := by
  simp only [instantiatePick,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at term
  obtain ⟨b,atB,xs,choice,rfl⟩ := term
  obtain ⟨_,_,good⟩ := t.certified_at atB
  obtain ⟨flow,test,agree⟩ := Call.accounting good choice
  refine ⟨flow,test,Eliminators.Signature.check_expand test,?_⟩
  simp [agree,Select.Valid,layout,atB,selected_reads,choice]

theorem valid_iff (term : instantiatePick t.s t.bs p = some e) :
    Select.Valid t.s.linear (layout t.bs) p ↔
      ∃ u, t.s.signature.check t.s.goal e = some u ∧ Usage.run u [] = some [] := by
  obtain ⟨_,checked,_,run⟩ := t.accounting term
  simp [checked,run]

theorem complete (solution : Solution t e) :
    ∃ words, Record.check t.tape words = true ∧ t.read words = some e := by
  obtain ⟨p,valid,term⟩ := solution.picked
  obtain ⟨ws,_,_,ready,checked,same⟩ := Select.complete t.built valid
  exact ⟨ws,t.checked.mpr checked,by simp [read,ready,same,term]⟩

theorem represented :
    (∃ ws, Record.check t.tape ws = true) ↔ ∃ e, Solution t e := by
  constructor
  · rintro ⟨ws,pass⟩; exact t.sound pass
  · rintro ⟨e,solution⟩
    obtain ⟨ws,check,_⟩ := t.complete solution
    exact ⟨ws,check⟩

private theorem decoded_pick (ok : Record.check t.tape ws = true) (term : t.read ws = some e) :
    ∃ p, Select.Valid t.s.linear (layout t.bs) p ∧ instantiatePick t.s t.bs p = some e ∧
      t.block.encode p = some ws := by
  obtain ⟨cells,ready,chosen⟩ := Option.bind_eq_some_iff.mp term
  obtain ⟨valid,words⟩ := Select.sound t.built ready (t.checked.mp ok)
  exact ⟨_,valid,chosen,words⟩

theorem canonical (ok : Record.check t.tape ws = true) (term : t.read ws = some e) :
    (invert t.s t.bs e).bind t.block.encode = some ws := by
  obtain ⟨p,_,chosen,words⟩ := t.decoded_pick ok term
  rw [inverse t.distinct chosen,Option.bind_some,words]

theorem unique_words {other : List Nat}
    (ok : Record.check t.tape ws = true) (term : t.read ws = some e)
    (ok' : Record.check t.tape other = true) (term' : t.read other = some e) :
    ws = other :=
  Option.some.inj ((t.canonical ok term).symm.trans (t.canonical ok' term'))

private theorem projection (hit : project dag t.s t.bs t.left = some p) :
    verify t.code dag = true ∧ Select.Valid t.s.linear (layout t.bs) p ∧
    ∃ g, LFRelative.read t.s dag = some g ∧ instantiatePick t.s t.bs p = some g.term := by
  obtain ⟨yes,g,graph,_,shown⟩ := (project_iff t.parsed t.distinct t.valid).mp hit
  obtain ⟨s,h,u,cert⟩ := LFRelative.sound yes
  cases Option.some.inj ((parse_iff.mpr cert.parsed).symm.trans t.parsed)
  cases Option.some.inj (cert.decoded.symm.trans graph)
  obtain ⟨_,_,expanded,run⟩ := t.accounting shown
  cases Option.some.inj (cert.checked.symm.trans expanded)
  exact ⟨yes,run.mp cert.usage,_,graph,shown⟩

theorem inputs_iff : t.inputs dag = some ws ↔
    Record.check t.tape ws = true ∧ verify t.code dag = true ∧
    ∃ g, LFRelative.read t.s dag = some g ∧ t.read ws = some g.term := by
  simp only [inputs,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,
    pure,Option.some.injEq]
  constructor
  · rintro ⟨p,chosen,ys,encoded,_,checked,same⟩
    subst ys
    have yes : Record.check t.tape ws = true := by simpa using checked
    obtain ⟨pass,valid,g,decoded,raw⟩ := t.projection chosen
    obtain ⟨_,ready,_,same⟩ := (Select.exact_iff t.built).mpr ⟨valid,encoded⟩
    exact ⟨yes,pass,g,decoded,by simp [read,ready,same,raw]⟩
  · rintro ⟨checked,pass,g,decoded,term⟩
    obtain ⟨p,_,raw,encoded⟩ := t.decoded_pick checked term
    obtain ⟨_,strict,_⟩ := t.accounting raw
    have tags := no_term_binders decoded (Eliminators.Signature.check_plain strict)
    exact ⟨p,(project_iff t.parsed t.distinct t.valid).mpr ⟨pass,g,decoded,tags,raw⟩,
      ws,encoded,(),by simp [checked],rfl⟩

theorem record_iff : t.record dag = some full ↔
    ∃ ws, full = Compare.words ws ++ "\n" ∧ t.inputs dag = some ws := by
  constructor
  · intro ok
    obtain ⟨ws,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    exact ⟨ws,rfl,hit⟩
  · rintro ⟨ws,rfl,hit⟩
    have fixed := GoldValues.record t.decoded (t.inputs_iff.mp hit).1
    unfold GoldValues.render at fixed
    simp [record,hit,fixed,guard]

theorem exact_record (hit : t.record dag = some full) :
    ∃ g xs, LFRelative.read t.s dag = some g ∧ full = Compare.words xs ++ "\n" ∧
      Record.check t.tape xs = true ∧ t.read xs = some g.term ∧ Solution t g.term ∧
      verify t.code dag = true := by
  obtain ⟨xs,eq,inputs⟩ := t.record_iff.mp hit
  obtain ⟨pass,valid,g,graph,term⟩ := t.inputs_iff.mp inputs
  obtain ⟨_,actual,solution⟩ := t.extract pass
  cases Option.some.inj (term.symm.trans actual)
  exact ⟨g,xs,graph,eq,pass,term,solution,valid⟩

theorem opened (hit : t.record dag = some full) :
    ∃ g, LFRelative.read t.s dag = some g ∧ Solution t g.term ∧ verify t.code dag = true := by
  obtain ⟨g,_,graph,_,_,_,typed,valid⟩ := t.exact_record hit
  exact ⟨g,graph,typed,valid⟩

theorem produced (hit : t.record dag = some full) :
    ∃ xs, full = Compare.words xs ++ "\n" ∧ Record.check t.tape xs = true := by
  obtain ⟨_,xs,_,eq,ok,_⟩ := t.exact_record hit
  exact ⟨xs,eq,ok⟩

-- An authenticated graph opens exactly when the compiler represents
-- its actual caller. The equivalence keeps the erased operands intact.
theorem graph_iff :
    (∃ full, t.record dag = some full) ↔
      verify t.code dag = true ∧ ∃ g, LFRelative.read t.s dag = some g ∧ Solution t g.term := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨g,graph,typed,yes⟩ := t.opened hit
    exact ⟨yes,g,graph,typed⟩
  · rintro ⟨yes,g,graph,typed⟩
    obtain ⟨ws,pass,term⟩ := t.complete typed
    exact ⟨_,t.record_iff.mpr ⟨ws,rfl,t.inputs_iff.mpr ⟨pass,yes,g,graph,term⟩⟩⟩

theorem attributed {plan record : String} :
    t.link plan record (some dag) = true ↔
      plan = t.text ∧ ∃ ws, Boundary.record t.tape record = some ws ∧
        Record.check t.tape ws = true ∧ verify t.code dag = true ∧
        ∃ g, LFRelative.read t.s dag = some g ∧ t.read ws = some g.term := by
  simp only [link,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,inputs_iff]

theorem derivation (solution : Solution t e) :
    ∃ u, Derives t.s.signature e t.s.goal u ∧ Usage.run u [] = some [] := by
  obtain ⟨u,checked,usage⟩ := solution.checked
  exact ⟨u,derive checked,usage⟩

-- Recomputing the active branch numbers may change the assignment
-- layout. The represented terms are invariant under the support filter.
theorem supported_terms :
    Possible t.s (t.bs.filter fun b => supported t.s.linear b.ports) e ↔
      ∃ ws, Record.check t.tape ws = true ∧ t.read ws = some e := by
  rw [support_filter]
  constructor
  · rintro ⟨p,valid,term⟩
    exact t.complete ⟨⟨p,valid,term⟩,(t.valid_iff term).mp valid⟩
  · rintro ⟨ws,pass,term⟩
    obtain ⟨_,hit,solution⟩ := t.extract pass
    cases Option.some.inj (term.symm.trans hit)
    exact solution.picked

#print axioms supported_terms

#print axioms validSource
#print axioms checked
#print axioms accounting
#print axioms valid_iff
#print axioms realize
#print axioms extract
#print axioms sound
#print axioms complete
#print axioms represented
#print axioms canonical
#print axioms unique_words
#print axioms inputs_iff
#print axioms record_iff
#print axioms exact_record
#print axioms opened
#print axioms produced
#print axioms graph_iff
#print axioms attributed
#print axioms derivation
end Target
end No.LFRelative
