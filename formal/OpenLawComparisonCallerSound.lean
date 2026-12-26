import OpenLawComparisonCaller
import OpenLawComparisonSound

/- A rendered term names exactly the selected raw caller. A graph
   must additionally replay with its original alias rows and goal. -/
namespace No.OpenLaw.Related
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open OpenLawRoute (openRecord writeRecord linkRecord)
open EventText (closeLams)
open LFProducer.IndexedCaller (readProof read_render)
variable {snap : Snapshot} (v : Selected snap)
    {t : Target snap v.problem} {dag plan record text : String}

theorem Selected.source_caller (hit : v.showSource = .ok text) :
    ∃ body, readProof v.header text = some (closeLams v.problem.frame.binders.length body) ∧
      Certified v.problem body := by
  unfold showSource at hit
  cases issued : v.result with
  | incompatible => rw [issued] at hit; cases hit
  | direct b fixed valid made =>
    simp only [issued,bind,pure,Except.bind,Except.pure] at hit
    cases h : LFProducer.IndexedCaller.render v.header (closeLams v.problem.frame.binders.length b)
       <;> rw [h] at hit <;> cases hit
    exact ⟨b,(read_render h).1,(Problem.direct fixed valid made).1⟩
  | choices t =>
    simp only [issued] at hit
    cases h : t.solve <;> rw [h] at hit
    · cases hit
    obtain ⟨b,_,found,_,proof⟩ := t.sound (t.solved h)
    simp only [bind,pure,Except.bind,Except.pure,found] at hit
    cases g : LFProducer.IndexedCaller.render v.header (closeLams v.problem.frame.binders.length b)
       <;> rw [g] at hit <;> cases hit
    exact ⟨b,(read_render g).1,proof⟩

theorem Selected.record_caller (issued : v.target = some t) (hit : v.showRecord record = some text) :
    ∃ ws body, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true ∧
      t.decode ws = some (closeLams v.problem.frame.binders.length body) ∧
      readProof v.header text = some (closeLams v.problem.frame.binders.length body) ∧
      Certified v.problem body := by
  simp only [showRecord,openRecord,issued,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at hit
  obtain ⟨ws,h,raw,dec,shown⟩ := hit
  obtain ⟨_,values,_⟩ := Option.bind_eq_some_iff.mp dec
  obtain ⟨_,_,ok,_⟩ := Record.checkedValues_iff.mp values
  obtain ⟨body,_,back,_,proof⟩ := t.sound ok
  exact ⟨ws,body,h,ok,back,(read_render shown).1.trans (dec.symm.trans back),proof⟩

theorem Selected.link_iff (issued : v.target = some t) :
    v.link plan record none = true ↔ plan = t.text ∧
      ∃ ws, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true := by
  simp [link,linkRecord,issued,guard,Option.bind_eq_some_iff]

theorem Selected.graph_iff (issued : v.target = some t) :
    v.link plan record (some dag) = true ↔ plan = t.text ∧
      ∃ ws, Boundary.record t.tape record = some ws ∧ t.project dag = some ws := by
  simp [link,linkRecord,issued,guard,Option.bind_eq_some_iff]

-- Even when observations leave a choice, agreeing on the observed
-- projections alone is insufficient for this record-and-graph check.
theorem Selected.exact (issued : v.target = some t) (linked : v.link plan record (some dag) = true)
    (shown : v.showRecord record = some text) :
    v.link plan record none = true ∧ ∃ r : Reading v.problem.request dag,
      OpenLaw.read v.problem.request dag = some r ∧ readProof v.header text = some r.raw.term := by
  obtain ⟨same,_,found,projected⟩ := (v.graph_iff issued).mp linked
  obtain ⟨ws,_,ready,ok,caller,printed,_⟩ := v.record_caller issued shown
  cases Option.some.inj (found.symm.trans ready)
  obtain ⟨r,read,decoded⟩ := t.project_iff.mp projected
  exact ⟨(v.link_iff issued).mpr ⟨same,_,ready,ok⟩,r,read,printed.trans (caller.symm.trans decoded)⟩

theorem Selected.produced {graph} (issued : v.target = some t)
    (hit : v.values graph = .ok record) :
    v.link t.text record graph = true ∧ v.link t.text record none = true := by
  rw [values,issued] at hit
  cases graph with
  | none =>
    simp only at hit
    cases h : t.solve <;> rw [h] at hit
    · cases hit
    simp only [bind,pure,Except.bind,Except.pure] at hit
    rename_i ws
    cases g : writeRecord t.tape ws <;> rw [g] at hit <;> cases hit
    simp [writeRecord,guard,Option.bind_eq_some_iff] at g; obtain ⟨opened,rfl⟩ := g
    have ok := (v.link_iff issued).mpr ⟨rfl,ws,opened,t.solved h⟩
    exact ⟨ok,ok⟩
  | some dag =>
    simp only at hit
    cases h : t.project dag <;> rw [h] at hit
    · cases hit
    simp only [bind,pure,Except.bind,Except.pure] at hit
    rename_i ws
    cases g : writeRecord t.tape ws <;> rw [g] at hit <;> cases hit
    simp [writeRecord,guard,Option.bind_eq_some_iff] at g; obtain ⟨opened,rfl⟩ := g
    obtain ⟨_,_,_,ok⟩ := t.projected h
    exact ⟨(v.graph_iff issued).mpr ⟨rfl,ws,opened,h⟩,
      (v.link_iff issued).mpr ⟨rfl,ws,opened,ok⟩⟩

#print axioms Selected.source_caller
#print axioms Selected.record_caller
#print axioms Selected.produced
#print axioms Selected.exact
end No.OpenLaw.Related
