import OpenLawCaller
import OpenLawRouteSound

/- A rendered term names exactly the selected raw caller. A graph
   must additionally replay with its original alias rows and goal. -/
namespace No.OpenLawRoute
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open OpenLaw
open EventText (closeLams)
open LFProducer.IndexedCaller (readProof read_render)
variable {snap : Snapshot} (v : Selected snap)
    {t : Target snap v.recipe} {dag plan record text : String}

theorem Selected.source_caller (hit : v.showSource = some text) :
    ∃ body, readProof v.header text = some (closeLams v.laws.frame.binders.length body) ∧
      v.recipe.menu.Allows body ∧ Certified v.laws body := by
  obtain ⟨body,found,allowed,typed⟩ := v.constructive
  rw [showSource,found] at hit
  exact ⟨body,(read_render hit).1,allowed,typed⟩

theorem Selected.record_caller (issued : v.target = some t) (hit : v.showRecord record = some text) :
    ∃ ws body, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true ∧
      t.decode ws = some (closeLams v.laws.frame.binders.length body) ∧
      readProof v.header text = some (closeLams v.laws.frame.binders.length body) ∧
      Certified v.laws body := by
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
      ∃ ws, Boundary.record t.tape record = some ws ∧ v.project dag = some ws := by
  simp [link,linkRecord,issued,guard,Option.bind_eq_some_iff]

-- Even when observations leave a choice, agreeing on the observed
-- projections alone is insufficient for this record-and-graph check.
theorem Selected.exact (issued : v.target = some t) (linked : v.link plan record (some dag) = true)
    (shown : v.showRecord record = some text) :
    v.link plan record none = true ∧ ∃ r : Reading v.laws.request dag,
      OpenLaw.read v.laws.request dag = some r ∧ readProof v.header text = some r.raw.term := by
  obtain ⟨same,_,found,projected⟩ := (v.graph_iff issued).mp linked
  obtain ⟨ws,_,ready,ok,caller,printed,_⟩ := v.record_caller issued shown
  cases Option.some.inj (found.symm.trans ready)
  obtain ⟨r,read,decoded⟩ := (v.project_iff issued).mp projected
  exact ⟨(v.link_iff issued).mpr ⟨same,_,ready,ok⟩,r,read,printed.trans (caller.symm.trans decoded)⟩

theorem Selected.produced {graph} (issued : v.target = some t)
    (hit : v.values graph = some record) :
    v.link t.text record graph = true ∧ v.link t.text record none = true := by
  cases graph <;> simp [values,writeRecord,issued,guard,Option.bind_eq_some_iff] at hit
  · obtain ⟨opened,rfl⟩ := hit
    have ok := (v.link_iff issued).mpr ⟨rfl,_,opened,t.first_checked⟩
    exact ⟨ok,ok⟩
  · obtain ⟨ws,chosen,opened,rfl⟩ := hit
    obtain ⟨_,_,_,_,_,ok,_⟩ := v.projected issued chosen
    exact ⟨(v.graph_iff issued).mpr ⟨rfl,_,opened,chosen⟩,
      (v.link_iff issued).mpr ⟨rfl,_,opened,ok⟩⟩

#print axioms Selected.source_caller
#print axioms Selected.record_caller
#print axioms Selected.produced
#print axioms Selected.exact
end No.OpenLawRoute
