import OpenLawTemplateTargetSound
import OpenLawComparisonCaller
import OpenLawComparisonSound

/- A rendered term names exactly the selected raw caller. A graph
   must additionally replay with its original alias rows and goal. -/
namespace No.OpenLaw
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open OpenLawRoute (openRecord writeRecord linkRecord)
open EventText (closeLams)
open LFProducer.IndexedCaller (readProof read_render render)

namespace Writer
variable {t : Writer} {q : Request} {n : Nat} {cert : Explicit.Raw → Prop}
  {header : EventText.Header} {dag plan record text : String}

structure Verified (t : Writer) (q : Request) (n : Nat) (cert : Explicit.Raw → Prop) : Prop where
  solved : ∀ {ws}, t.solve () = .ok ws → Record.check t.tape ws = true
  checked : ∀ {ws x}, t.decode ws = some x → Record.check t.tape ws = true
  sound : ∀ {ws}, Record.check t.tape ws = true →
    ∃ b, t.decode ws = some (closeLams n b) ∧ cert b
  projected : ∀ {dag ws}, t.project dag = some ws →
    ∃ r : Reading q dag, OpenLaw.read q dag = some r ∧ t.decode ws = some r.raw.term

variable (h : Verified t q n cert)

theorem direct {b diagnostic}
    (hit : source header (some b) diagnostic none = .ok text) :
    readProof header text = some b := by
  simp only [source,bind,pure,Except.bind,Except.pure] at hit
  cases shown : render header b <;> rw [shown] at hit <;> cases hit
  exact (read_render shown).1

include h in
theorem Verified.source_caller {b diagnostic}
    (hit : source header b diagnostic (some t) = .ok text) :
    ∃ body, readProof header text = some (closeLams n body) ∧ cert body := by
  simp only [source] at hit
  cases g : t.solve () <;> rw [g] at hit
  · cases hit
  obtain ⟨body,found,valid⟩ := h.sound (h.solved g)
  simp only [bind,pure,Except.bind,Except.pure,found] at hit
  cases shown : render header (closeLams n body) <;> rw [shown] at hit <;> cases hit
  exact ⟨body,(read_render shown).1,valid⟩

include h in
theorem Verified.record_caller (hit : t.showRecord header record = some text) :
    ∃ ws body, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true ∧
      t.decode ws = some (closeLams n body) ∧
      readProof header text = some (closeLams n body) ∧ cert body := by
  simp only [showRecord,openRecord,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨ws,opened,raw,dec,shown⟩ := hit
  have ok := h.checked dec
  obtain ⟨body,back,proof⟩ := h.sound ok
  exact ⟨ws,body,opened,ok,back,(read_render shown).1.trans (dec.symm.trans back),proof⟩

theorem link_iff :
    t.link plan record none = some true ↔ plan = t.text ∧
      ∃ ws, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true := by
  simp [link,linkRecord,guard,Option.bind_eq_some_iff]

theorem graph_iff :
    t.link plan record (some dag) = some true ↔ plan = t.text ∧
      ∃ ws, Boundary.record t.tape record = some ws ∧ t.project dag = some ws := by
  simp [link,linkRecord,guard,Option.bind_eq_some_iff]

-- Linking a supplied graph compares the whole original caller, even
-- when the public equations only observe its first projection.
include h in
theorem Verified.exact (linked : t.link plan record (some dag) = some true)
    (shown : t.showRecord header record = some text) :
    t.link plan record none = some true ∧ ∃ r : Reading q dag,
      OpenLaw.read q dag = some r ∧ readProof header text = some r.raw.term := by
  obtain ⟨same,_,found,projected⟩ := graph_iff.mp linked
  obtain ⟨ws,_,ready,ok,caller,printed,_⟩ := h.record_caller shown
  cases Option.some.inj (found.symm.trans ready)
  obtain ⟨r,read,decoded⟩ := h.projected projected
  exact ⟨link_iff.mpr ⟨same,_,ready,ok⟩,r,read,printed.trans (caller.symm.trans decoded)⟩

include h in
theorem Verified.produced {graph} (hit : t.values graph = .ok record) :
    t.link t.text record graph = some true ∧ t.link t.text record none = some true := by
  unfold values at hit
  cases graph with
  | none =>
    simp only at hit
    cases g : t.solve () <;> rw [g] at hit
    · cases hit
    simp only [bind,pure,Except.bind,Except.pure] at hit
    rename_i ws
    cases e : writeRecord t.tape ws <;> rw [e] at hit <;> cases hit
    simp [writeRecord,guard,Option.bind_eq_some_iff] at e
    obtain ⟨opened,rfl⟩ := e
    have ok := (link_iff (t:=t)).mpr ⟨rfl,ws,opened,h.solved g⟩
    exact ⟨ok,ok⟩
  | some dag =>
    simp only at hit
    cases g : t.project dag <;> rw [g] at hit
    · cases hit
    simp only [bind,pure,Except.bind,Except.pure] at hit
    rename_i ws
    cases e : writeRecord t.tape ws <;> rw [e] at hit <;> cases hit
    simp [writeRecord,guard,Option.bind_eq_some_iff] at e
    obtain ⟨opened,rfl⟩ := e
    obtain ⟨_,_,decoded⟩ := h.projected g
    exact ⟨graph_iff.mpr ⟨rfl,ws,opened,g⟩,link_iff.mpr ⟨rfl,ws,opened,h.checked decoded⟩⟩

end Writer

namespace Related
variable {snap : Snapshot} (v : Selected snap)
    {t : Target snap v.problem} {dag plan record text : String}

theorem Target.verified {src} {p : Problem src} (t : Target snap p) :
    Writer.Verified t.writer p.request p.frame.binders.length (Certified p) := by
  refine ⟨fun hit => t.solved hit,fun hit => t.decode_checked hit,?_,fun hit => t.project_iff.mp hit⟩
  intro ws ok
  obtain ⟨b,_,read,_,proof⟩ := t.sound ok
  exact ⟨b,read,proof⟩

theorem Selected.source_caller (hit : v.showSource = .ok text) :
    ∃ body, readProof v.header text = some (closeLams v.problem.frame.binders.length body) ∧
      Certified v.problem body := by
  simp only [showSource,publicCaller,target] at hit
  cases issued : v.result with
  | incompatible => rw [issued] at hit; cases hit
  | direct b fixed valid made =>
    rw [issued] at hit
    exact ⟨b,Writer.direct hit,(Problem.direct fixed valid made).1⟩
  | choices t =>
    rw [issued] at hit
    exact t.verified.source_caller hit

theorem Selected.record_caller (issued : v.target = some t) (hit : v.showRecord record = some text) :
    ∃ ws body, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true ∧
      t.decode ws = some (closeLams v.problem.frame.binders.length body) ∧
      readProof v.header text = some (closeLams v.problem.frame.binders.length body) ∧
      Certified v.problem body := by
  rw [showRecord,issued] at hit
  exact t.verified.record_caller hit

theorem Selected.link_iff (issued : v.target = some t) :
    v.link plan record none = true ↔ plan = t.text ∧
      ∃ ws, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true := by
  simp only [link,issued,Option.bind_some,beq_iff_eq]
  exact Writer.link_iff

theorem Selected.graph_iff (issued : v.target = some t) :
    v.link plan record (some dag) = true ↔ plan = t.text ∧
      ∃ ws, Boundary.record t.tape record = some ws ∧ t.project dag = some ws := by
  simp only [link,issued,Option.bind_some,beq_iff_eq]
  exact Writer.graph_iff

theorem Selected.exact (issued : v.target = some t) (linked : v.link plan record (some dag) = true)
    (shown : v.showRecord record = some text) :
    v.link plan record none = true ∧ ∃ r : Reading v.problem.request dag,
      OpenLaw.read v.problem.request dag = some r ∧ readProof v.header text = some r.raw.term := by
  rw [showRecord,issued] at shown
  simp only [link,issued,Option.bind_some,beq_iff_eq] at linked ⊢
  exact t.verified.exact linked shown

theorem Selected.produced {graph} (issued : v.target = some t)
    (hit : v.values graph = .ok record) :
    v.link t.text record graph = true ∧ v.link t.text record none = true := by
  rw [values,issued] at hit
  simp only [link,issued,Option.bind_some,beq_iff_eq]
  exact t.verified.produced hit

#print axioms Selected.source_caller
#print axioms Selected.record_caller
#print axioms Selected.produced
#print axioms Selected.exact
end Related

namespace Template
variable {snap : Snapshot} (v : Selected snap)
    {t : Target snap v.problem} {dag plan record text : String}

theorem Target.verified {src} {p : Problem src} (t : Target snap p) :
    Writer.Verified t.writer p.request p.frame.binders.length (Certified p) := by
  refine ⟨fun hit => t.solved hit,fun hit => t.decode_checked hit,?_,fun hit => t.project_iff.mp hit⟩
  intro ws ok
  obtain ⟨b,_,read,_,proof⟩ := t.sound ok
  exact ⟨b,read,proof⟩

theorem Selected.source_caller (hit : v.showSource = .ok text) :
    ∃ body, readProof v.header text = some (closeLams v.problem.frame.binders.length body) ∧
      Certified v.problem body := by
  simp only [showSource,publicCaller,target] at hit
  cases issued : v.result with
  | incompatible => rw [issued] at hit; cases hit
  | direct b f _ ready ok made =>
    rw [issued] at hit
    exact ⟨b,Writer.direct hit,(f.direct ready ok made).1⟩
  | choices t =>
    rw [issued] at hit
    exact t.verified.source_caller hit

theorem Selected.record_caller (issued : v.target = some t) (hit : v.showRecord record = some text) :
    ∃ ws body, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true ∧
      t.decode ws = some (closeLams v.problem.frame.binders.length body) ∧
      readProof v.header text = some (closeLams v.problem.frame.binders.length body) ∧
      Certified v.problem body := by
  rw [showRecord,issued] at hit
  exact t.verified.record_caller hit

theorem Selected.link_iff (issued : v.target = some t) :
    v.link plan record none = true ↔ plan = t.text ∧
      ∃ ws, Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true := by
  simp only [link,issued,Option.bind_some,beq_iff_eq]
  exact Writer.link_iff

theorem Selected.graph_iff (issued : v.target = some t) :
    v.link plan record (some dag) = true ↔ plan = t.text ∧
      ∃ ws, Boundary.record t.tape record = some ws ∧ t.project dag = some ws := by
  simp only [link,issued,Option.bind_some,beq_iff_eq]
  exact Writer.graph_iff

theorem Selected.exact (issued : v.target = some t) (linked : v.link plan record (some dag) = true)
    (shown : v.showRecord record = some text) :
    v.link plan record none = true ∧ ∃ r : Reading v.problem.request dag,
      OpenLaw.read v.problem.request dag = some r ∧ readProof v.header text = some r.raw.term := by
  rw [showRecord,issued] at shown
  simp only [link,issued,Option.bind_some,beq_iff_eq] at linked ⊢
  exact t.verified.exact linked shown

theorem Selected.produced {graph} (issued : v.target = some t)
    (hit : v.values graph = .ok record) :
    v.link t.text record graph = true ∧ v.link t.text record none = true := by
  rw [values,issued] at hit
  simp only [link,issued,Option.bind_some,beq_iff_eq]
  exact t.verified.produced hit

#print axioms Selected.source_caller
#print axioms Selected.record_caller
#print axioms Selected.produced
#print axioms Selected.exact

theorem Selected.same (v : Selected snap) {t : Target snap v.problem} {other : Snapshot} (w : Selected other)
    {u : Target other w.problem} (left : v.target = some t) (right : w.target = some u)
    (identical : t.text = u.text) :
    snap = other ∧ HEq v w ∧ HEq t u := by
  cases OpenLawRoute.source_of_text recoverSource t.decoded u.decoded t.source u.source identical
  cases v.unique w
  cases Option.some.inj (left.symm.trans right)
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

#print axioms Selected.same
end Template
end No.OpenLaw
