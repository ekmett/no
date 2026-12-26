import ModuleProof
import ClassReadbackSound
import ModuleSearchSound
import RefinedProofSound

namespace No.ModuleProof
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target linkText)
variable {snap : Snapshot} {t : Target snap} {record out : String}

def Dispatch (t : Target snap) :=
  (∃ c, t.front = .classes c) ∨ (∃ g, t.front = .grouped g)

private theorem printed {value : Option String} :
    value.elim (.error Failure.display) Except.ok = .ok out ↔ value = some out := by
  cases value <;> simp

private theorem dispatch (h : Dispatch t) (ws : List Nat) :
    render t ws = ClassReadback.render t ws := by
  unfold render
  split
  · rename_i hr
    rcases h with ⟨_,f⟩|⟨_,f⟩ <;> rw [f] at hr <;> contradiction
  rfl

private theorem refined {r} (h : t.front = .refined r) (ws : List Nat) :
    render t ws = RefinedReadback.render t r h ws := by
  unfold render
  split
  · rename_i other front
    cases ModuleApplications.Front.refined.inj (h.symm.trans front)
    rfl
  · rename_i absent
    exact (absent _ h).elim

-- On a refinement the two command forms print the original LF text.
theorem refined_source {r} (built : target snap = some t) (h : t.front = .refined r) :
    fromSource snap = .ok out ↔ RefinedProof.fromSource snap = .ok out := by
  rw [fromSource,fromSolution.eq_def,ModuleSearch.refined built h,RefinedProof.fromSource]
  cases RefinedSourceSolve.solve snap with
  | error why => simp [Except.map]
  | ok s =>
    simp only [Except.map,ModuleSearch.ofRefined,refined s.front]
    cases RefinedReadback.render s.t s.r s.front s.words <;> simp

theorem refined_record {r} (built : target snap = some t) (h : t.front = .refined r) :
    fromRecord snap record = .ok out ↔ RefinedProof.fromRecord snap record = .ok out := by
  rw [RefinedProof.fromRecord_iff built h]
  simp only [fromRecord,fromRecordAt,built,h]
  cases Boundary.record t.tape record <;> simp [printed,refined h]

theorem fromRecord_iff (built : target snap = some t) (h : Dispatch t) :
    fromRecord snap record = .ok out ↔
      ∃ ws, Boundary.record t.tape record = some ws ∧ ClassReadback.render t ws = some out := by
  simp only [fromRecord,fromRecordAt,built]
  split
  · rename_i ordinary
    rcases h with ⟨_,f⟩|⟨_,f⟩ <;> rw [f] at ordinary <;> contradiction
  · cases Boundary.record t.tape record <;> simp [printed,dispatch h]

theorem source_record (s : ModuleSearch.Solution snap) (h : Dispatch s.t) :
    fromSource snap = fromRecord snap s.text := by
  simp only [fromSource,fromSolution,s.chosen,fromRecord,fromRecordAt,s.compiled,s.record]
  split
  · rename_i ordinary
    rcases h with ⟨_,f⟩|⟨_,f⟩ <;> rw [f] at ordinary <;> contradiction
  rfl

-- A graph, when supplied separately to the linker, must account for
-- exactly the same words. A compact record reconstructing the same
-- words gives the identical output.
theorem exact_record (built : target snap = some t) (h : Dispatch t)
    (hit : fromRecord snap record = .ok out) :
    linkText snap t.text record = true ∧
      ∃ ws e, Boundary.record t.tape record = some ws ∧
        ClassReadback.interpret t out = some e ∧ ClassReadback.Caller t ws e ∧
        ∀ dag, linkText snap t.text record (some dag) = true ↔
          ∃ g, t.readGraph dag = some g ∧ ∃ o, t.program.openGraph g = some o ∧ ws = o.words := by
  obtain ⟨ws,read,shown⟩ := (fromRecord_iff built h).mp hit
  obtain ⟨e,term,caller⟩ := ClassReadback.exact_caller shown
  refine ⟨?_,ws,e,read,term,caller,?_⟩
  · simp [linkText,Target.link,built,guard,read,ClassReadback.checked shown]
  intro dag
  rw [ModuleApplications.graph_iff]
  simp [built,read]

theorem same_record {other} (built : target snap = some t)
    (same : Boundary.record t.tape record = Boundary.record t.tape other) :
    fromRecord snap record = fromRecord snap other := by
  simp only [fromRecord,fromRecordAt,built,same]

theorem exact_source (built : target snap = some t) (h : Dispatch t)
    (hit : fromSource snap = .ok out) :
    ∃ ws e, ClassAssignment.words t = some ws ∧
      ClassReadback.interpret t out = some e ∧ ClassReadback.Caller t ws e := by
  obtain ⟨s,_,ws⟩ := ModuleSearch.dispatch built h
  cases Option.some.inj (s.compiled.symm.trans built)
  rw [source_record s h] at hit
  obtain ⟨_,_,e,read,term,caller,_⟩ := exact_record built h hit
  cases Option.some.inj (s.record.symm.trans read)
  exact ⟨_,_,ws,term,caller⟩

def decoded (t : Target snap) (xs : List Nat) :=
  match t.front with
  | .classes c => some (c.program.evidence (Record.values xs))
  | .grouped c => some (c.program.evidence (Record.values xs))
  | _ => none

-- Compare the syntax recovered from the displayed proof against
-- every accepted record of the same source, including hidden inputs.
theorem minimum (built : target snap = some t) (h : Dispatch t)
    (hit : fromSource snap = .ok out) :
    ∃ e, ClassReadback.interpret t out = some e ∧
      ∀ other, Record.check t.tape other = true → ∃ cells competitor,
        Record.prepare t.program.tape other = some cells ∧ decoded t cells = some competitor ∧
        TypedPlan.nodes e ≤ TypedPlan.nodes competitor := by
  obtain ⟨ws,e,chosen,printed,caller⟩ := exact_source built h hit
  refine ⟨e,printed,?_⟩
  intro other pass
  obtain ⟨cells,ready,_⟩ := t.sound pass
  cases caller with
  | @unary c xs front read eq _ =>
    obtain ⟨_,same,ok⟩ := ClassAssignment.unary front
    cases Option.some.inj (chosen.symm.trans same)
    subst e
    refine ⟨cells,_,ready,?_,ok.least ?_ read ready pass⟩
    · rw [decoded,front]
    · rw [Target.program,front]; rfl
  | @grouped c xs front read eq _ =>
    obtain ⟨_,same,ok⟩ := ClassAssignment.grouped front
    cases Option.some.inj (chosen.symm.trans same)
    subst e
    refine ⟨cells,_,ready,?_,ok.least ?_ read ready pass⟩
    · rw [decoded,front]
    · rw [Target.program,front]; rfl

  | @mixed m xs front =>
    rcases h with ⟨_,other⟩|⟨_,other⟩ <;> rw [other] at front <;> contradiction

#print axioms minimum

#print axioms refined_source
#print axioms refined_record
#print axioms fromRecord_iff
#print axioms source_record
#print axioms same_record
#print axioms exact_record
#print axioms exact_source

-- The underlying dispatch is elaborated in the definition's original
-- context. The shared erased proof tree does not choose a new caller.
theorem mixed_record {m} (built : target snap = some t) (h : t.front = .mixed m)
    (hit : fromRecord snap record = .ok out) :
    linkText snap t.text record = true ∧
    ∃ ws xs e, Boundary.record t.tape record = some ws ∧
      Record.prepare t.program.tape ws = some xs ∧ m.program.evidence (Record.values xs) = e ∧
      ClassReadback.Displayed t m ws out e := by
  have render_eq (ws) : render t ws = ClassReadback.render t ws := by
    unfold render
    split
    · rename_i f
      rw [h] at f
      contradiction
    rfl
  simp only [fromRecord,fromRecordAt,built,h] at hit
  cases read : Boundary.record t.tape record with
  | none => simp [read] at hit
  | some ws =>
    have shown : ClassReadback.render t ws = some out := by
      simpa [read,printed,render_eq] using hit
    obtain ⟨xs,e,ready,term,caller⟩ := ClassReadback.mixed h shown
    exact ⟨by simp [linkText,Target.link,built,guard,read,ClassReadback.checked shown],
      ws,xs,e,rfl,ready,term,caller⟩

-- Only a source-only request carries a shortest-path guarantee.
theorem mixed_source {m} (built : target snap = some t) (h : t.front = .mixed m)
    (hit : fromSource snap = .ok out) :
    ∃ ws js, MixedAssignment.Exact t m js (js.length == 1) ws ∧
      ClassReadback.Displayed t m ws out (MixedPath.typed m.inventory js (js.length == 1)) ∧
      ∀ ys, m.inventory.Reaches ys → js.length ≤ ys.length := by
  cases found : ModuleSearch.solve snap with
  | error why => simp [fromSource,fromSolution,found] at hit
  | ok s =>
    cases Option.some.inj (s.compiled.symm.trans built)
    obtain ⟨js,exactly,least⟩ := s.mixed h
    have entry : fromRecord snap s.text = .ok out := by
      simpa [fromSource,fromSolution,found,fromRecord,fromRecordAt,s.compiled,h,s.record] using hit
    obtain ⟨_,ws,xs,e,read,ready,body,caller⟩ := mixed_record built h entry
    cases Option.some.inj (s.record.symm.trans read)
    obtain ⟨ys,recorded,_,same,_⟩ := exactly.cells
    cases Option.some.inj (recorded.symm.trans ready)
    exact ⟨_,js,exactly,(body.symm.trans same) ▸ caller,least⟩

#print axioms mixed_record
#print axioms mixed_source
end No.ModuleProof
