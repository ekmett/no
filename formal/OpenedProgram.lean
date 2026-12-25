import EventProof

/- Recover a checked indexed program from a full or compact opening
   and the same source and graph. A client supplies no event trace. -/
namespace No
open EventText IndexEvents

-- An initial erased natural remains distinguishable from a Core
-- function even after normalization of its domain.
private theorem erased_root {f : Form} {a b : Index.Ty}
    (read : resolve [] f .nil = some a) (front : Index.normal a = .pi .zero b) :
    f.indexed = true := by
  cases f with
  | atom i =>
    cases i <;> simp [resolve,atom] at read <;> subst a <;> contradiction
  | bound i => simp [resolve,guard] at read; contradiction
  | all _ t | neg t =>
    rw [resolve] at read
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp read
    cases eq
    contradiction
  | both x y =>
    rw [resolve] at read
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    contradiction
  | arr name q x y =>
    by_cases erased : q = .zero
    · subst q; rfl
    by_cases nat : x = .atom 0
    · subst x
      rw [resolve] at read
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp read
      cases eq
      simp [Index.normal,erased] at front
    · rw [resolve] at read
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp last
      cases eq
      rw [Index.normal,Index.arrow] at front
      split at front <;> simp [erased] at front
      exact nat
  | _ => rfl

theorem IndexEvents.erased_goal {h dag s b}
    (source : statement h dag = some s) (front : s.goal = .pi .zero b) :
    h.indexed = true := by
  obtain ⟨g,_,model⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨⟨_,goal⟩,profile,eq⟩ := Option.bind_eq_some_iff.mp model
  cases eq
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨t,read,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,resolved,tail⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  simp [Header.indexed,erased_root resolved front]

-- The same program must supply both the typing/usage judgment and
-- the plan. In the indexed branch, interpreting the source and graph
-- invokes the program reader directly.
theorem EventProof.linked_program {dag source tape record h s} {p : IndexEvents.Program s}
    (ok : EventProof.linkText dag source tape record = true)
    (src : header source = some h) (stmt : statement h dag = some s)
    (built : IndexEvents.program s = some p)
    (indexed : h.indexed = true ∨ s.graph.indexed = true) :
    ∃ payload inputs,
      let j := EventProof.Judgment.indexed p payload
      EventProof.interpret h dag = some j ∧
      TextRecord.decodePlan tape = some (j.tape dag) ∧
      Boundary.record (j.tape dag) record = some inputs ∧
      Record.check (j.tape dag) inputs = true ∧ j.valid := by
  obtain ⟨h',j,x,head,seen,decode,opening,accept,valid⟩ := EventProof.text_evidence ok
  obtain rfl := Option.some.inj (src.symm.trans head)
  obtain ⟨g,graph,payload⟩ := (EventProof.interpreted seen).2
  rw [statement,graph,Option.bind_some] at stmt
  have same : s.graph = g := by
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp stmt
    cases eq
    rfl
  have mixed : g.indexed = true := by
    rw [same] at indexed
    rcases indexed with yes|yes
    · cases flag : g.indexed with
      | true => rfl
      | false =>
        have rejected : EventText.core h = none := by simp [EventText.core,yes,guard]
        simp [EventProof.interpret,graph,payload,flag,rejected] at seen
    · exact yes
  have read : EventProof.interpret h dag = some (.indexed p j.payload) := by
    simp [EventProof.interpret,graph,payload,mixed,stmt,built]
  have agree := Option.some.inj (seen.symm.trans read)
  refine ⟨j.payload,x,read,?_⟩
  rw [← agree]
  exact ⟨decode,opening,accept,valid⟩

#print axioms IndexEvents.erased_goal
#print axioms EventProof.linked_program
end No
