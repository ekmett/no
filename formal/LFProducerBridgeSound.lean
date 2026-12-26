import LFProducerBridge
import LFGroundLinkSound

/- Recover the same LF term at both ends. The temporary ground plan
   certifies the proposal only. The record and exact event annotations
   belong to the already selected application program. -/
namespace No.LFProducer
set_option autoImplicit false
open Explicit (Raw)
open LFRelative

variable {source path : String} {ws : List Nat}
variable {p : Preflight source path} {e : Raw} {old : Applications.Target source path}

private theorem input {t : Ground.Target source path} (hit : p.construct = some t) :
    t.toPreflight = p := by
  unfold Preflight.construct at hit
  iterate 6 obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  rfl

theorem candidate_ok (hit : candidate p = some e) :
    ∃ t : Ground.Target source path, ∃ ws, p.construct = some t ∧ t.toPreflight = p ∧
      t.solve = .ok ws ∧ Record.check t.tape ws = true ∧ t.read ws = some e ∧ Ground.Solution t e := by
  obtain ⟨t,built,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ws,found,read⟩ := Option.bind_eq_some_iff.mp rest
  have ok : t.solve = .ok ws := by cases out : t.solve <;> simp_all [Except.toOption]
  obtain ⟨_,_,_,_,term,sol⟩ := t.solved_caller ok
  cases Option.some.inj (term.symm.trans read)
  exact ⟨t,ws,built,input built,ok,t.solved ok,read,sol⟩

theorem candidate_eligible (hit : candidate p = some e) :
    eligible old p := by
  obtain ⟨t,_,_,rfl,_⟩ := candidate_ok hit
  have origin := t.extracted
  unfold Ground.problem at origin
  unfold eligible
  split at origin
  · rename_i yes
    simp [yes]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at origin
    obtain ⟨_,yes,_⟩ := origin
    simp [yes]

theorem projection (hit : project old p e = some ws) :
    recover old p ws = some e ∧ Record.check old.program.tape ws = true ∧
      ∃ (n : Names old p) (term : Raw) (graph : EventText.Graph), ∃ o,
        names old p = some n ∧ n.forward e = some term ∧
        EventText.sourceGraph old.header term = some graph ∧
        old.program.openGraph graph = some o ∧ o.words = ws ∧
        Record.prepare old.program.tape ws = some o.xs ∧
        Recovery.decode (Record.values o.xs) old.program = some term ∧
        old.program.Reads graph (Record.values o.xs) ∧
        old.program.Annotated graph (Record.values o.xs) ∧
        old.program.Valid (Record.values o.xs) := by
  simp [project,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨n,found,term,typed,graph,generated,o,opened,read,rfl⟩ := hit
  have exactTerm : Recovery.decode (Record.values o.xs) old.program = some term := by
    simp [recoverReady,guard,Option.bind_eq_some_iff] at read
    obtain ⟨raw,decoded,_,back,_,_,_,_,rfl⟩ := read
    cases Option.some.inj ((n.forward_backward back).symm.trans typed)
    exact decoded
  rw [recover_eq found,recoverWith_eq n o.ready o.checked]
  exact ⟨read,o.checked,n,term,graph,o,found,typed,generated,opened,rfl,o.ready,exactTerm,o.origin,
    old.program.annotation opened,old.program.sound o.ready o.checked⟩

theorem solved_caller (hit : solve old p = some ws) :
    ∃ e, recover old p ws = some e ∧ candidate p = some e ∧
      ∃ u, p.s.signature.check p.s.goal e = some u ∧ Usage.run u [] = some [] := by
  obtain ⟨term,search,projected⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,_,_,rfl,_,_,_,ok⟩ := candidate_ok search
  exact ⟨term,(projection projected).1,search,ok.checked⟩

theorem solved_eligible (hit : solve old p = some ws) : eligible old p := by
  obtain ⟨_,search,_⟩ := Option.bind_eq_some_iff.mp hit
  exact candidate_eligible search

theorem solve_ok (hit : solve old p = some ws) :
    Record.check old.program.tape ws = true ∧ (recover old p ws).isSome := by
  obtain ⟨e,_,projected⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨same,ok,_⟩ := projection projected
  exact ⟨ok,Option.isSome_iff_exists.mpr ⟨e,same⟩⟩

theorem solved_link (hit : solve old p = some ws) :
    old.checkLink old.text (Compare.words ws ++ "\n") none = some true := by
  have ok := (solve_ok hit).1
  have printed := (GoldValues.printed old.decoded ok).1
  simp [Applications.Target.checkLink,guard,GoldValues.render] at printed ⊢
  simp [printed,ok]

#print axioms candidate_ok
#print axioms projection
#print axioms solved_caller
#print axioms solved_eligible
#print axioms solve_ok
#print axioms solved_link

end No.LFProducer
