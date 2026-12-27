import LFSequenceFixed
import LFRelativeChainSound
import ChoiceExact

namespace No.LFSequencePlan.Fixed
set_option autoImplicit false
open LFRelative (Entry)
open LFRelative.Sequence (Check Schedule FixedAt)
open Explicit (Raw)
open ChoiceRelation (Valid Observation Endpoint)
open ChoiceRelation.Partial (Reduction)

variable {s : Schedule} {t : Raw} {terms : List Raw} {ds : Array Entry}
  {checks : List Check} {start fuel j : Nat} {bs : List Bool} {p q : Reduction}

theorem run_ok (hit : run ds start t checks fuel = some true) :
    ∀ c ∈ checks, start < c.stop ∧ c.stop ≤ ds.size ∧
      FixedAt ds (history start [t] 1 c.stop) c := by
  induction checks generalizing fuel with
  | nil => simp
  | cons c cs ih =>
    rw [run] at hit
    simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨inc,hit⟩ := hit
    split at hit <;> try contradiction
    simp [Option.bind_eq_some_iff] at hit
    obtain ⟨left,typed,rest⟩ := hit
    rw [List.forall_mem_cons]
    have accepted : LFRelative.Sequence.fixedAt ds (history start [t] 1 c.stop) c
        (fuel-(c.stop+2)) = .ok left := by
      generalize LFRelative.Sequence.fixedAt .. = r at typed ⊢
      cases r <;> cases typed; rfl
    exact ⟨⟨inc.1,inc.2.1,(LFRelative.Sequence.fixedAt_ok accepted).2⟩, ih rest⟩

-- One original ordinal per report bit. Unknown never counts as a
-- checked failure and never receives a bit that can verify a proof.
private theorem inspect_eq (s : Schedule) (start grant : Nat) (terms : List Raw) :
    let r := inspect s start grant terms
    let result := fun t => run s.decls.toArray start t s.checks grant
    r.bits = terms.map (fun t => result t == some true) ∧
    (r.unknown ↔ ∃ t ∈ terms, result t = none) ∧
    (r.live ↔ ∃ t ∈ terms, result t = some true) := by
  induction terms with
  | nil => simp [inspect]
  | cons t ts ih =>
    dsimp only [inspect] at ih ⊢
    obtain ⟨a,b,c⟩ := ih
    cases h : run s.decls.toArray start t s.checks grant with
    | none => simp [List.foldr_cons,h,Report.push,a,c]
    | some x => cases x <;> simp [List.foldr_cons,h,Report.push,a,b,c]

theorem mask_at (chosen : terms[j]? = some t) :
    (audit s start fuel terms).bits[j]? =
      some (run s.decls.toArray start t s.checks (fuel / terms.length) == some true) := by
  rw [audit,(inspect_eq ..).1,List.getElem?_map,chosen]
  rfl

theorem mask_ok (used : (audit s start fuel terms).bits[j]? = some true)
    (chosen : terms[j]? = some t) :
    ∀ c ∈ s.checks, start < c.stop ∧ c.stop ≤ s.decls.length ∧
      FixedAt s.decls.toArray (history start [t] 1 c.stop) c := by
  rw [mask_at chosen,Option.some.injEq,beq_iff_eq] at used
  simpa using run_ok used

theorem stalled_iff :
    (audit s start fuel terms).coverage = .stalled ↔
    (∃ t ∈ terms, run s.decls.toArray start t s.checks (fuel / terms.length) = none) ∧
      ¬∃ t ∈ terms, run s.decls.toArray start t s.checks (fuel / terms.length) = some true := by
  rw [audit, ←(inspect_eq ..).2.1, ←(inspect_eq ..).2.2]
  simp [Report.coverage]
  split <;> simp_all

theorem full_iff :
    (audit s start fuel terms).coverage = .full ↔
    ¬∃ t ∈ terms, run s.decls.toArray start t s.checks (fuel / terms.length) = none := by
  rw [audit, ←(inspect_eq ..).2.1]
  unfold Report.coverage
  split <;> simp_all
  split <;> simp_all

theorem attached {full : List Nat} (hit : attach p bs = some q) :
    Valid q.sizes q.tests full ↔ Valid p.sizes p.tests full ∧ Accepted bs full := by
  simp [attach,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,rfl⟩ := hit
  have exactObs : (observation bs).Agrees full ↔ Accepted bs full := by
    simp [observation,Observation.Agrees,Endpoint.lookup,Option.bind_eq_some_iff,
      List.getElem?_replicate,Accepted]
    grind
  simp only [Valid,List.forall_mem_cons,exactObs]
  exact ⟨fun ⟨x,y,z⟩ => ⟨⟨x,z⟩,y⟩, fun ⟨⟨x,z⟩,y⟩ => ⟨x,y,z⟩⟩

theorem lifted (hit : attach p bs = some q) : q.lift = p.lift := by
  simp [attach,guard,Option.bind_eq_some_iff] at hit
  rw [←hit.2.2]

theorem accepted_take {js : List Nat} {k : Nat} (pos : 0 < k) :
    Accepted bs (js.take k) ↔ Accepted bs js := by simp [Accepted,pos]

-- Recover the exact source operation behind the arithmetic test.
-- In the equality case the proof and the family each have their
-- original declaration address. Neither enters the binding's scope.
def Written (ds : Array Entry) (start : Nat) (c : Check) (t : Test) :=
  start < c.stop ∧ c.stop ≤ ds.size ∧ ds[start]?.map Entry.ty = some .nat ∧
  match t with
  | .above lo => c.term = .decide ∧ lo < 2^256 ∧
      c.goal = .app (.app .lt (.num lo)) (.atom (start+3))
  | .below hi => c.term = .decide ∧ hi < 2^256 ∧
      c.goal = .app (.app .lt (.atom (start+3))) (.num hi)
  | .equal h => ∃ j f q, f < j ∧ j < c.stop ∧ h < 2^256 ∧
      c.term = .atom (j+3) ∧ c.goal = .app (.atom (f+3)) (.atom (start+3)) ∧
      ds[f]?.map Entry.ty = some (.pi q .nat .universe) ∧
      ds[j]?.map Entry.ty = some (.app (.atom (f+3)) (.num h))

theorem test_ok {c : Check} {u : Test} (hit : test ds start c = some u) :
    Written ds start c u := by
  unfold test at hit
  obtain ⟨_,ok,matched⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard] at ok
  refine ⟨ok.1,ok.2.1,Option.map_eq_some_iff.mpr ok.2.2,?_⟩
  split at matched <;> try contradiction
  · simp [guard,Option.bind_eq_some_iff] at matched
    obtain ⟨⟨rfl,small⟩,rfl⟩ := matched
    exact ⟨by assumption,small,by assumption⟩
  · simp [guard,Option.bind_eq_some_iff] at matched
    obtain ⟨⟨rfl,small⟩,rfl⟩ := matched
    exact ⟨by assumption,small,by assumption⟩
  · simp [guard,Option.bind_eq_some_iff] at matched
    obtain ⟨⟨rfl,earlier,decl⟩,_,family,matched⟩ := matched
    split at matched <;> try contradiction
    obtain ⟨_,fact,matched⟩ := Option.bind_eq_some_iff.mp matched
    split at matched <;> try contradiction
    simp [Option.bind_eq_some_iff] at matched
    obtain ⟨⟨rfl,small⟩,rfl⟩ := matched
    exact ⟨_,_,_,decl,earlier,small,by assumption,by assumption,Option.map_eq_some_iff.mpr family,fact⟩

def Proposed (s : Schedule) (start n : Nat) :=
  ∃ c ∈ s.checks, ∃ u, Written s.decls.toArray start c u ∧ u.first = some n

theorem offered {n : Nat} (mem : n ∈ offers s.decls.toArray start s.checks) :
    Proposed s start n := by
  obtain ⟨c,member,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨u,h,eq⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨c,member,u,test_ok h,eq⟩

-- A false bit has a concrete failed numeric test. Running out of fuel
-- or failing LF replay cannot by itself produce such a bit.
theorem run_false (hit : run ds start t checks fuel = some false) :
    ∃ n, t = .num n ∧ n < 2^256 ∧
      ∃ c ∈ checks, ∃ u, Written ds start c u ∧ u.holds n = false := by
  induction checks generalizing fuel with
  | nil => simp [run] at hit
  | cons c cs ih =>
    simp [run,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,hit⟩ := hit
    by_cases testFailed : refuted ds start c t = true
    ·
      unfold refuted at testFailed
      split at testFailed <;> try contradiction
      simp [Option.any_eq_true] at testFailed
      obtain ⟨small,u,checked,failed⟩ := testFailed
      exact ⟨_,rfl,small,c,List.mem_cons_self,u,test_ok checked,failed⟩
    specialize hit (Bool.eq_false_iff.mpr testFailed)
    obtain ⟨_,_,more⟩ := hit
    obtain ⟨n,term,small,a,mem,known⟩ := ih more
    exact ⟨n,term,small,a,List.mem_cons_of_mem _ mem,known⟩

-- Every previously complete replay keeps its mask and hence all
-- accepted positions. In particular the checking grant is unchanged.
private theorem inspect_kept {grant : Nat}
    (complete : terms.mapM (fun t => run s.decls.toArray start t s.checks grant) = some bs) :
    let r := inspect s start grant terms
    r.bits = bs ∧ r.unknown = false := by
  induction terms generalizing bs with
  | nil => simp [inspect] at complete ⊢; exact complete
  | cons t ts ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at complete
    obtain ⟨b,first,rest,more,rfl⟩ := complete
    obtain ⟨same,known⟩ := ih more
    cases b <;> simp [inspect,List.foldr_cons,first,Report.push] at same known ⊢ <;>
      simp [same,known]

theorem preserved
    (complete : terms.mapM (fun t => run s.decls.toArray start t s.checks (fuel / terms.length))
      = some bs) :
    (audit s start fuel terms).bits = bs ∧ (audit s start fuel terms).coverage = .full := by
  have ⟨same,known⟩ := inspect_kept complete
  exact ⟨same,by simp [audit,Report.coverage,known]⟩

#print axioms preserved

#print axioms run_ok
#print axioms run_false
#print axioms test_ok
#print axioms offered
#print axioms attached
#print axioms mask_at
#print axioms mask_ok
#print axioms full_iff
#print axioms stalled_iff

end No.LFSequencePlan.Fixed
