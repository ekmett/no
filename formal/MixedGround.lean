import MixedChoice
import MixedClause
import MixedEmit
import FoldReplay

/- Mixed schedules keep the original clause spine. Every parameter of
   a grounded proof has its instantiated clause type and prints with
   the visibility of its own constructor telescope. -/
namespace No.Coverage.Schedule.Data

abbrev Trace (d : Checked) :=
  Fold.Derivation d.group (fun _ _ s i t => emit d (s i) = some t)

def Checked.parameter (d : Checked) : Fold.Parameter := fun _ r s i t =>
  (∃ a, d.bindings r i = some a ∧ Typed d.sig (s i) (act s a)) ∧ emit d (s i) = some t

abbrev Grounded (d : Checked) := Fold.Derivation d.group d.parameter

variable {d : Checked}

-- Keep the particular printed term at each position. In particular, any
-- result used as an index later in this clause comes from that premise.
private theorem typedWith {f xs y t policy} (ok : Valid d)
    (h : Fold.Execution d.group (fun _ _ s i t => emit d (s i) = some t) policy f xs y t)
    (inputs : arguments d.sig (d.family f).params xs) :
    Typed d.sig y (act (assignment xs) (d.family f).result) ∧
      Fold.Execution d.group d.parameter policy f xs y t := by
  induction h with
  | @apply q r s a member owner order len params placed _ ih =>
    obtain ⟨known,value,proofs⟩ := inferClause
        (Q:=fun c => ∀ u, a[c.position]? = some (false,u) →
          Fold.Execution d.group d.parameter policy c.family (request s c.inputs) (act s c.result) u)
        ok.patterns (ok.coverage member) member owner inputs (by
      intro c hc child
      obtain ⟨u,hit⟩ := placed c hc
      exact ⟨(ih c hc u hit child).1,fun v eq => (ih c hc v eq child).2⟩)
    refine ⟨value,.apply member owner order len ?_ placed proofs⟩
    intro i h hit
    obtain ⟨u,out,atIx⟩ := params i h hit
    exact ⟨u,⟨known i (Fold.parameter hit),out⟩,atIx⟩

theorem Trace.typed {f xs y t} (ok : Valid d) (h : Trace d f xs y t)
    (inputs : arguments d.sig (d.family f).params xs) :
    Typed d.sig y (act (assignment xs) (d.family f).result) ∧ Grounded d f xs y t :=
  typedWith ok h inputs

-- Operational replay selects the first fitting clause at the root and
-- recursively at each premise, even when two clauses return the same value.
def ordered : Fold.Policy := fun q r xs => Fold.First xs q.clauses r

theorem ordered_ground {program : Fold.Program} {xs w}
    (valid : Valid d) (same : program.group = d.group) (emit : program.emit = Data.emit d)
    (input : arguments d.sig (d.family d.group.root).params xs)
    (result : Fold.produce program xs = some w) :
    Typed d.sig w.value (act (assignment xs) (d.family d.group.root).result) ∧
      Fold.Execution d.group d.parameter ordered d.group.root xs w.value w.proof := by
  have respects : Fold.Respects program ordered := by
    intro q member row r args hit
    rw [same] at member
    exact (Fold.selected_first (valid.head_bound member) hit).1
  have trace := Fold.producedWith respects result
  unfold Fold.Program.parameter at trace
  rw [same,emit] at trace
  exact typedWith valid trace input

theorem Grounded.scheduled {f xs y t} (h : Grounded d f xs y t) :
    Group.Derives d.group f xs y := by
  induction h with
  | @apply q r s a member owner order len params placed _ ih =>
    refine .apply member owner ?_ ?_
    · intro i hi
      obtain ⟨⟨b,k⟩,hk,e⟩ := List.mem_filterMap.mp hi
      cases b <;> cases e
      obtain ⟨_,⟨⟨_,_,typed⟩,_⟩,_⟩ := params _ _ (List.mk_mem_zipIdx_iff_getElem?.mp hk)
      exact typed.closed
    · intro c hc
      obtain ⟨t,hit⟩ := placed c hc
      exact ih c hc t hit

private theorem ground {f xs y} (ok : Valid d) (proof : Group.Derives d.group f xs y)
    (inputs : arguments d.sig (d.family f).params xs) :
    Typed d.sig y (act (assignment xs) (d.family f).result) ∧ ∃ t, Grounded d f xs y t := by
  induction proof with
  | @apply q r s member owner _ _ ih =>
    obtain ⟨known,value,proofs⟩ := inferClause
      (Q:=fun c => ∃ t, Grounded d c.family (request s c.inputs) (act s c.result) t)
      ok.patterns (ok.coverage member) member owner inputs ih
    have each (i b) (hit : r.slots[i]? = some b) :
        ∃ arg, Fold.Placed d.group d.parameter Fold.anyClause q r s i b arg := by
      cases b with
      | param h =>
        obtain ⟨a,decl,typed⟩ := known i (Fold.parameter hit)
        obtain ⟨term,printed,_⟩ := emit_of_typed typed
        exact ⟨(h,term),rfl,⟨a,decl,typed⟩,printed⟩
      | premise name args result =>
        have mem : (⟨i,name,args,result⟩ : Call) ∈ r.calls :=
          List.mem_filterMap.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩
        obtain ⟨term,proof⟩ := proofs _ mem
        exact ⟨(false,term),rfl,proof⟩
    obtain ⟨a,len,placed⟩ := RuleTree.tabulate each
    exact ⟨value,_,Fold.Execution.fromSlots member owner trivial len placed⟩

theorem adequate {f xs y} (ok : Valid d) (inputs : arguments d.sig (d.family f).params xs) :
    Group.Derives d.group f xs y ↔ ∃ t, Grounded d f xs y t :=
  ⟨fun proof => (ground ok proof inputs).2,fun ⟨_,h⟩ => h.scheduled⟩

theorem complete {q xs} (ok : Valid d) (member : q ∈ d.group.members)
    (inputs : arguments d.sig (d.family q.family).params xs) :
    ∃ y t, Typed d.sig y (act (assignment xs) (d.family q.family).result) ∧
      Grounded d q.family xs y t := by
  have laws (p) (hp : p ∈ d.group.members) := by
    obtain ⟨_,shape,inputs⟩ := ok.profiles p hp
    exact And.intro shape (reentry ok.patterns hp shape inputs)
  obtain ⟨_,derivation,typed⟩ := Group.solve ok.covered laws (q,xs) member inputs
  obtain ⟨_,t,done⟩ := ground ok derivation inputs
  exact ⟨_,t,typed,done⟩

-- The printed argument telescope and the result used by ordinary
-- schedule coverage belong to the same checked member.
theorem checked_ground {text q xs} (ok : check text = some d)
    (member : q ∈ d.group.members)
    (inputs : arguments d.sig (d.family q.family).params xs) :
    ∃ y t, Typed d.sig y (target q.toPlan xs) ∧ Grounded d q.family xs y t ∧
      Group.Derives d.group q.family xs y := by
  obtain ⟨_,valid,bound⟩ := projection ok
  obtain ⟨y,t,typed,proof⟩ := complete valid member inputs
  unfold target
  rw [(bound q member).2.1]
  exact ⟨y,t,typed,proof,proof.scheduled⟩

#print axioms ordered_ground
#print axioms Trace.typed
#print axioms Grounded.scheduled
#print axioms adequate
#print axioms complete
#print axioms checked_ground
end No.Coverage.Schedule.Data
