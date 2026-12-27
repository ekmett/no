import ChoiceInvariant

/- The first assignment to a row queues all of its outgoing arcs.
   Reassignments can confirm the same value or stop with a conflict.
   A successful walk must discharge every such pending visit. -/
namespace No.ChoiceRelation.Propagation
set_option autoImplicit false
open Std (TreeMap)

variable {ns : List Nat} {ts : List Observation} {P : List Nat → Prop}
    {g : Graph ns ts} {seen final : Seen P} {x : Fact P}
    {jobs : List (Job ns ts P)}

def Legal (ns : List Nat) (x : Fact P) :=
  ∃ n, ns[x.row]? = some n ∧ x.digit < n

def Keyed (ns : List Nat) (seen : Seen P) :=
  ∀ (i : Nat) (y : Fact P), seen[i]? = some y → y.row = i ∧ Legal ns y

def Ready (g : Graph ns ts) : Job ns ts P → Prop
  | .assign x => Legal ns x
  | .visit x es => Legal ns x ∧ es ⊆ g[x.row]?.getD []

private def Delivers (f : Assignment) (j : Nat) (e : Arc ns ts) :=
  ∃ k, e.next j = some k ∧ f e.dst = some k

private def Done (f : Assignment) : Job ns ts P → Prop
  | .assign x => f x.row = some x.digit
  | .visit x es => ∀ e ∈ es, Delivers f x.digit e

private structure Complete (g : Graph ns ts) (seen : Seen P)
    (jobs : List (Job ns ts P)) (final : Seen P) : Prop where
  keyed : Keyed ns final
  keep : ∀ (i : Nat) (y : Fact P), seen[i]? = some y → final[i]? = some y
  done : ∀ j ∈ jobs, Done (digits final) j
  closed : ∀ (i : Nat) (y : Fact P), final[i]? = some y → seen[i]? = none →
    ∀ e ∈ g[i]?.getD [], Delivers (digits final) y.digit e

theorem Keyed.insert (valid : Keyed ns seen) (legal : Legal ns x) :
    Keyed ns (seen.insert x.row x) := by
  intro i y hit
  by_cases same : x.row = i
  · subst i
    rw [TreeMap.getElem?_insert_self] at hit
    cases Option.some.inj hit
    exact ⟨rfl,legal⟩
  · apply valid
    simpa [TreeMap.getElem?_insert,same] using hit

private theorem Complete.empty (valid : Keyed ns seen) :
    Complete g seen [] seen :=
  ⟨valid,fun _ _ h => h,by simp,by grind⟩

private theorem Complete.fresh (empty : seen[x.row]? = none)
    (rest : Complete g (seen.insert x.row x) (.visit x (g[x.row]?.getD []) :: jobs) final) :
    Complete g seen (.assign x :: jobs) final := by
  have added := rest.keep x.row x TreeMap.getElem?_insert_self
  refine ⟨rest.keyed,?_,List.forall_mem_cons.mpr ⟨?_,(List.forall_mem_cons.mp rest.done).2⟩,?_⟩
  · intro i y hit
    have ne : x.row ≠ i := by rintro rfl; rw [empty] at hit; contradiction
    exact rest.keep i y (by simp [TreeMap.getElem?_insert,ne,hit])
  · simp [Done,digits,added]
  · intro i y hit miss
    by_cases same : x.row = i
    · subst i
      cases Option.some.inj (added.symm.trans hit)
      exact (List.forall_mem_cons.mp rest.done).1
    exact rest.closed i y hit (by simp [TreeMap.getElem?_insert,same,miss])

private def Checked (g : Graph ns ts) (seen : Seen P) (jobs : List (Job ns ts P)) :
    Except (Stop P) (Seen P × Nat) → Prop
  | .ok (final,_) => Complete g seen jobs final
  | .error .failed => False
  | _ => True

private theorem Checked.map {other : Seen P} {more : List (Job ns ts P)}
    {r : Except (Stop P) (Seen P × Nat)} (ok : Checked g other more r)
    (step : ∀ f, Complete g other more f → Complete g seen jobs f) : Checked g seen jobs r := by
  cases r with
  | ok result => exact step _ ok
  | error stop => cases stop <;> exact ok

theorem follow_checked (ok : GraphOK g) (valid : ∀ js, P js → Valid ns ts js)
    (legal : Legal ns x) (e : Arc ns ts) (mem : e ∈ g[x.row]?.getD []) (fuel : Nat) :
    match follow valid x e fuel with
    | .ok y => Legal ns y ∧ e.next x.digit = some y.digit ∧ y.row = e.dst
    | .error .failed => False
    | _ => True := by
  generalize h : follow valid x e fuel = result
  rw [follow,dif_pos (ok.src _ _ mem).symm] at h
  split at h
  · cases h; exact True.intro
  · rename_i k next
    cases h
    obtain ⟨n,pos,small⟩ := legal
    exact ⟨ok.safe _ e mem _ n k pos small next,next,rfl⟩

private theorem walk_checked (ok : GraphOK g) (valid : ∀ js, P js → Valid ns ts js)
    (keyed : Keyed ns seen) (ready : ∀ j ∈ jobs, Ready g j) (fuel : Nat) :
    Checked g seen jobs (walk g valid seen jobs fuel) := by
  induction fuel generalizing seen jobs with
  | zero =>
    cases jobs with
    | nil => exact Complete.empty keyed
    | cons => rw [walk]; exact True.intro
  | succ fuel ih =>
    cases jobs with
    | nil => exact Complete.empty keyed
    | cons job jobs =>
      obtain ⟨first,later⟩ := List.forall_mem_cons.mp ready
      cases job with
      | assign x =>
        rw [walk]
        cases hit : seen[x.row]? with
        | none =>
          have step := ih (keyed.insert first)
            (jobs:=.visit x (g[x.row]?.getD []) :: jobs)
            (List.forall_mem_cons.mpr ⟨⟨first,List.Subset.refl _⟩,later⟩)
          exact step.map (fun _ rest => rest.fresh hit)
        | some y =>
          have same := (keyed x.row y hit).1.symm
          simp only [dif_pos same]
          split
          · rename_i eq
            apply (ih keyed later).map
            intro f rest
            refine { rest with done := List.forall_mem_cons.mpr ⟨?_,rest.done⟩ }
            simp [Done,digits,rest.keep _ _ hit,eq]
          · exact True.intro
      | visit x es =>
        rcases first with ⟨legal,sub⟩
        cases es with
        | nil =>
          rw [walk]
          apply (ih keyed later).map
          intro f rest
          exact { rest with done := List.forall_mem_cons.mpr ⟨by simp [Done],rest.done⟩ }
        | cons e es =>
          have mem := sub List.mem_cons_self
          have safe := follow_checked ok valid legal e mem fuel
          rw [walk]
          cases hit : follow valid x e fuel with
          | error stop => rw [hit] at safe; cases stop <;> exact safe
          | ok y =>
            rw [hit] at safe
            obtain ⟨bounded,next,dst⟩ := safe
            apply Checked.map (ih keyed (jobs:=.assign y :: .visit x es :: jobs)
              (List.forall_mem_cons.mpr ⟨bounded,List.forall_mem_cons.mpr
                ⟨⟨legal,fun _ h => sub (List.mem_cons_of_mem _ h)⟩,later⟩⟩))
            intro f rest
            obtain ⟨set,tail⟩ := List.forall_mem_cons.mp rest.done
            obtain ⟨remaining,done⟩ := List.forall_mem_cons.mp tail
            refine { rest with done := List.forall_mem_cons.mpr ⟨?_,done⟩ }
            exact List.forall_mem_cons.mpr ⟨⟨y.digit,next,by rw [←dst]; exact set⟩,remaining⟩

-- The producer starts each trial from an empty table. Every final
-- digit is therefore a new entry whose outgoing edges were checked.
theorem walk_ok (ok : GraphOK g) (valid : ∀ js, P js → Valid ns ts js)
    (x : Fact P) {n fuel : Nat} (atRow : ns[x.row]? = some n) (lt : x.digit < n) :
    match walk g valid ∅ [.assign x] fuel with
    | .ok (seen,_) => Bounded ns (digits seen) ∧ Closed g (digits seen) ∧
        digits seen x.row = some x.digit
    | .error .failed => False
    | _ => True := by
  have h := walk_checked (seen:=∅) (jobs:=[.assign x]) ok valid
    (by simp [Keyed]) (List.forall_mem_singleton.mpr ⟨n,atRow,lt⟩) fuel
  cases hit : walk g valid ∅ [.assign x] fuel with
  | error stop => rw [hit] at h; cases stop <;> exact h
  | ok result =>
    obtain ⟨seen,left⟩ := result
    rw [hit] at h
    change Complete g ∅ [.assign x] seen at h
    refine ⟨?_,?_,h.done _ List.mem_cons_self⟩
    · intro i j digit
      obtain ⟨y,slot,rfl⟩ := Option.map_eq_some_iff.mp digit
      obtain ⟨same,w⟩ := h.keyed i y slot
      subst i
      exact w
    · intro i j digit
      obtain ⟨y,slot,rfl⟩ := Option.map_eq_some_iff.mp digit
      exact h.closed i y slot (by simp)

#print axioms walk_ok
end No.ChoiceRelation.Propagation
