import MixedChoice
import MixedPayment

/- On a checked, typed request the bounded interpreter either returns
   an answer at the requested indices or points to a genuine shortfall.
   An invalid lookup, failed inversion or unfilled argument is excluded. -/
namespace No.Coverage.Schedule.Data
open Fold (Attempt Recur Witness Frame Tracks)
open RuleTree (Term)

def program (d : Checked) : Fold.Program := ⟨d.group,d.names,emit d⟩

inductive Allowed (post : α → Prop) : Attempt α → Prop where
  | short : Allowed post (.error (.exhausted e))
  | ok : post a → Allowed post (.ok a)

theorem Allowed.bind {x : Attempt α} {next : α → Attempt β} {P Q}
    (h : Allowed P x) (step : ∀ a, P a → Allowed Q (next a)) :
    Allowed Q (x >>= next) := by
  cases h with
  | short => exact .short
  | ok h => exact step _ h

theorem Allowed.weaken {x : Attempt α} {P Q} (h : Allowed P x) (step : ∀ a, P a → Q a) :
    Allowed Q x := by
  cases h with
  | short => exact .short
  | ok h => exact .ok (step _ h)

private theorem bind_done {x : α} {f : α → Attempt β} : ((.ok x : Attempt α) >>= f) = f x := rfl

private theorem consume {x : Attempt Nat} {next : Nat → Attempt α} {Q}
    (h : x ≠ .error .invalid) (step : ∀ n, Allowed Q (next n)) :
    Allowed Q (x >>= next) := by
  cases x with
  | ok n => exact step n
  | error e => cases e <;> first | contradiction | exact .short

-- The operational proof needs names for chargeable heads and total
-- emission on typed objects. It does not require an empty world or a
-- particular representation for the object arguments of a proof.
structure Runnable (d : Checked) (sig : Signature) (runner : Fold.Program) : Prop where
  same : runner.group = d.group
  covered : ∀ q ∈ d.group.members, d.group.covered q
  patterns : clauses sig d.family d.bindings d.group
  profiles : ∀ q ∈ d.group.members, shapes q.toPlan ∧
    matchesInputs sig (d.family q.family).params q.toPlan
  named : Named sig runner.names
  print : ∀ {x ty}, Typed sig x ty → ∃ t, runner.emit x = some t

theorem Runnable.coverage {d : Checked} {sig runner q} (ok : Runnable d sig runner)
    (member : q ∈ d.group.members) : CoverageAt d.group.dispatch q.toPlan :=
  Group.coverage ok.covered member

theorem Valid.runnable {d : Checked} (ok : Valid d) : Runnable d d.sig (program d) := by
  refine ⟨rfl,ok.covered,ok.patterns,fun q h => (ok.profiles q h).2,d.named,?_⟩
  intro x ty typed
  obtain ⟨t,printed,_⟩ := emit_of_typed typed
  exact ⟨t,printed⟩

private def Answers (d : Checked) (sig : Signature) (p : Plan) (xs : Row) (v : P) :=
  Closed v ∧ Compatible p (target p xs) v ∧ (contract sig d.family d.bindings).output p xs v

private def Service (d : Checked) (sig : Signature) (recur : Recur) :=
  ∀ f (q : OrderedPlan), d.group.members.find? (·.family == f) = some q →
    ∀ xs, arguments sig (d.family q.family).params xs → ∀ n,
      Allowed (fun w => Answers d sig q.toPlan xs w.value) (recur f xs n)

-- A parameter may precede the premise that supplies it. The final
-- environment must justify every print on the way back out of fill.
private def Finished (d : Checked) (sig : Signature) (q : OrderedPlan) (xs : Row)
    (r : Clause) (a : Frame) :=
  Answers d sig q.toPlan xs (act a.sub r.result) ∧
    ∀ i ∈ r.params, ∃ ty, Typed sig (a.sub i) ty

-- The unfinished portion of Clause.calls keeps its original positions.
private def pending (slots : List Slot) (i : Nat) :=
  (slots.zipIdx i).filterMap fun (b,j) => match b with
    | .param _ => none
    | .premise f xs y => some (Call.mk j f xs y)

private theorem pending_zero (r : Clause) : pending r.slots 0 = r.calls := by
  unfold pending Clause.calls
  congr 1
  funext ⟨slot,i⟩
  cases slot <;> rfl

variable {d : Checked} {sig : Signature} {runner : Fold.Program}
variable {q : OrderedPlan} {r : Clause} {xs : Row}

private theorem fill_allowed {recur slots i s t ks n}
    (valid : Runnable d sig runner) (member : q ∈ d.group.members) (clause : r ∈ q.clauses)
    (entry : arguments sig (d.family q.family).params xs)
    (service : Service d sig recur)
    (positions : ∀ (j : Nat) b, slots[j]? = some b → r.slots[i+j]? = some b)
    (checks : callsBy d.group.dispatch (fun _ _ _ => true) r ks (pending slots i) = true)
    (root : request s r.inputs = xs)
    (seen : ∀ j ∈ learn r.inputs, j ∈ ks)
    (facts : Established (contract sig d.family d.bindings) r s ks)
    (tracked : Tracks s t ks)
    (trace : Resumes d.group.dispatch q.toPlan r xs ks (pending slots i) s) :
    Allowed (Finished d sig q xs r) (Fold.fill runner recur slots i t n) := by
  obtain ⟨shape,profile⟩ := valid.profiles q member
  have law := reentry valid.patterns member shape profile
  induction slots generalizing i s t ks n with
  | nil =>
    simp only [pending,List.zipIdx_nil,List.filterMap_nil,callsBy,checkSpineBy,List.all_eq_true,
      List.contains_iff] at checks
    obtain ⟨_,result,y,eq⟩ := trace
    have known := facts t tracked.2.1
    have prior : Agree s t (learn r.inputs) := fun j hj => tracked.2.1 j (seen j hj)
    have done := law.emit (s:=t) clause (fun i hi => known i (result i hi))
    rw [request_eq prior,root] at done
    have same : Agree s t (vars r.result) := fun j hj => tracked.2.1 j (result j hj)
    refine .ok ⟨⟨?_,?_,done⟩,?_⟩
    · rw [agree same,eq]
      exact y.property.1
    · rw [agree same,eq]
      exact y.property.2
    · intro j hj
      obtain ⟨_,_,typed⟩ := known j (checks j (List.mem_append_left _ hj))
      exact ⟨_,typed⟩
  | cons b slots ih =>
    have tail (j : Nat) a (hit : slots[j]? = some a) : r.slots[i+1+j]? = some a := by
      rw [show i+1+j = i+(j+1) from by omega]
      exact positions _ _ hit
    cases b with
    | param hidden =>
      have param := Fold.parameter (positions 0 _ (by rfl : (Slot.param hidden :: slots)[0]? = _))
      simp only [pending,List.zipIdx_cons,List.filterMap_cons] at checks trace
      rw [Fold.fill]
      refine Allowed.bind (ih tail checks root seen facts tracked trace) ?_
      intro a finish
      obtain ⟨ty,typed⟩ := finish.2 i param
      obtain ⟨term,printed⟩ := valid.print typed
      apply consume (valid.named.charge_allowed typed _ _)
      intro left
      simp only [printed,Fold.require,bind_pure_comp]
      exact .ok finish
    | premise f ys y =>
      let c : Call := ⟨i,f,ys,y⟩
      have call : c ∈ r.calls :=
        List.mem_filterMap.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr (positions 0 _ rfl),rfl⟩
      change Resumes _ _ _ _ _ (c :: pending slots (i+1)) _ at trace
      obtain ⟨m,found,len,visible,closed,resume⟩ := trace
      have child := law.call clause call (root.symm ▸ entry) m found len closed
        (fun j hj => facts s (fun _ _ => rfl) j (visible j hj))
      have req : Agree s t (learn c.inputs) := fun j hj => tracked.2.1 j (visible j hj)
      rw [Fold.fill,request_eq (xs:=ys) req]
      refine Allowed.bind (service f m found _ child n) ?_
      intro w answer
      let actual : Result (d.group.dispatch.plan m) (request s c.inputs) :=
        ⟨w.value,answer.1,answer.2.1⟩
      obtain ⟨u,fixed,returned,rest⟩ := resume actual
      obtain ⟨args,fit,matched,tracked'⟩ := tracked.advance fixed returned answer.1
        (return_bound (valid.coverage member) member clause call)
      have prior : Agree s u (learn r.inputs) := fun j hj => fixed j (seen j hj)
      have next := facts.advance law clause call found visible fixed returned answer.2.2
      change callsBy _ _ _ _ (c :: pending slots (i+1)) = true at checks
      rw [callsBy,checkSpineBy,Option.any_eq_true] at checks
      obtain ⟨_,_,both⟩ := checks
      have later := (Bool.and_eq_true_iff.mp both).2
      simp only [c,actual] at fit matched
      rw [fit]
      simp only [Fold.require,bind_done,matched,↓reduceIte,pure_bind]
      refine Allowed.bind (ih tail later ((request_eq prior).trans root)
        (fun j hj => List.mem_append_left _ (seen j hj)) next tracked' rest) ?_
      exact fun _ done => .ok done

private theorem serves (valid : Runnable d sig runner) (depth slots : Nat) :
    Service d sig (Fold.derive runner depth slots) := by
  induction depth generalizing slots with
  | zero => intro f q found xs inputs n; exact .short
  | succ depth ih =>
    intro f q found xs inputs n
    have member := List.mem_of_find?_eq_some found
    obtain ⟨shape,profile⟩ := valid.profiles q member
    obtain ⟨r,args,selected,_,owner,root,tracked,trace⟩ :=
      first_match member (valid.coverage member) shape profile inputs
    have law := reentry valid.patterns member shape profile
    have facts : Established (contract sig d.family d.bindings) r
        (assignment args) (learn r.inputs) := by
      intro t eq
      apply law.enter owner
      rw [request_eq eq,root]
      exact inputs
    have checks := coversBy.calls (valid.coverage member).pass owner
    rw [← pending_zero] at checks trace
    simp only [Fold.derive,valid.same,found,Fold.require,bind_done,selected]
    refine consume (valid.named.pay_allowed inputs _) fun paid => ?_
    refine consume Fold.spend_valid fun left => ?_
    refine consume Fold.spend_valid fun next => ?_
    refine Allowed.bind (fill_allowed (i:=0) (slots:=r.slots) valid member owner inputs
      (ih next) (by simp) checks root (fun _ h => h) facts tracked trace) ?_
    intro frame finish
    have typed : Typed sig (act frame.sub r.result)
        (act (assignment xs) (d.family q.family).result) := finish.1.2.2
    exact consume (valid.named.charge_allowed typed _ _) fun _ => .ok finish.1

-- Field arity, declaration order and output inversion rule out every
-- non-budget failure, independently of the numeric limits supplied.
theorem Runnable.derive_allowed (valid : Runnable d sig runner) {f}
    (found : d.group.members.find? (·.family == f) = some q)
    (inputs : arguments sig (d.family f).params xs) (depth slots n : Nat) :
    Allowed (fun w => Typed sig w.value (act (assignment xs) (d.family f).result))
      (Fold.derive runner depth slots f xs n) := by
  have name : q.family = f := by simpa using List.find?_some found
  have validInputs : arguments sig (d.family q.family).params xs := by rwa [name]
  have step := serves valid depth slots _ _ found _ validInputs n
  apply step.weaken
  intro w done
  rw [←name]
  exact done.2.2

theorem Runnable.run_allowed (valid : Runnable d sig runner)
    (inputs : arguments sig (d.family d.group.root).params xs) :
    Allowed (fun w => Typed sig w.value (act (assignment xs) (d.family d.group.root).result))
      (Fold.run runner xs) := by
  obtain ⟨q,member,root⟩ := d.group.selected
  cases found : d.group.members.find? (·.family == d.group.root) with
  | none => exact (List.find?_eq_none.mp found _ member (beq_iff_eq.mpr root)).elim
  | some m =>
    rw [Fold.run,valid.same]
    exact consume Fold.spend_valid fun n => valid.derive_allowed found inputs 256 2048 n

theorem derive_allowed (valid : Valid d) {f}
    (found : d.group.members.find? (·.family == f) = some q)
    (inputs : arguments d.sig (d.family f).params xs) (depth slots n : Nat) :
    Allowed (fun w => Typed d.sig w.value (act (assignment xs) (d.family f).result))
      (Fold.derive (program d) depth slots f xs n) :=
  valid.runnable.derive_allowed found inputs depth slots n

theorem run_allowed (valid : Valid d)
    (inputs : arguments d.sig (d.family d.group.root).params xs) :
    Allowed (fun w => Typed d.sig w.value (act (assignment xs) (d.family d.group.root).result))
      (Fold.run (program d) xs) :=
  valid.runnable.run_allowed inputs

#print axioms Runnable.derive_allowed
#print axioms Runnable.run_allowed
#print axioms derive_allowed
#print axioms run_allowed
end No.Coverage.Schedule.Data
