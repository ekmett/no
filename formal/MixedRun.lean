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

private def Answers (d : Checked) (p : Plan) (xs : Row) (v : P) :=
  Closed v ∧ Compatible p (target p xs) v ∧ (contract d.sig d.family d.bindings).output p xs v

private def Service (d : Checked) (recur : Recur) :=
  ∀ f (q : OrderedPlan), d.group.members.find? (·.family == f) = some q →
    ∀ xs, arguments d.sig (d.family q.family).params xs → ∀ n,
      Allowed (fun w => Answers d q.toPlan xs w.value) (recur f xs n)

-- A parameter may precede the premise that supplies it. The final
-- environment must justify every print on the way back out of fill.
private def Finished (d : Checked) (q : OrderedPlan) (xs : Row) (r : Clause) (a : Frame) :=
  Answers d q.toPlan xs (act a.sub r.result) ∧
    ∀ i ∈ r.params, ∃ ty, Typed d.sig (a.sub i) ty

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

variable {d : Checked} {q : OrderedPlan} {r : Clause} {xs : Row}

private theorem fill_allowed {recur slots i s t ks n}
    (valid : Valid d) (member : q ∈ d.group.members) (clause : r ∈ q.clauses)
    (entry : arguments d.sig (d.family q.family).params xs)
    (service : Service d recur)
    (positions : ∀ (j : Nat) b, slots[j]? = some b → r.slots[i+j]? = some b)
    (checks : callsBy d.group.dispatch (fun _ _ _ => true) r ks (pending slots i) = true)
    (root : request s r.inputs = xs)
    (seen : ∀ j ∈ learn r.inputs, j ∈ ks)
    (facts : Established (contract d.sig d.family d.bindings) r s ks)
    (tracked : Tracks s t ks)
    (trace : Resumes d.group.dispatch q.toPlan r xs ks (pending slots i) s) :
    Allowed (Finished d q xs r) (Fold.fill (program d) recur slots i t n) := by
  obtain ⟨_,shape,profile⟩ := valid.profiles q member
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
      obtain ⟨term,printed,_⟩ := emit_of_typed typed
      apply consume (typed.charge_allowed _ _)
      intro left
      simp only [program,printed,Fold.require,bind_pure_comp]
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
        (valid.return_bound member clause call)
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

private theorem serves (valid : Valid d) (depth slots : Nat) :
    Service d (Fold.derive (program d) depth slots) := by
  induction depth generalizing slots with
  | zero => intro f q found xs inputs n; exact .short
  | succ depth ih =>
    intro f q found xs inputs n
    have member := List.mem_of_find?_eq_some found
    obtain ⟨r,args,selected,_,owner,root,tracked,trace⟩ := valid.first member inputs
    obtain ⟨_,shape,profile⟩ := valid.profiles q member
    have law := reentry valid.patterns member shape profile
    have facts : Established (contract d.sig d.family d.bindings) r
        (assignment args) (learn r.inputs) := by
      intro t eq
      apply law.enter owner
      rw [request_eq eq,root]
      exact inputs
    have checks := coversBy.calls (valid.coverage member).pass owner
    rw [← pending_zero] at checks trace
    simp only [Fold.derive,program,found,Fold.require,bind_done,selected]
    refine consume (pay_allowed inputs _) fun paid => ?_
    refine consume Fold.spend_valid fun left => ?_
    refine consume Fold.spend_valid fun next => ?_
    refine Allowed.bind (fill_allowed (i:=0) (slots:=r.slots) valid member owner inputs
      (ih next) (by simp) checks root (fun _ h => h) facts tracked trace) ?_
    intro frame finish
    have typed : Typed d.sig (act frame.sub r.result)
        (act (assignment xs) (d.family q.family).result) := finish.1.2.2
    exact consume (typed.charge_allowed (d:=d) _ _) fun _ => .ok finish.1

-- Field arity, declaration order and output inversion rule out every
-- non-budget failure, independently of the numeric limits supplied.
theorem derive_allowed (valid : Valid d) {f}
    (found : d.group.members.find? (·.family == f) = some q)
    (inputs : arguments d.sig (d.family f).params xs) (depth slots n : Nat) :
    Allowed (fun w => Typed d.sig w.value (act (assignment xs) (d.family f).result))
      (Fold.derive (program d) depth slots f xs n) := by
  have name : q.family = f := by simpa using List.find?_some found
  have validInputs : arguments d.sig (d.family q.family).params xs := by rwa [name]
  have step := serves valid depth slots _ _ found _ validInputs n
  apply step.weaken
  intro w done
  rw [←name]
  exact done.2.2

theorem run_allowed (valid : Valid d)
    (inputs : arguments d.sig (d.family d.group.root).params xs) :
    Allowed (fun w => Typed d.sig w.value (act (assignment xs) (d.family d.group.root).result))
      (Fold.run (program d) xs) := by
  obtain ⟨q,member,root⟩ := d.group.selected
  cases found : d.group.members.find? (·.family == d.group.root) with
  | none => exact (List.find?_eq_none.mp found _ member (beq_iff_eq.mpr root)).elim
  | some m =>
    unfold Fold.run
    exact consume Fold.spend_valid fun n => derive_allowed valid found inputs 256 2048 n

#print axioms derive_allowed
#print axioms run_allowed
end No.Coverage.Schedule.Data
