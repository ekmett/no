import MixedGround
import Quantitative

/- Recover the application charges of the actual printed LF spine. A
   role records grade and visibility independently. In particular, braces
   need not erase a constructor argument. -/
namespace No.Coverage.Schedule.Data
open RuleTree (Term Spine)
open Usage (Flow run)
open Quantitative (arg)

-- Supply an arbitrary flow at each lexical level. This includes open
-- arguments, even though the current schedule printer only emits trees.
def charge : List Role → (Nat → Flow) → Flow
  | [],_ => .skip
  | b::bs,f => .seq (arg b.1 (f 0)) (charge bs (fun i => f (i+1)))

theorem charge_append (ps qs : List Role) (f : Nat → Flow) (r) :
    run (charge (ps ++ qs) f) r = (run (charge ps f) r).bind
      (run (charge qs (fun i => f (i + ps.length)))) := by
  induction ps generalizing f r with
  | nil => simp [charge,run]
  | cons p ps ih =>
    cases step : run (arg p.1 (f 0)) r <;> simp [charge,run,step,ih,Nat.add_assoc]

private def Idle (t : Flow) := ∀ r, run t r = some r

private theorem idle_charge {ps : List Role} {f : Nat → Flow}
    (safe : ∀ i, i < ps.length → Idle (f i)) : Idle (charge ps f) := by
  induction ps generalizing f with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    have head := safe 0 (by simp)
    have tail := ih (f:=fun i => f (i+1)) fun i h => safe _ (by simp [h])
    intro r
    obtain ⟨q,h⟩ := p
    cases q <;> simp [charge,arg,run,head _,tail _]

-- Replace just one slot of an actual application. Other argument flows
-- may have arbitrarily nested structure, provided they preserve the budget.
theorem charge_slot {ps : List Role} {i : Nat} {b : Role} {f : Nat → Flow}
    (hit : ps[i]? = some b)
    (safe : ∀ j, j < ps.length → ∀ r, run (f j) r = some r) (body : Flow) :
    run (charge ps (fun j => if j = i then body else f j)) = run (arg b.1 body) := by
  induction ps generalizing i f with
  | nil => contradiction
  | cons p ps ih =>
    have tail (j : Nat) (hj : j < ps.length) : Idle (f (j+1)) := safe _ (by simp [hj])
    funext r
    cases i with
    | zero =>
      cases Option.some.inj hit
      have same : run (charge ps (fun i => f (i+1))) = some := funext (idle_charge tail)
      simp [charge,run,same]
    | succ i =>
      have head := safe 0 (by simp)
      have rest := ih (i:=i) (f:=fun j => f (j+1)) hit tail
      obtain ⟨q,h⟩ := p
      cases q <;> simp [charge,arg,run,head,rest]

-- A single open read tests all three grades independently of visibility.
theorem read_slot {ps : List Role} {i : Nat} {b : Role}
    (hit : ps[i]? = some b) (k : Nat) (r : Usage.Env) :
    run (charge ps (fun j => if j = i then .read k else .skip)) r =
      match b.1 with
      | .zero => some r
      | .one => if r[k]? = some true then some (r.set k false) else none
      | .many => none := by
  rw [charge_slot (f:=fun _ => .skip) hit (by intros; rfl)]
  cases b.1 <;> simp [arg,run]

theorem duplicate_read (a b : Bool) (k : Nat) (r : Usage.Env) :
    run (charge [(.one,a),(.one,b)] (fun _ => .read k)) r = none := by
  simp [charge,arg,run]
  intro hit
  simp [(List.getElem?_eq_some_iff.mp hit).choose]

-- The projected declaration of a rule is checked against every
-- original binder in Checked.roles. The output of a relation is its
-- single final visible, reusable argument in the schedule grammar.
inductive Declared (d : Checked) : String → List Role → Prop where
  | object {k decl name} : d.sig.lookup k = some decl → d.names[k/2]? = some name →
      Declared d name (decl.params.map Parameter.role)
  | rule {q : OrderedPlan} {r : Clause} : q ∈ d.group.members → r ∈ q.clauses →
      Corresponds r (d.parameters r) → Declared d r.name (r.slots.map slotRole)
  | relation {q : OrderedPlan} : q ∈ d.group.members →
      Declared d q.family (((d.family q.family).params.map Parameter.role) ++ [(.many,false)])

-- A flow is determined at each application by the declaration lookup
-- and the child flows in order, never by the argument's printed form.
inductive Charged (d : Checked) : Term → Flow → Prop where
  | app {name args ps} {f : Nat → Flow} : Declared d name ps →
      List.map Prod.fst args = ps.map Prod.snd →
      (∀ (i : Nat) (a : Bool × Term), args[i]? = some a → Charged d a.2 (f i)) →
      Charged d (.app name args) (charge ps f)

variable {d : Checked}

theorem Charged.residual {t f} (trace : Charged d t f) (r) : run f r = some r := by
  induction trace generalizing r with
  | @app name args ps flows decl visible _ ih =>
    have len : args.length = ps.length := by simpa using congrArg List.length visible
    apply idle_charge (ps:=ps) (f:=flows) _ r
    intro i h
    exact ih i _ (List.getElem?_eq_getElem (by rwa [len]))

-- The actual printed bit and flow at a lexical level determine the
-- same slot as the declaration. Substitute an arbitrary computation
-- into that position while leaving all sibling computations in place.
theorem Charged.slot {name args t} (trace : Charged d (.app name args) t)
    {i : Nat} {a : Bool × Term} (hit : args[i]? = some a) :
    ∃ ps f q, Declared d name ps ∧ t = charge ps f ∧ ps[i]? = some (q,a.1) ∧
      Charged d a.2 (f i) ∧ ∀ body,
        run (charge ps (fun j => if j = i then body else f j)) = run (arg q body) := by
  cases trace with
  | @app _ _ ps f decl visible children =>
    have eq := congrArg (fun xs => xs[i]?) visible
    simp only [List.getElem?_map,hit,Option.map_some] at eq
    obtain ⟨⟨q,h⟩,pos,rfl⟩ := Option.map_eq_some_iff.mp eq.symm
    refine ⟨ps,f,q,decl,rfl,pos,children _ _ hit,charge_slot pos ?_⟩
    have len : args.length = ps.length := by simpa using congrArg List.length visible
    intro j hj
    exact (children j _ (List.getElem?_eq_getElem (by rwa [len]))).residual

theorem Charged.unused {t f} (trace : Charged d t f) {counts}
    (path : Usage.Path f counts) (i) : counts i = 0 := by
  have := Usage.balance (trace.residual []) path i
  omega

private theorem application {name ps} {args : Spine} (decl : Declared d name ps)
    (visible : args.map Prod.fst = ps.map Prod.snd)
    (children : ∀ (i : Nat) (a : Bool × Term), args[i]? = some a → ∃ f, Charged d a.2 f) :
    ∃ f, Charged d (.app name args) f := by
  obtain ⟨fs,_,aligned⟩ := RuleTree.tabulate (P:=fun _ (a : Bool × Term) f => Charged d a.2 f) children
  refine ⟨_,.app (f:=fun i => fs[i]?.getD .blocked) decl visible ?_⟩
  intro i a hit
  obtain ⟨f,slot,read⟩ := aligned i a hit
  simpa [slot] using read

theorem emit_usage {x t} (printed : emit d x = some t) : ∃ f, Charged d t f := by
  refine emit_induct (R:=fun t => ∃ f, Charged d t f) printed ?_
  intro k decl name args lookup label visible sub
  apply application (.object lookup label)
  · simpa [Parameter.role,Function.comp_def] using visible
  · exact fun _ a hit => sub a (List.mem_of_getElem? hit)

-- Recover every printed clause argument at its original lexical slot,
-- including parameters that occur after a premise proof.
theorem Grounded.usage {family xs y t} (proof : Grounded d family xs y t) :
    ∃ f, Charged d t f := by
  induction proof with
  | @apply q r s args member clause _ len params placed _ ih =>
    have each (i : Nat) (b : Slot) (hit : r.slots[i]? = some b) :
        ∃ a, args[i]? = some a ∧ a.1 = (slotRole b).2 ∧ ∃ f, Charged d a.2 f := by
      cases b with
      | param h =>
        obtain ⟨t,⟨_,printed⟩,pos⟩ := params i h hit
        exact ⟨_,pos,rfl,emit_usage printed⟩
      | premise family xs result =>
        have mem : (⟨i,family,xs,result⟩ : Call) ∈ r.calls :=
          List.mem_filterMap.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩
        obtain ⟨t,pos⟩ := placed _ mem
        exact ⟨_,pos,rfl,ih _ mem _ pos⟩
    apply application (.rule member clause (d.roles _ member _ clause))
    · apply List.ext_getElem?; intro i
      by_cases lt : i < r.slots.length
      · have slot := List.getElem?_eq_getElem lt
        obtain ⟨a,pos,flag,_⟩ := each _ _ slot
        simp [List.getElem?_map,pos,slot,flag]
      · have bound := Nat.le_of_not_gt lt
        simp only [List.getElem?_map,List.getElem?_eq_none bound,
          List.getElem?_eq_none (show args.length ≤ i by rwa [len])]
        rfl
    · intro i a pos
      have lt : i < r.slots.length := len ▸ (List.getElem?_eq_some_iff.mp pos).choose
      obtain ⟨_,seen,_,usage⟩ := each i _ (List.getElem?_eq_getElem lt)
      cases Option.some.inj (seen.symm.trans pos)
      exact usage

theorem query_usage {args : Spine} {answer : Term}
    (flags : args.map Prod.fst = (d.family d.group.root).params.map Parameter.hidden)
    (fields : ∀ t ∈ args.map Prod.snd, ∃ f, Charged d t f)
    (out : ∃ f, Charged d answer f) :
    ∃ f, Charged d (.app d.group.root (args ++ [(false,answer)])) f := by
  obtain ⟨q,mem,root⟩ := d.group.selected
  have decl := Declared.relation (d:=d) mem
  rw [root] at decl
  apply application decl
  · simp [flags,Parameter.role,Function.comp_def]
  · intro i a hit
    rcases List.mem_append.mp (List.mem_of_getElem? hit) with sub | last
    · exact fields _ (List.mem_map_of_mem sub)
    cases List.mem_singleton.mp last
    exact out

#print axioms charge_append
#print axioms charge_slot
#print axioms read_slot
#print axioms duplicate_read
#print axioms Charged.residual
#print axioms Charged.slot
#print axioms Charged.unused
#print axioms emit_usage
#print axioms Grounded.usage
#print axioms query_usage
end No.Coverage.Schedule.Data
