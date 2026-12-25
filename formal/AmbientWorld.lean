import AmbientCoverage

/- A schema criterion that suffices for every admitted context. A
   payload sort can have any number of local values. Its rigid head must
   be outside every input and output constructor split of the group. -/
namespace No.Coverage.Schedule.Data.Live.Ambient

def apart (d : Checked) (ty : P) :=
  (head ty).isSome && d.group.members.all fun p =>
    head ty != head p.output && p.axes.all fun a => head ty != head a.domain

def payload (d : Checked) (ty : P) := prior d ty && apart d ty

def uniform (d : Checked) :=
  covers d [] && d.group.members.all fun p => p.world.all fun b =>
    supported d b && (Live.locals b).all fun t => payload d t.domain

private theorem stable {ty : P} (rigid : (head ty).isSome) (s) :
    head (act s ty) = head ty := by
  induction ty with
  | symbol => rfl
  | var => contradiction
  | app f _ ih _ => exact ih rigid

private theorem applied {d ty σ} (ok : payload d ty) (values : ∀ i, prior d (σ i)) :
    payload d (act σ ty) := by
  obtain ⟨safe,allowed⟩ := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  constructor
  · clear allowed ok
    induction ty with
    | symbol => exact safe
    | var i => exact values i
    | app f x ih jh =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp safe
      exact Bool.and_eq_true_iff.mpr ⟨ih l,jh r⟩
  · unfold apart
    rw [stable (Bool.and_eq_true_iff.mp allowed).1]
    exact allowed

private theorem localValues {d ctx start b args} (valid : Instance d ctx start b args)
    (i : Nat) : prior d (Live.replace ctx start b args i) := by
  rw [Live.replace]
  split
  · next localIndex =>
    obtain ⟨size,read⟩ := argumentsAt_iff.mp valid.2.2.2.1
    have bound : i < (formals b).length := by rw [← size,valid.1]; exact localIndex
    obtain ⟨x,hit,typed⟩ := read i _ (List.getElem?_eq_getElem bound)
    rw [assignment,hit,Option.getD_some]
    exact (has_append typed [] (fun _ _ => known)).2
  · rfl

theorem in_context {d ctx} {p : OrderedPlan} (ok : uniform d)
    (member : p ∈ d.group.members) (world : admits d ctx p) {field} (h : field ∈ ctx) :
    payload d field.2 := by
  have every := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ member
  simp only [List.all_eq_true,Bool.and_eq_true] at every
  have checked : p.world.all (supported d) := List.all_eq_true.mpr fun b hb => (every b hb).1
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp h
  have bound := (List.getElem?_eq_some_iff.mp pos).choose
  let j := ctx.length-1-i
  have prior : j < ctx.length := by unfold j; omega
  obtain ⟨b,hb,start,args,lo,hi,inst,_⟩ := instance_at checked world prior
  have inside : j-start < (Live.locals b).length := by omega
  have address := inst.field (List.getElem?_eq_getElem inside)
  rw [show ctx.length-1-(start+(j-start)) = i by unfold j at *; omega,pos] at address
  cases address
  exact applied ((every b hb).2 _ (List.getElem_mem inside)) (localValues inst)

private theorem added {d ctx} {p : OrderedPlan} (ok : uniform d)
    (member : p ∈ d.group.members) (world : admits d ctx p) {e} (entry : e ∈ locals d ctx) :
    apart d e.2.result := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp entry
  have bound := List.mem_range.mp h
  have yes := (Bool.and_eq_true_iff.mp (in_context ok member world (List.getElem_mem bound))).2
  simpa [apart,localType,env,bound,stable (Bool.and_eq_true_iff.mp yes).1] using yes

theorem repetitions {d ctx} {p : OrderedPlan} (ok : uniform d)
    (member : p ∈ d.group.members) (world : admits d ctx p) : covers d ctx := by
  have base := covered (Bool.and_eq_true_iff.mp ok).1
  have extra := fun e h => added ok member world (e:=e) h
  simp only [apart,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at extra
  have originalSig : extend d [] = d.sig := by simp [extend,locals]
  have before := base.rules
  rw [originalSig] at before
  simp only [covers,profile,Bool.and_eq_true,List.all_eq_true,and_assoc]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp base.valid).1,
    List.all_eq_true.mpr fun e h => (Bool.and_eq_true_iff.mp (in_context ok member world h)).1⟩,
    clauses_append before _,?_⟩
  intro q hq
  have inputs := base.inputs q hq
  have outputs := base.outputs q hq
  rw [originalSig] at inputs outputs
  exact ⟨base.steps q hq,base.shapesAt q hq,
    matchesInputs_append inputs (fun _ h => (extra _ h).1)
      (fun _ h => ((extra _ h).2 _ hq).2),
    matchesOutput_append outputs (fun _ h => ((extra _ h).2 _ hq).1),
    base.families q hq,base.unchanged q hq⟩

-- This is a judgment about the supplied plan alone. Match it to the
-- source separately, including the declaration order and block rows.
def checkPlan (text : String) : Option Checked := do
  let d ← declarationsAt text
  guard (eligible d && balancedGroup d && uniform d)
  return d

-- Any eligible derivation suffices. The answer is live whenever the
-- input is live, with exactly the same remaining levels.
abbrev Complete (d : Checked) : Prop :=
  (∀ p ∈ d.group.members, d.group.covered p) ∧ WellFounded d.group.Calls ∧
  ∀ (p : OrderedPlan), p ∈ d.group.members → ∀ (ctx : Context) (x : P),
    admits d ctx p → argumentsAt d.sig (env ctx) (d.family p.family).params [x] →
    ∃ y t, typed d ctx p.family x y ∧
      Fold.Execution d.group (argument d ctx) Fold.anyClause p.family [x] y t ∧
      ∀ bits : Usage.Env, bits.length ≤ (Levels.keys (ctx.map Prod.fst)).length →
        execute d ctx bits x = execute d ctx bits y

theorem complete_of_balance {d} (balance : balancedGroup d) (ok : uniform d) :
    Complete d := by
  have initial := (Bool.and_eq_true_iff.mp ok).1
  refine ⟨(covered initial).steps,terminates initial,?_⟩
  intro p member ctx x world typedInput
  obtain ⟨y,t,answer,proof⟩ :=
    exists_execution (repetitions ok member world) member typedInput
  exact ⟨y,t,Bool.and_eq_true_iff.mpr ⟨typedInput,answer⟩,proof,transport balance proof _⟩

theorem checked_plan {text d} (hit : checkPlan text = some d) :
    declarationsAt text = some d ∧ eligible d ∧ balancedGroup d ∧ uniform d ∧ Complete d := by
  simp [checkPlan,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨table,admitted,balance,ok⟩ := hit
  exact ⟨table,admitted,balance,ok,complete_of_balance balance ok⟩

theorem complete {metadata headers frozen plan d}
    (built : Live.check metadata headers frozen plan = some d) (ok : uniform d) :
    Complete d := by
  simp [Live.check,guard,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,_,_,⟨_,_,_,balance⟩,rfl⟩ := built
  exact complete_of_balance balance ok

#print axioms checked_plan
#print axioms complete
#print axioms in_context
#print axioms repetitions

end No.Coverage.Schedule.Data.Live.Ambient
