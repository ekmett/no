import RuleReplay
import ScheduleGroup

/- On a free constructor signature the indexed schedule and rule tree
   retain the same clause telescopes. Read the original argument levels,
   including hidden parameters and proof arguments, in both directions. -/
namespace No.Coverage.Schedule.Ground
open No.RuleTree (Tree Term Spine Signature Output encode)

def symbol (ns : List String) (name : String) := P.symbol (2 * ns.idxOf name)

def pattern (ns : List String) : Output → P
  | .alias i => .var i
  | .make name xs => (xs.map P.var).foldl P.app (symbol ns name)

def slot : RuleTree.Binder → Slot
  | .param h _ => .param h
  | .call f u v => .premise f [.var u] (.var v)

def project (ns : List String) (r : RuleTree.Clause) : Clause :=
  ⟨r.name,r.telescope.map slot,[pattern ns (.make r.ctor r.fields)],pattern ns r.result⟩

-- The tree has only visible constructor applications. Hidden arguments
-- are retained separately at the clause slots that supply them.
def quoteTerm (ns : List String) : Term → P
  | .app name args =>
    (args.map fun a => quoteTerm ns a.2).foldl P.app (symbol ns name)
decreasing_by
  rename_i h
  have smaller := List.sizeOf_lt_of_mem h
  cases a
  simp at smaller ⊢
  omega

def substitution (ns : List String) (a : Spine) : Sub := fun i =>
  ((RuleTree.read a i).map (quoteTerm ns)).getD (.var i)

variable {ns : List String} {g : Group} {p : RuleTree.Plan} {r : RuleTree.Clause}

private theorem at_level {i a t} (hit : RuleTree.read a i = some t) :
    substitution ns a i = quoteTerm ns t := by simp [substitution,hit]

private theorem inst {a o t} (ok : RuleTree.Inst a o t) :
    act (substitution ns a) (pattern ns o) = quoteTerm ns t := by
  cases o with
  | alias i => exact at_level ok
  | make name xs =>
    obtain ⟨op,args⟩ := t
    obtain ⟨rfl,len,hits⟩ := ok
    rw [quoteTerm,pattern,instantiate]
    refine congrArg (List.foldl P.app (symbol ns op)) ?_
    apply List.ext_getElem (by simp [len])
    intro i hi _
    obtain ⟨t,hit,elt⟩ := hits i _ (List.getElem?_eq_getElem (by simpa using hi))
    simp only [List.getElem_map]
    rw [at_level hit,(List.getElem?_eq_some_iff.mp elt).choose_spec]

-- A scheduled call is found by its proof level. It does not have to be
-- adjacent to its result parameter or to the preceding proof.
private theorem call_iff {c} :
    c ∈ (project ns r).calls ↔ ∃ k ∈ r.calls,
      c = ⟨k.position,k.family,[.var k.input],.var k.result⟩ := by
  simp only [Clause.calls,List.mem_filterMap]
  constructor
  · rintro ⟨⟨b,i⟩,mem,hit⟩
    have atIx := List.mk_mem_zipIdx_iff_getElem?.mp mem
    simp only [project,List.getElem?_map,Option.map_eq_some_iff] at atIx
    obtain ⟨u,atIx,rfl⟩ := atIx
    cases u with
    | param => contradiction
    | call f x y =>
      cases hit
      exact ⟨⟨i,f,x,y⟩,RuleTree.call_iff.mpr atIx,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨(.premise k.family [.var k.input] (.var k.result),k.position),
      List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [project,RuleTree.call_iff.mp hk,slot]),rfl⟩

deriving instance DecidableEq for Slot, Clause

private def choices (ns : List String) (ty : String) (sig : Signature) (xs : List Choice) :=
  sig.length == xs.length && (sig.zip xs).all fun ((name,n),(t,a)) =>
    let args := vars t
    args.length == n && decide (a = symbol ns ty ∧ t = pattern ns (.make name args))

-- Compare constructor binders up to renaming, while every recursive
-- field still has a declared unrestricted domain and exactly one slot.
private def free (ns : List String) (p : RuleTree.Plan) (q : OrderedPlan) : Bool :=
  match q.axes with
  | [a] =>
    q.world.isEmpty && q.positions == [0] &&
    decide (q.inputs = [.var 0] ∧ a.input = .var 0 ∧
      a.domain = symbol ns p.src ∧ q.output = symbol ns p.dst) &&
    choices ns p.src p.inputs a.choices && choices ns p.dst p.outputs q.choices &&
    decide ((q.fields.map Field.level).Perm (a.choices.flatMap fun b => vars b.1)) &&
    q.fields.all fun f => f.args.isEmpty && decide (f.grade = .many ∧ f.domain = a.domain)
  | _ => false

private def declarations (ns : List String) (g : Group) (p : RuleTree.Plan) : Bool :=
  let labels := p.src :: p.inputs.map Prod.fst ++
    (if p.src = p.dst then [] else p.dst :: p.outputs.map Prod.fst)
  decide (g.root = p.family ∧ ns.Perm labels ∧
    (g.members.map fun q => q.family).Perm p.families) &&
  g.members.all fun q => q.names == ns && free ns p q &&
    decide (q.clauses = (p.rules.filter fun r => r.family == q.family).map (project ns))

structure Linked (ns : List String) (g : Group) (p : RuleTree.Plan) : Prop where
  valid : RuleTree.validate p = true
  recursive : g.recursive = true
  same : declarations ns g p = true

private theorem Linked.rules (ok : Linked ns g p) {q} (hq : q ∈ g.members) :
    q.clauses = (p.rules.filter fun r => r.family == q.family).map (project ns) := by
  have all := (Bool.and_eq_true_iff.mp ok.same).2
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all q hq)).2

private theorem Linked.member (ok : Linked ns g p) (hr : r ∈ p.rules) :
    ∃ q ∈ g.members, q.family = r.family ∧ project ns r ∈ q.clauses := by
  have known := (RuleTree.members ((RuleTree.coverage ok.valid).1 _ hr)).1
  have labels := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.same).1
  obtain ⟨q,hq,fam⟩ := List.mem_map.mp (labels.2.2.mem_iff.mpr known)
  exact ⟨q,hq,fam,by rw [ok.rules hq]; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,by simp [fam]⟩)⟩

private theorem Linked.named (ok : Linked ns g p) {op} (mem : op ∈ p.inputs) :
    op.1 ∈ ns := by
  have labels := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.same).1
  apply labels.2.1.mem_iff.mpr
  simp only [List.mem_cons,List.mem_append]
  exact .inl (.inr (List.mem_map_of_mem mem))

private theorem closed_quote (ns : List String) (t : Term) : Closed (quoteTerm ns t) := by
  induction t using quoteTerm.induct with
  | case1 name args ih =>
    have applyAll (xs : Row) (terms : ∀ x ∈ xs, Closed x) (f : P) (ok : Closed f) :
        Closed (xs.foldl P.app f) := by
      induction xs generalizing f with
      | nil => exact ok
      | cons x xs next =>
        obtain ⟨xok,rest⟩ := List.forall_mem_cons.mp terms
        exact next rest _ (by simp only [Closed,vars,List.append_eq_nil_iff]; exact ⟨ok,xok⟩)
    rw [quoteTerm]
    refine applyAll _ ?_ (symbol ns name) rfl
    rintro _ hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ih a ha

private theorem covered_choice {ty sig xs op}
    (ok : choices ns ty sig xs = true) (h : op ∈ sig) :
    ∃ q ∈ xs, (vars q.1).length = op.2 ∧ q.2 = symbol ns ty ∧
      q.1 = pattern ns (.make op.1 (vars q.1)) := by
  obtain ⟨len,each⟩ := Bool.and_eq_true_iff.mp ok
  have size : sig.length = xs.length := beq_iff_eq.mp len
  rw [← List.map_fst_zip (l₂:=xs) (Nat.le_of_eq size)] at h
  obtain ⟨⟨op,q⟩,hit,rfl⟩ := List.mem_map.mp h
  have mem : q ∈ xs := by
    rw [← List.map_snd_zip (l₁:=sig) (Nat.le_of_eq size.symm)]
    exact List.mem_map_of_mem hit
  have paired := List.all_eq_true.mp each _ hit
  exact ⟨q,mem,by simpa using paired⟩

-- The input constructor slots are lexical levels of the axis. Match
-- them to each node's ordered children, independently of the output.
theorem Linked.input {q : OrderedPlan} (ok : Linked ns g p) (member : q ∈ g.members)
    (t : Tree p.inputs) : Input q.toPlan [quoteTerm ns (encode t)] := by
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok.same).2 _ member
  have aligned : free ns p q = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  unfold free at aligned
  split at aligned <;> try contradiction
  rename_i a one
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at aligned
  obtain ⟨⟨⟨⟨⟨_,inputs,focus,domain,_⟩,constructors⟩,_⟩,_⟩,fields⟩ := aligned
  refine ⟨by rw [inputs]; rfl,List.forall_mem_singleton.mpr (closed_quote _ _),?_⟩
  intro b hb
  rw [one] at hb
  obtain rfl := List.mem_singleton.mp hb
  rw [focus,domain]
  change Canonical q.toPlan b (quoteTerm ns (encode t)) (symbol ns p.src)
  have shape := Group.shaped ok.recursive member
  have fresh := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2
  have separate : (b.choices.flatMap fun c => vars c.1).Nodup := by
    rw [one] at fresh
    simpa using (List.nodup_append.mp fresh).2.1
  induction t with
  | node op ts ih =>
    obtain ⟨c,mem,arity,sort,head⟩ := covered_choice constructors op.property
    have unique := (List.pairwise_flatMap.mp separate).1 c mem
    rw [RuleTree.encode,quoteTerm]
    refine canonical_node mem sort head unique (by simp [arity]) ?_ (fun _ => rfl) ?_
    · exact fun f hf => (fields f hf).2.2.trans domain
    · intro v hv
      obtain ⟨arg,ha,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact ih i

-- Recover the *same* clause application by reading its spine. The
-- recursive hypothesis at a call uses the earlier input and answer slots.
theorem scheduled (ok : Linked ns g p) {f x y d} (ground : RuleTree.Ground p f x y d) :
    Group.Derives g f [quoteTerm ns (encode x)] (quoteTerm ns (encode y)) := by
  induction ground using RuleTree.Ground.rec (motive_2 := fun a _ b _ =>
    ∀ f i j, b = .call f i j → Group.Derives g f [substitution ns a i] (substitution ns a j)) with
  | input | output => intros; contradiction
  | premise _ _ hx hy _ _ ih =>
    rename_i f i j heq
    cases heq
    rw [at_level hx,at_level hy]
    exact ih
  | @apply r a x y mem len _ left right ih =>
    obtain ⟨q,hq,fam,clause⟩ := ok.member mem
    rw [←fam,←inst left,←inst right]
    refine Group.Derives.apply (s:=substitution ns a) hq clause ?_ ?_
    · intro i hi
      obtain ⟨⟨b,k⟩,hk,e⟩ := List.mem_filterMap.mp hi
      cases b <;> cases e
      have bound := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hk)).1
      have lt : i < a.length := by simpa [project,len] using bound
      simp only [substitution,RuleTree.read,List.getElem?_eq_getElem lt,Option.map_some,
        Option.getD_some]
      exact closed_quote _ _
    · intro c hc
      obtain ⟨k,hk,rfl⟩ := call_iff.mp hc
      exact ih _ _ (RuleTree.call_iff.mp hk) _ _ _ rfl

private theorem address {x : String} (mem : x ∈ ns) : ns[ns.idxOf x]? = some x := by
  induction ns with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; simp
    · rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

private def unpack : P → P × Row
  | .app f x => let (h,as) := unpack f; (h,as ++ [x])
  | h => (h,[])

private theorem unpack_fold (xs : Row) (h : P) :
    unpack (xs.foldl P.app h) = ((unpack h).1,(unpack h).2 ++ xs) := by
  induction xs generalizing h with
  | nil => simp
  | cons x xs ih => simp [ih,unpack]

private theorem constructor_eq {l r : String} {xs ys : Row} (left : l ∈ ns) (right : r ∈ ns)
    (eq : xs.foldl P.app (symbol ns l) = ys.foldl P.app (symbol ns r)) :
    l = r ∧ xs = ys := by
  have result := congrArg unpack eq
  simp only [symbol,unpack_fold,unpack,List.nil_append,Prod.mk.injEq,P.symbol.injEq] at result
  have id : ns.idxOf l = ns.idxOf r := by omega
  exact ⟨Option.some.inj ((address left).symm.trans (id ▸ address right)),result.2⟩

private theorem input {s : Sub} {t : Tree p.inputs}
    (ok : Linked ns g p) (valid : r.valid p = true)
    (eq : act s (pattern ns (.make r.ctor r.fields)) = quoteTerm ns (encode t)) :
    (r.ctor,r.fields.length) = RuleTree.head t ∧
    ∀ i ∈ r.fields, ∃ u, RuleTree.child r t i = some u ∧ s i = quoteTerm ns (encode u) := by
  obtain ⟨op,args⟩ := t
  have fresh := (List.nodup_append.mp (RuleTree.schedule valid).1).1
  have known : (r.ctor,r.fields.length) ∈ p.inputs := by
    simp only [RuleTree.Clause.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.1.1.1.1.1
  rw [pattern,instantiate,RuleTree.encode,quoteTerm] at eq
  obtain ⟨name,values⟩ := constructor_eq (ok.named known) (ok.named op.property) eq
  have len : r.fields.length = op.val.2 := by simpa using congrArg List.length values
  refine ⟨Prod.ext name len,?_⟩
  intro i hi
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp hi
  have lt : j < op.val.2 := by rw [←len]; exact (List.getElem?_eq_some_iff.mp get).1
  have found := congrArg (fun xs => xs[j]?) values
  exact ⟨args ⟨j,lt⟩,by simp [RuleTree.child,RuleTree.field_index fresh get,lt],
    by simpa [get,List.getElem?_ofFn,lt] using found⟩

-- Each call binds a fresh answer parameter. Keep the proof under its
-- original family and use the parameter level to address the answer.
private theorem gather {s : Sub} {t : Tree p.inputs} {cs : List RuleTree.Call}
    (fresh : (cs.map RuleTree.Call.result).Nodup)
    (steps : ∀ c ∈ cs, ∃ x y d, RuleTree.child r t c.input = some x ∧
      s c.result = quoteTerm ns (encode y) ∧ RuleTree.Ground p c.family x y d) :
    ∃ env, RuleTree.Evidence p r t cs env ∧ ∀ i ∈ cs.map RuleTree.Call.result,
      ∃ y, env.lookup i = some y ∧ s i = quoteTerm ns (encode y) := by
  induction cs with
  | nil => exact ⟨[],by simp [RuleTree.Evidence]⟩
  | cons c cs ih =>
    obtain ⟨x,y,d,get,eq,proof⟩ := steps c (by simp)
    obtain ⟨apart,unique⟩ := List.nodup_cons.mp fresh
    obtain ⟨vs,prior,known⟩ := ih unique (fun k h => steps k (List.mem_cons_of_mem _ h))
    have old (i) (hi : i ∈ cs.map RuleTree.Call.result) :
        ((c.result,y)::vs).lookup i = vs.lookup i := by
      have ne : i ≠ c.result := fun h => apart (h ▸ hi)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    refine ⟨(c.result,y)::vs,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | more
      · exact ⟨x,y,d,get,by simp,proof⟩
      · rw [old _ (List.mem_map_of_mem more)]
        exact prior k more
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | more
      · exact ⟨y,by simp,eq⟩
      · rw [old _ more]
        exact known i more

private theorem output {s : Sub} {o : Output} {keys : List Nat}
    {sig : Signature} {env : RuleTree.Env sig}
    (valid : o.valid sig keys = true)
    (known : ∀ i ∈ keys, ∃ y, env.lookup i = some y ∧ s i = quoteTerm ns (encode y)) :
    ∃ y, o.construct env = some y ∧ act s (pattern ns o) = quoteTerm ns (encode y) := by
  cases o with
  | alias i => exact known i (by simpa [Output.valid] using valid)
  | make name ids =>
    obtain ⟨y,built⟩ := RuleTree.output_covered valid env (by
        intro i hi
        obtain ⟨_,hit,_⟩ := known i hi
        obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
        simp)
    refine ⟨y,built,?_⟩
    simp [Output.valid] at valid
    simp [Output.construct,Option.bind_eq_some_iff] at built
    obtain ⟨us,args,built⟩ := built
    split at built <;> cases built
    obtain ⟨len,atIx⟩ := RuleTree.picked args
    rw [pattern,instantiate,RuleTree.encode,quoteTerm]
    refine congrArg (List.foldl P.app (symbol ns name)) ?_
    apply List.ext_getElem (by simp [len])
    intro i hi _
    have idx : i < ids.length := by simpa using hi
    obtain ⟨y,lookup,eq⟩ := known ids[i] (valid.2 _ (List.getElem_mem idx))
    obtain ⟨lt,atY⟩ := List.getElem?_eq_some_iff.mp ((atIx i _ (List.getElem?_eq_getElem idx)).trans lookup)
    simp [eq,atY]

-- Recover every hidden and named value of this exact instance. The
-- original telescope, including its premise slots, determines the spine.
theorem realize (ok : Linked ns g p) {s : Sub} {t : Tree p.inputs} (hr : r ∈ p.rules)
    (eq : act s (pattern ns (.make r.ctor r.fields)) = quoteTerm ns (encode t))
    (premises : ∀ c ∈ r.calls, ∀ x : Tree p.inputs,
      s c.input = quoteTerm ns (encode x) →
      ∃ y d, s c.result = quoteTerm ns (encode y) ∧ RuleTree.Ground p c.family x y d) :
    ∃ y a, act s (pattern ns r.result) = quoteTerm ns (encode y) ∧
      RuleTree.Ground p r.family t y (.app r.name a) ∧
      Agree s (substitution ns a) (project ns r).params := by
  have valid := (RuleTree.coverage ok.valid).1 _ hr
  obtain ⟨shape,inputs⟩ := input ok valid eq
  obtain ⟨fresh,_,calls,out⟩ := RuleTree.schedule valid
  obtain ⟨env,evidence,known⟩ := gather (s:=s) (r:=r) (p:=p) (t:=t) (ns:=ns)
    (List.nodup_append.mp fresh).2.1 (by
      intro c hc
      obtain ⟨x,get,exactInput⟩ := inputs _ (calls _ hc).2.2.1
      obtain ⟨y,d,hit,gnd⟩ := premises c hc x exactInput
      exact ⟨x,y,d,get,hit,gnd⟩)
  obtain ⟨y,built,answer⟩ := output out known
  obtain ⟨a,len,slots⟩ := RuleTree.fill valid shape evidence
  refine ⟨y,a,answer,RuleTree.apply_spine hr valid shape len slots built,?_⟩
  intro i hi
  obtain ⟨⟨b,k⟩,hk,e⟩ := List.mem_filterMap.mp hi
  have atIx := List.mk_mem_zipIdx_iff_getElem?.mp hk
  simp only [project,List.getElem?_map,Option.map_eq_some_iff] at atIx
  obtain ⟨u,atIx,rfl⟩ := atIx
  cases u <;> cases e
  obtain ⟨_,ha,placed⟩ := slots i _ atIx
  rcases RuleTree.parameter valid atIx with ⟨field,_⟩ | ⟨result,_⟩
  · obtain ⟨x,child,eq⟩ := inputs i field
    obtain ⟨z,child',rfl⟩ := placed.1 field
    cases Option.some.inj (child.symm.trans child')
    simp [substitution,RuleTree.read,ha,eq]
  · obtain ⟨x,get,eq⟩ := known i result
    obtain ⟨z,get',rfl⟩ := placed.2 result
    cases Option.some.inj (get.symm.trans get')
    simp [substitution,RuleTree.read,ha,eq]

private theorem ground {f xs v} (ok : Linked ns g p) (proof : Group.Derives g f xs v)
    (t : Tree p.inputs) (root : xs = [quoteTerm ns (encode t)]) :
    ∃ y d, v = quoteTerm ns (encode y) ∧ RuleTree.Ground p f t y d := by
  induction proof generalizing t with
  | @apply q r s hq hr _ _ ih =>
    rw [ok.rules hq] at hr
    obtain ⟨rule,mem,rfl⟩ := List.mem_map.mp hr
    obtain ⟨mem,family⟩ := List.mem_filter.mp mem
    have eq := List.cons.inj root
    obtain ⟨y,a,answer,gnd,_⟩ := realize (s:=s) ok mem eq.1 (by
      intro c hc x same
      exact ih _ (call_iff.mpr ⟨c,hc,rfl⟩) x (congrArg (fun v => [v]) same))
    rw [← beq_iff_eq.mp family]
    exact ⟨y,_,answer,gnd⟩

theorem adequate (ok : Linked ns g p) (f : String) (t : Tree p.inputs) (v : P) :
    Group.Derives g f [quoteTerm ns (encode t)] v ↔
      ∃ y d, v = quoteTerm ns (encode y) ∧ RuleTree.Ground p f t y d := by
  refine ⟨fun h => ground ok h t rfl,?_⟩
  rintro ⟨y,d,rfl,h⟩
  exact scheduled ok h

-- On typed results the dictionary loses neither a constructor name nor
-- a child. The equivalence therefore applies also to a fixed output.
private theorem faithful (ok : Linked ns g p) {x y : Tree p.outputs}
    (eq : quoteTerm ns (encode x) = quoteTerm ns (encode y)) : x = y := by
  have named {op} (mem : op ∈ p.outputs) : op.1 ∈ ns := by
    by_cases same : p.src = p.dst
    · have valid := ok.valid
      simp only [RuleTree.validate,Bool.and_eq_true,decide_eq_true_eq] at valid
      exact ok.named ((valid.1.1.1.1.2.resolve_left (not_not_intro same)).symm ▸ mem)
    · have labels := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.same).1
      apply labels.2.1.mem_iff.mpr
      apply List.mem_append_right
      rw [if_neg same]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
  induction x generalizing y with
  | node op xs ih =>
    obtain ⟨other,ys⟩ := y
    simp only [RuleTree.encode,quoteTerm] at eq
    obtain ⟨name,values⟩ := constructor_eq (named op.property) (named other.property) eq
    have len : op.val.2 = other.val.2 := by simpa using congrArg List.length values
    obtain rfl : op = other := Subtype.ext (Prod.ext name len)
    have same : xs = ys := by
      funext j
      apply ih j
      simpa [List.getElem?_ofFn,j.isLt] using congrArg (fun us => us[j.val]?) values
    rw [same]

theorem typed (ok : Linked ns g p) (f : String) (t : Tree p.inputs) (u : Tree p.outputs) :
    Group.Derives g f [quoteTerm ns (encode t)] (quoteTerm ns (encode u)) ↔
      ∃ d, RuleTree.Ground p f t u d := by
  rw [adequate ok]
  constructor
  · rintro ⟨y,d,eq,h⟩
    exact ⟨d,faithful ok eq ▸ h⟩
  · rintro ⟨d,h⟩
    exact ⟨u,d,rfl,h⟩

-- A singleton schedule uses exactly the same named call relation. Its
-- reader has already filled in the family omitted at each direct call.
def readSchedule (text : String) : Option Group := do
  if text.startsWith "NO-SCHEDULE-GROUP-1 " then parseGroup text
  else
    let q ← parseOrdered text
    return ⟨q.family,[q],q,by simp,rfl⟩

structure Parsed {α : Type} (reader : String → Option α) (text : String) (value : α) : Prop where
  exact : reader text = some value

structure Checked (schedule rules : String) where
  group : Group
  plan : RuleTree.Plan
  names : List String
  scheduled : Parsed readSchedule schedule group
  parsed : Parsed RuleTree.decode rules plan
  link : Linked names group plan

def check (schedule rules : String) : Except String (Checked schedule rules) := do
  match hs : readSchedule schedule with
  | none => throw "invalid indexed schedule"
  | some g =>
    match hp : RuleTree.decode rules with
    | none => throw "invalid rule tree"
    | some p =>
      let ns := (g.members.head?.map fun q => q.names).getD []
      if valid : RuleTree.validate p then
        if same : declarations ns g p then
          if recursive : g.recursive then
            return ⟨g,p,ns,⟨hs⟩,⟨hp⟩,valid,recursive,same⟩
          else throw "recursive schedule coverage or descent failed"
        else throw "schedule and rule tree disagree on families, constructors or clauses"
      else throw "rule tree failed coverage or telescope checks"

variable {schedule rules : String} (checked : Checked schedule rules)

-- The checked declarations supply the canonical input evidence for
-- every tree of the source signature, even when that sort has no leaf.
theorem complete {q} (member : q ∈ checked.group.members) (t : Tree checked.plan.inputs) :
    ∃ y : Result q.toPlan [quoteTerm checked.names (encode t)], ∃ u d,
      y.val = quoteTerm checked.names (encode u) ∧
      RuleTree.Ground checked.plan q.family t u d := by
  obtain ⟨y,h⟩ := Group.complete checked.link.recursive member (checked.link.input member t)
  exact ⟨y,(adequate checked.link q.family t y.val).mp h⟩

-- The bounded producer may choose among overlapping clauses. Its own
-- output has a scheduled derivation, without any uniqueness assumption.
theorem certified {input text} (ok : RuleTree.Replay.issue checked.plan input = some text) :
    ∃ t u d, RuleTree.Replay.render (encode t) = input ∧
      RuleTree.Ground checked.plan checked.plan.family t u d ∧
      Group.Derives checked.group checked.group.root
        [quoteTerm checked.names (encode t)] (quoteTerm checked.names (encode u)) ∧
      text = RuleTree.Replay.statement checked.plan t u d := by
  obtain ⟨t,u,d,given,_,proof,stmt⟩ := RuleTree.Replay.issued checked.link.valid ok
  have family := (of_decide_eq_true (Bool.and_eq_true_iff.mp checked.link.same).1).1
  rw [family]
  exact ⟨t,u,d,given,proof,scheduled checked.link proof,stmt⟩

#print axioms scheduled
#print axioms realize
#print axioms adequate
#print axioms typed
#print axioms Linked.input
#print axioms complete
#print axioms certified

end No.Coverage.Schedule.Ground
