import SubjectCertificate

/- Replay the first contraction of a named dependent dispatch.
   A missing residual denotes a neutral subject only after the
   source and the entire incoming graph have checked. -/
namespace No.EventText.Subject
open Eliminators
open Explicit (Raw)

def Ready (d : DataBlock) (indices : List Raw) (t : Raw) : Prop :=
  ∃ j name f xs, d.ctors[j]? = some (name,f) ∧
    t = apps (.atom (objectKey (d.first+j))) xs ∧
    xs.length = (telescope f.dataRaw).1.length ∧
    indices.map indexKey = (indicesAt (objectKey (d.first+j),f.dataRaw) xs).map indexKey

private theorem own_indices {d : DataBlock} {j name f scope indices}
    (slot : d.ctors[j]? = some (name,f))
    (shape : telescope f.dataRaw = (scope,apps (.atom d.family.id) indices)) :
    indicesAt (objectKey (d.first+j),f.dataRaw) (variables scope.length 0) = indices := by
  obtain ⟨xs,eq,_,free⟩ := (direct_only (d.constructorAt slot).2).1
  rw [shape] at eq free
  have same : indices = xs := by
    simpa [spine_apps,spine] using congrArg (fun t => (spine t).2) eq
  subst xs
  simp only [indicesAt,shape,spine_apps,spine,List.nil_append]
  suffices indices.map (instantiate (variables scope.length 0).reverse 0) = indices.map id
    from this.trans (List.map_id _)
  apply List.map_congr_left
  intro t mem
  have h : Scoped scope.length t := (free t mem).2
  have eq : instantiate (variables scope.length 0).reverse 0 t = instantiate [] 0 t := by
    apply agree
    intro i hit
    have lt := h i hit
    simp [Eliminators.read,variables,lt]
  exact eq.trans ((serial_parallel [] t).symm)

theorem Goal.ready {d : DataBlock} {scope indices t mode out}
    (goal : Goal d scope indices t) (projection : d.projected mode = some out) :
    t = .var 0 ∨ Ready d indices t := by
  rcases goal with ⟨_,_,rfl⟩ | ⟨_,c,mem,shape,rfl⟩ | ⟨_,ns,hit,idx⟩
  · exact .inl rfl
  · obtain ⟨j,located⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨name,f,slot,rfl⟩ := actual_slot located
    exact .inr ⟨j,name,f,variables scope.length 0,slot,rfl,
      by simp [variables,shape],by rw [own_indices slot shape]⟩
  · obtain ⟨⟨_,v⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨j,name,f,xs,slot,eq,len,keys⟩ :=
      (IndexPositive.Subject.read_concrete ok).keys projection
    exact .inr ⟨j,name,f,xs,slot,eq,len,(IndexPositive.Subject.natural_keys idx).trans keys.symm⟩

#print axioms Goal.ready

def Source.op (s : Source) := operatorKey s.h s.extra s.d s.mode
def Source.algebra (s : Source) := bundle (s.rows.map fun g => Raw.atom g.key)
def Source.call (s : Source) :=
  apps (.atom s.op) ([s.motive] ++ s.indices ++ [s.subject,s.algebra])

def Source.fire (s : Source) := stepBy (List.map indexKey) s.d.family s.mode s.op

def Source.dispatch (s : Source) := underLams s.fire s.term

def Output (s : Source) (g : Graph) : Prop :=
  g.name = s.h.name ∧ g.goal = s.goal ∧ g.binders = s.binders ∧
  g.termBinders = []

private def observedResidual (s : Source) : Option String → Bool
  | none => s.dispatch.isNone
  | some text => (read s.h s.extra text).any fun g => decide
      (g.name = s.h.name ∧ g.goal = s.goal ∧ g.binders = s.binders ∧
       g.termBinders = [] ∧ s.dispatch = some g.term)

def observe (text dag : String) (mode : Rule) (after : Option String) : Bool :=
  (source text mode).any fun s =>
    (read s.h s.extra dag).any fun g => aligns s g && observedResidual s after

private theorem dispatch_eq (s : Source) :
    s.dispatch = (s.fire s.call).map (closeLams s.scope.length) := by
  change underLams s.fire (closeLams s.scope.length s.call) = _
  generalize s.scope.length = n
  induction n with
  | zero =>
    have last : s.call = .app (.app (apps (.atom s.op) ([s.motive] ++ s.indices))
        s.subject) s.algebra := by simp [Source.call,apps]
    rw [last,closeLams,underLams.eq_2 _ _ (by simp)]
    simp [closeLams]
  | succ n ih =>
    rw [closeLams,underLams,ih]
    cases s.fire s.call <;> rfl

theorem Source.neutral {s : Source} (h : s.subject = .var 0) : s.dispatch = none := by
  simp [dispatch_eq,Source.fire,stepBy,Source.call,spine_apps,spine,h,guard]
  rfl

-- The named opaque methods are genuine object slots. The projected
-- operator follows those slots and leaves every earlier case intact.
def Source.registry (s : Source) : Prefix :=
  let old := installed s.h.data
  {old with elim := fun k =>
    match old.elim k with
    | some old => some old
    | none => if k = s.op then some (s.d.family,s.mode) else none}

theorem Source.prior (s : Source) {k rule}
    (present : (installed s.h.data).elim k = some rule) : s.registry.elim k = some rule := by
  simp [Source.registry,present]

theorem Source.registered (s : Source) :
    (installed s.h.data).elim s.op = none ∧ s.registry.elim s.op = some (s.d.family,s.mode) := by
  have earlier := (List.getElem?_eq_some_iff.mp
    (s.h.history.slots s.d s.declared).caseAt).choose
  have ne : objectKey s.d.caseSlot ≠ s.op := by
    simp only [Source.op,operatorKey,methodKey,objectKey,if_neg
      (by rcases s.dependent with h | h <;> simp [h] : s.mode ≠ .simple)]
    omega
  have fresh : (installed s.h.data).elim s.op = none := by
    simp [installed,s.only,ne]
  exact ⟨fresh,by simp [Source.registry,fresh]⟩

theorem MethodAt.selected {s : Source} {g j f row fn out}
    (actual : MethodAt s g j f row)
    (pick : Eliminators.project s.algebra j
      (s.d.family.ctors.map (arm s.mode s.d.family.id s.d.family.indices.length)) =
        some (fn,out)) (env) :
    Forward env fn row.symbol.head := by
  have len : (s.d.family.ctors.map (arm s.mode s.d.family.id s.d.family.indices.length)).length =
      (s.rows.map fun e => Raw.atom e.key).length := by
    simpa [Source.methods,DataBlock.family,dataFamily] using s.method_count.symm
  obtain ⟨_,e,located,_,symbol,_⟩ := actual
  have member : (s.rows.map fun e => Raw.atom e.key)[j]? = some row.symbol.head := by
    change s.rows[j]? = some e at located
    simp [located,symbol,Global.symbol]
  exact bundle_projection len pick member (Forward.refl (p:=env))

#print axioms Source.registered
#print axioms MethodAt.selected

-- A predicate symbol cannot expose new products at the tail.
private theorem terminal_atom (t : Raw) (key d : Nat) :
    (telescope (instantiate [.atom key] d t)).2 =
      instantiate [.atom key] (d + (telescope t).1.length) (telescope t).2 := by
  induction t generalizing d with
  | pi q a b _ ih =>
    simp only [instantiate,telescope,List.length_cons]
    rw [ih,show d+1+(telescope b).1.length = d+((telescope b).1.length+1) by omega]
  | var i =>
    by_cases lt : i < d
    · simp [instantiate,telescope,lt]
    · cases e : i-d <;> simp [instantiate,Eliminators.read,telescope,lt,e,lift]
  | _ => rfl

-- The hypotheses occupy the newest slots. Neither the constructor
-- arguments nor its result indices can depend on their values.
private theorem terminal_fields (p k n : Nat) (xs calls is : List Raw)
    (scope : ∀ x ∈ is, Scoped (xs.length + calls.length) (lift calls.length 0 x)) :
    let depth := n + 1 + xs.length + calls.length
    let ctor := apps (.atom k) (variables xs.length calls.length)
    let result := apps (.var depth) (is.map (lift calls.length 0) ++ [ctor])
    instantiate (xs ++ calls).reverse 0 (instantiate [.atom p] depth result) =
      .app (apps (.atom p) (is.map (instantiate xs.reverse 0))) (apps (.atom k) xs) := by
  intro depth ctor result
  have slots := instantiate_variables xs calls.reverse []
  simp only [List.length_reverse,List.append_nil] at slots
  have ctorScope : Scoped depth ctor :=
    Scoped.apps (by simp [Scoped,refs]) (scoped_variables (by unfold depth; omega))
  have pred : instantiate [.atom p] depth (.var depth) = .atom p := by
    simp [instantiate,Eliminators.read,lift]
  have fixed : (is.map (lift calls.length 0)).map (instantiate [.atom p] depth) =
      is.map (lift calls.length 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hit
    exact ((scope x hit).mono (by unfold depth; omega)).instantiate_fixed _
  have cleared : (is.map (lift calls.length 0)).map (instantiate (calls.reverse ++ xs.reverse) 0) =
      is.map (instantiate xs.reverse 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simpa using cancel_lift calls.reverse xs.reverse 0 x
  unfold result
  rw [instantiate_apps_at,pred,List.map_append,fixed,List.map_singleton,
    ctorScope.instantiate_fixed,List.reverse_append,instantiate_apps,List.map_append,
    cleared,List.map_singleton]
  unfold ctor
  rw [instantiate_apps,slots]
  simp [instantiate,apps]

theorem MethodAt.terminal {s g j name f row xs} (atRow : MethodAt s g j f row)
    (slot : s.d.ctors[j]? = some (name,f))
    (count : List.length xs = (telescope f.dataRaw).1.length) :
    let c := (objectKey (s.d.first+j),f.dataRaw)
    instantiate (arguments s.mode s.d.family.id s.op c s.motive s.algebra xs).reverse 0
      (telescope row.symbol.ty).2 =
      .app (apps (.atom (predicateKey s.h)) (indicesAt c xs)) (apps (.atom c.1) xs) := by
  obtain ⟨_,e,_,_,sym,_,sig⟩ := atRow
  let c := (objectKey (s.d.first+j),f.dataRaw)
  let calls := (children s.mode s.d.family.id c).map (recurse s.op s.motive s.algebra xs)
  have valid : ctorOK s.d.family.id s.d.params.length c.2 := (s.d.constructorAt slot).2
  have ne : s.mode ≠ .simple := by rcases s.dependent with eq | eq <;> simp [eq]
  obtain ⟨params,is,result,_,terminal,free⟩ := branch_target valid s.mode
  rw [if_neg ne] at terminal
  have width : (telescope c.2).1.length = xs.length := count.symm
  have eq : indicesAt c xs = is.map (instantiate xs.reverse 0) := by
    simp [indicesAt,result,spine_apps,spine]
  let a := arm s.mode s.d.family.id s.d.params.length c
  have size : (telescope a).1.length = xs.length + calls.length := by
    simp [a,params,calls,children,width]
  have ready : ∀ x ∈ is, Scoped (xs.length + calls.length) (lift calls.length 0 x) := by
    intro x hit
    simpa [calls,children,width] using (free x hit).2
  change instantiate (xs ++ calls).reverse 0 (telescope row.symbol.ty).2 =
    .app (apps (.atom (predicateKey s.h)) (indicesAt c xs)) (apps (.atom c.1) xs)
  rw [sym]
  change instantiate (xs ++ calls).reverse 0 (telescope e.ty).2 = _
  rw [sig,methodType,terminal_atom,eq]
  change instantiate (xs ++ calls).reverse 0
    (instantiate [.atom (predicateKey s.h)] (s.d.params.length+1+(telescope a).1.length) (telescope a).2) = _
  rw [size,←spine_eq (telescope a).2]
  unfold a
  rw [terminal]
  simpa only [calls,children,List.length_map,List.length_zipIdx,width,Nat.add_assoc] using
    terminal_fields (predicateKey s.h) c.1 s.d.params.length xs calls is ready

#print axioms MethodAt.terminal

def Delivered (s : Source) (g : Graph) (rhs : Raw) : Prop :=
  ∃ j name f xs row fn,
    let c := (objectKey (s.d.first+j),Form.dataRaw f)
    let family := s.d.family
    let inputs := arguments s.mode family.id s.op c s.motive s.algebra xs
    let branch := arm s.mode family.id family.indices.length
    let method := apps fn inputs
    s.d.ctors[j]? = some (name,f) ∧
    xs.length = (telescope f.dataRaw).1.length ∧
    s.subject = apps (.atom c.1) xs ∧
    s.indices.map indexKey = (indicesAt c xs).map indexKey ∧
    MethodAt s g j f row ∧
    Eliminators.project s.algebra j (family.ctors.map branch) = some (fn,branch c) ∧
    rhs = closeLams s.scope.length method ∧
    Converted family (generated family) s.mode s.op s.call method ∧
    (∃ exact, CaseReduction s.registry g.term exact rhs) ∧
    (∀ env, Forward env rhs (closeLams s.scope.length (apps row.symbol.head inputs))) ∧
    (∀ env, Join env (.app (apps (.atom (predicateKey s.h)) s.indices) s.subject)
      (instantiate inputs.reverse 0 (telescope row.symbol.ty).2)) ∧
    (∀ child ∈ children s.mode family.id c,
      CallMatches family (generated family) s.mode s.op c child s.motive s.algebra xs s.indices) ∧
    ∀ flows algebra r rest, Usage.run (redexFlow s.mode c flows algebra) r = some rest →
      Usage.run (reductFlow s.mode family.id c flows algebra) r = some rest

private theorem close_forward {env a b} (step : Forward env a b) (n) :
    Forward env (closeLams n a) (closeLams n b) := by
  induction n with
  | zero => exact step
  | succ _ ih => exact .lam ih

variable {s : Source} {g : Graph}

private theorem contract {j name f xs}
    (slot : s.d.ctors[j]? = some (name,f))
    (arity : List.length xs = (telescope f.dataRaw).1.length)
    (subject : s.subject = apps (.atom (objectKey (s.d.first+j))) xs)
    (same : s.indices.map indexKey =
      (indicesAt (objectKey (s.d.first+j),f.dataRaw) xs).map indexKey) :
    let c := (objectKey (s.d.first+j),f.dataRaw)
    let branch := arm s.mode s.d.family.id s.d.family.indices.length
    ∃ fn, Eliminators.project s.algebra j (s.d.family.ctors.map branch) =
          some (fn,branch c) ∧
      s.fire s.call = some (apps fn (arguments s.mode s.d.family.id s.op c
        s.motive s.algebra xs)) := by
  obtain ⟨fn,pick,done⟩ := DataBlock.contract (s.d.constructorAt slot).1 arity same
    s.mode s.op s.motive s.algebra
  refine ⟨fn,pick,?_⟩
  simpa only [Source.fire,Source.call,apps,List.foldl_append,List.foldl_cons,
    List.foldl_nil,subject] using done

-- The semantic description of the endpoint needs no assumed
-- successful observation. The source slot fixes the projection.
theorem Delivered.exact {rhs} (out : Delivered s g rhs) : s.dispatch = some rhs := by
  obtain ⟨j,name,f,xs,row,fn,slot,arity,subject,same,_,picked,rfl,_⟩ := out
  obtain ⟨other,pick,fire⟩ := contract slot arity subject same
  obtain rfl := (Prod.mk.inj (Option.some.inj (pick.symm.trans picked))).1
  rw [dispatch_eq,fire]
  rfl

theorem Certificate.progress (cert : Certificate s g) :
    (s.subject = .var 0 ∧ s.dispatch = none) ∨
      ∃ rhs, s.dispatch = some rhs ∧ Delivered s g rhs := by
  obtain ⟨_,_,_,_,_,_,_,proj,_⟩ := cert.operator
  rcases s.goal_ok.ready proj with stuck | ⟨j,name,f,xs,slot,subject,arity,same⟩
  · exact .inl ⟨stuck,Source.neutral stuck⟩
  obtain ⟨_,row,_,actual⟩ := cert.arms j name f slot
  have atSlot := (s.d.constructorAt slot).1
  obtain ⟨fn,pick,hit⟩ := contract slot arity subject same
  let c := (objectKey (s.d.first+j),f.dataRaw)
  let inputs := arguments s.mode s.d.family.id s.op c s.motive s.algebra xs
  obtain ⟨exact,step⟩ := converted_forward s.registered.2 hit
  have first : g.term = closeLams s.scope.length s.call := cert.aligned.2.2.2.1
  refine .inr ⟨closeLams s.scope.length (apps fn inputs),by rw [dispatch_eq,hit]; rfl,
    j,name,f,xs,row,fn,slot,arity,subject,same,actual,pick,rfl,
    checked_conversion s.d.valid_products hit,
    ⟨closeLams s.scope.length exact,by rw [first]; exact step.close _⟩,
    fun env => close_forward (applied (actual.selected pick env) inputs) _,?_,?_,?_⟩
  · intro env
    obtain ⟨mid,left,right⟩ := join_args same env (.atom (predicateKey s.h))
    rw [actual.terminal slot arity,subject]
    exact ⟨_,.app left .refl,.app right .refl⟩
  · exact fun child inside =>
      calls_match s.d.valid_products (List.mem_of_getElem? atSlot) xs arity inside
        s.op s.motive s.algebra s.indices (s.arity.trans s.d.indexCount.symm)
  · exact fun _ _ _ _ => preserve_usage _

#print axioms Delivered.exact
#print axioms Certificate.progress

def Outcome (s : Source) (g : Graph) : Option String → Prop
  | none => s.subject = .var 0
  | some text => ∃ r, read s.h s.extra text = some r ∧ Checked s.h s.extra text r ∧
      Roots s.h s.extra text r ∧ Output s r ∧ Delivered s g r.term

private theorem residual_iff (cert : Certificate s g) (after : Option String) :
    observedResidual s after ↔ Outcome s g after := by
  rcases after with _ | text
  · simp only [observedResidual,Option.isNone_iff_eq_none,Outcome]
    refine ⟨?_,Source.neutral⟩
    intro missed
    rcases cert.progress with ok | ⟨_,someStep,_⟩
    · exact ok.1
    · rw [missed] at someStep; contradiction
  · simp only [observedResidual,Option.any_eq_true,decide_eq_true_eq,Outcome]
    constructor
    · rintro ⟨r,hit,name,goal,tags,term,found⟩
      refine ⟨r,hit,checked hit,read_roots hit,⟨name,goal,tags,term⟩,?_⟩
      rcases cert.progress with ⟨_,stuck⟩ | ⟨rhs,step,delivered⟩
      · rw [found] at stuck; contradiction
      · exact (Option.some.inj (step.symm.trans found)) ▸ delivered
    · rintro ⟨r,hit,_,_,⟨name,goal,tags,term⟩,delivery⟩
      exact ⟨r,hit,name,goal,tags,term,delivery.exact⟩

theorem observe_iff {text dag mode after} :
    observe text dag mode after ↔
      ∃ s g, source text mode = some s ∧ read s.h s.extra dag = some g ∧ s.mode = mode ∧
        Checked s.h s.extra dag g ∧ Roots s.h s.extra dag g ∧ Certificate s g ∧ Outcome s g after := by
  simp only [observe,Option.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨s,src,g,graph,aligned,output⟩
    have ok : accept text dag mode := by simp [accept,src,graph,aligned]
    obtain ⟨s',g',src',graph',eq,decl,roots,cert⟩ := certified ok
    obtain rfl := Option.some.inj (src'.symm.trans src)
    obtain rfl := Option.some.inj (graph'.symm.trans graph)
    exact ⟨_,_,src,graph,eq,decl,roots,cert,(residual_iff cert after).mp output⟩
  · rintro ⟨s,g,src,graph,_,_,_,cert,output⟩
    exact ⟨s,src,g,graph,(matchesOutput_iff ..).mpr cert.aligned,
      (residual_iff cert after).mpr output⟩

#print axioms observe_iff
end No.EventText.Subject
