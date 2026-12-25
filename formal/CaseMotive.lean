import EventProof

/- The projected motive is read under a telescope of natural indices
   followed by the erased subject. Only indices may occur in the body,
   including under other binders and inside erased arguments. -/
namespace No.IndexEvents
open EventText Index Eliminators

private theorem ix_role {ks x y i} (ok : readIx ks x = some y)
    (ref : Ref.bound i ∈ refs 0 (indexRaw x)) : ks[i]? = some .index := by
  induction x generalizing y with
  | var j =>
    simp [indexRaw,refs] at ref
    subst j
    simp [readIx,guard,Option.bind_eq_some_iff] at ok
    exact ok.1
  | lit => simp [indexRaw,refs] at ref
  | add x y l r | mul x y l r =>
    simp [readIx,Option.bind_eq_some_iff] at ok
    obtain ⟨_,a,_,b,_⟩ := ok
    simp [indexRaw,refs] at ref
    exact ref.elim (l a) (r b)

-- A reference in the mixed syntax must resolve to a non-object
-- binder. The role of each outer binder survives crossing a product.
theorem ref_role {ks t xs p i} (ok : resolve ks t xs = some p)
    (ref : Ref.bound i ∈ refs 0 t.dataRaw) :
    ∃ role, ks[i]? = some role ∧ role ≠ .proof := by
  induction t generalizing ks xs p i with
  | head => simp [Form.dataRaw,refs] at ref
  | atom a => cases a <;> simp [Form.dataRaw,refs] at ref
  | bound j =>
    simp [Form.dataRaw,refs] at ref
    subst j
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    exact ⟨.typeVar,ok.1,by decide⟩
  | motive j x =>
    cases xs <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,_,ix,_⟩ := ok
    simp [Form.dataRaw,refs_apps,refs,List.mem_flatMap] at ref
    rcases ref with rfl | ⟨_,⟨x,mem,rfl⟩,h⟩
    · exact ⟨.motive,hit,by decide⟩
    · obtain ⟨_,entry⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_,read,_⟩ := mapped_slot ix entry
      exact ⟨.index,ix_role read h,by decide⟩
  | natArg f x ih =>
    obtain ⟨_,ix,fn⟩ := Option.bind_eq_some_iff.mp ok
    simp [Form.dataRaw,refs] at ref
    exact ref.elim (ih fn) fun h => ⟨.index,ix_role ix h,by decide⟩
  | tyArg f x l r =>
    obtain ⟨_,arg,fn⟩ := Option.bind_eq_some_iff.mp ok
    simp [Form.dataRaw,refs] at ref
    exact ref.elim (l fn) (r arg)
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,body,_⟩ := ok
    simp [Form.dataRaw,refs,refs_step] at ref
    simpa using ih body ref
  | arr _ q f g l r =>
    cases xs with
    | nil =>
      by_cases nat : f = .atom 0
      · simp [resolve,nat,Option.bind_eq_some_iff] at ok
        obtain ⟨_,body,_⟩ := ok
        simp [Form.dataRaw,nat,refs,refs_step] at ref
        simpa using r body ref
      · simp [resolve,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,dom,_,body,_⟩ := ok
        simp [Form.dataRaw,refs,refs_step] at ref
        exact ref.elim (l dom) (r body)
    | _ => simp [resolve] at ok
  | both _ _ l r =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,_⟩ := ok
    simp [Form.dataRaw,refs] at ref
    exact ref.elim (l left) (r right)
  | neg _ ih =>
    cases xs <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,body,_⟩ := ok
    exact ih body ref

theorem proof_independent {ks t p i} (ok : readTy ks t = some p)
    (slot : ks[i]? = some .proof) : Ref.bound i ∉ refs 0 t.dataRaw := by
  simp [readTy,guard,Option.bind_eq_some_iff] at ok
  intro ref
  obtain ⟨role,hit,apart⟩ := ref_role ok.2.1 ref
  exact apart (Option.some.inj (hit.symm.trans slot))

theorem subject_independent {ks t p} (ok : readTy (.proof :: ks) t = some p) :
    Ref.bound 0 ∉ refs 0 t.dataRaw :=
  proof_independent ok rfl

theorem projected_motive {g : Graph} {ks i j arity p} (dep : g.dependent i = true)
    (arg : motiveArg g ks i j arity = some p) :
    ∃ b t f, peelLams g arity j = some b ∧ g.code b = some (.lam t) ∧ g.typeForm t = some f ∧
      readTy (.proof :: (List.replicate arity .index ++ ks)) f = some p ∧
      Ref.bound 0 ∉ refs 0 f.dataRaw := by
  obtain ⟨t,lams,body⟩ := motiveArg_iff.mp arg
  rw [if_pos dep,peelLams_add] at lams
  obtain ⟨b,outer,inner⟩ := Option.bind_eq_some_iff.mp lams
  obtain ⟨f,found,ok⟩ := Option.bind_eq_some_iff.mp body
  simp [dep] at ok
  refine ⟨b,t,f,outer,?_,found,ok,subject_independent ok⟩
  cases code : g.code b with
  | none => simp [peelLams,code] at inner
  | some node => cases node <;> simp [peelLams,code] at inner ⊢; exact inner

#print axioms ref_role
#print axioms subject_independent
#print axioms projected_motive

-- A checked motive application row selects the index and subject lambdas in
-- the graph. Substituting any other subject leaves the type unchanged
-- for every choice of the outer arguments, including the natural indices.
theorem projected_row {s db r e i j}
    (checked : step s db r = some e) (rule : r.rule = .minst)
    (app : s.graph.code r.code = some (.app i j)) (dep : s.graph.dependent i) :
    ∃ cs head arity body a b k f, envAt db r.env = some cs ∧
      termAt db cs r.left = some head ∧ head.code = i ∧ head.ty = .allMotive arity body ∧
      typeAt db r.right = some a ∧ peelLams s.graph arity j = some b ∧ s.graph.code b = some (.lam k) ∧
      s.graph.typeForm k = some f ∧ readTy (.proof::(List.replicate arity .index ++ cs.map Binding.role)) f = some a ∧
      ∀ x y env, instantiate (x::env) 0 f.dataRaw = instantiate (y::env) 0 f.dataRaw := by
  simp [step,rule,app,Option.bind_eq_some_iff,guard] at checked
  obtain ⟨cs,scope,head,term,more⟩ := checked
  split at more <;> try contradiction
  rename_i arity body kind
  simp [Option.bind_eq_some_iff] at more
  obtain ⟨a,arg,⟨eq,hit⟩,_⟩ := more
  obtain ⟨b,k,f,outside,inside,found,ty,free⟩ := projected_motive dep hit
  refine ⟨cs,head,arity,body,a,b,k,f,scope,term,eq.symm,kind,arg,outside,inside,found,ty,?_⟩
  intro x y env
  apply agree
  rintro (_|l) used
  · contradiction
  · simp [Eliminators.read]

private theorem projected_slot {h dag g i p s}
    (graph : readGraph h dag = some g) (model : IndexEvents.model h g = some s)
    (hit : g.projection i = some p) :
    ∃ b, readTy [] p.form = some (.allMotive p.owner.params.length b) ∧
      s.declarations[p.slot]? = some (.allMotive p.owner.params.length b) ∧
      s.globals[p.slot]? = some (.allMotive p.owner.params.length (normal b)) := by
  obtain ⟨_,_,_,slot⟩ := read_projection graph hit
  simp [IndexEvents.model,profile,Option.bind_eq_some_iff,-List.mapM_append] at model
  obtain ⟨ts,_,⟨done,_⟩,rfl⟩ := model
  obtain ⟨t,read,entry⟩ := mapped_slot done slot
  change readTy [] p.form = some t at read
  obtain ⟨_,_,_,_,eq⟩ := DataBlock.projected_shape p.checked
  have top : ∃ b, t = .allMotive p.owner.params.length b := by
    simp [eq,projectedCase,readTy,resolve,guard,Option.bind_eq_some_iff] at read
    grind
  obtain ⟨b,rfl⟩ := top
  exact ⟨b,read,entry,by simp [Statement.globals,entry,normal]⟩

theorem linked_projection {dag source tape record}
    (link : EventProof.linkText dag source tape record = true) :
    ∃ h g j, header source = some h ∧ readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧
      ∀ i p, g.projection i = some p →
        g.code i = some (.global p.slot) ∧ p.owner ∈ selected h g ∧
        j.payload.isEmpty = false ∧ p.owner.params = List.replicate p.owner.params.length .nat ∧
        p.raw = generated p.owner.family p.mode ∧ eraseSubject p.raw = some p.form.dataRaw ∧
        ∃ s t b, model h g = some s ∧ program s = some t ∧ j = .indexed t j.payload ∧
          readTy [] p.form = some (.allMotive p.owner.params.length b) ∧
          s.declarations[p.slot]? = some (.allMotive p.owner.params.length b) ∧
          s.globals[p.slot]? = some (.allMotive p.owner.params.length (normal b)) := by
  obtain ⟨h,g,j,src,graph,built,bytes,_,_,valid⟩ := EventProof.linked_manifest link
  refine ⟨h,g,j,src,graph,built,valid,?_⟩
  intro i p hit
  obtain ⟨code,mem,_⟩ := read_projection graph hit
  have chosen := projected_used graph hit
  refine ⟨code,chosen,?_,(DataBlock.projected_shape p.checked).1,p.exact,
    by rw [p.exact]; exact DataBlock.projected_raw p.checked,?_⟩
  · cases empty : j.payload.isEmpty with
    | false => rfl
    | true => rw [(manifest_empty bytes).mp empty] at chosen; contradiction
  · simp [EventProof.interpret,graph,read_projection_indexed graph hit,
      Option.bind_eq_some_iff] at built
    obtain ⟨_,_,s,model,t,prog,rfl⟩ := built
    obtain ⟨b,read,decls,slot⟩ := projected_slot graph model hit
    exact ⟨s,t,b,model,prog,rfl,read,decls,slot⟩

#print axioms projected_row
#print axioms linked_projection
end No.IndexEvents
