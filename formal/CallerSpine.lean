import SelectedSpine

/- Under a dependent call, preserve the actual field derivations and
   linear charge while changing only the terminal type of the product.
   No type check of the dispatched application is needed. -/
namespace No.EventText.Subject.Replay
open Eliminators Usage
open Explicit (Raw)
open Kernel (Grade)

private theorem instantiate_prepend (xs : List Raw) (x t : Raw) :
    instantiate [x] 0 (instantiate xs 1 t) = instantiate (x::xs) 0 t := by
  have aux : ∀ ys : List Raw, instantiate [x] 0 (instantiate ys.reverse 1 t) =
      instantiate (x::ys.reverse) 0 t := by
    intro ys
    induction ys generalizing t with
    | nil =>
      have empty : instantiate [] 1 t = t := Raw.lam.inj ((serial_parallel [] (.lam t)).symm)
      simp [empty]
    | cons y ys ih =>
      rw [List.reverse_cons,← instantiate_last,ih]
      simpa [Nat.add_comm,Nat.add_assoc] using instantiate_last (x::ys.reverse) y t 0
  simpa using aux xs.reverse

-- At position i only the first i actuals are substituted, in reverse
-- lexical order. Keep ungraded flows so a recursive child can move.
structure Supplied (σ : Eliminators.Signature) (env : List Raw) (bs : Telescope)
    (xs : List Raw) (us : List (Grade × Flow)) : Prop where
  arity : xs.length = bs.length
  count : us.length = bs.length
  field : ∀ i q a x, bs[i]? = some (q,a) → xs[i]? = some x →
    ∃ u, us[i]? = some (q,u) ∧ Has σ x (instantiate ((xs.take i).reverse ++ env) 0 a) u

variable {σ : Eliminators.Signature} {env : List Raw} {bs cs : Telescope}
  {xs ys : List Raw} {us vs : List (Grade × Flow)} {a t : Raw} {q : Grade} {x : Raw}

theorem supplied_cons : Supplied σ env ((q,a)::bs) (x::xs) us ↔
    ∃ u vs, us = (q,u)::vs ∧ Has σ x (instantiate env 0 a) u ∧ Supplied σ (x::env) bs xs vs := by
  constructor
  · intro h
    obtain ⟨u,head,first⟩ := h.field 0 q a x rfl rfl
    cases us with
    | nil => contradiction
    | cons y ys =>
      obtain rfl := Option.some.inj head
      refine ⟨u,ys,rfl,first,Nat.succ.inj h.arity,Nat.succ.inj h.count,?_⟩
      intro i q' b y slot found
      simpa using h.field (i+1) q' b y slot found
  · rintro ⟨u,vs,rfl,first,h⟩
    refine ⟨by simp [h.arity],by simp [h.count],?_⟩
    rintro (_ | i) q' b y slot found
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj slot)
      obtain rfl := Option.some.inj found
      exact ⟨u,rfl,first⟩
    · simpa using h.field i q' b y slot found

theorem supplied_iff {endTy : Raw} (len : xs.length = bs.length) :
    Operands σ (instantiate env 0 (products bs endTy)) xs t us ↔
      Supplied σ env bs xs us ∧ t = instantiate (xs.reverse ++ env) 0 endTy := by
  induction bs generalizing env xs us t with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero len
    constructor
    · intro args
      have done {f : Raw} (x : Operands σ f [] t us) : f = t ∧ us = [] := by cases x; exact ⟨rfl,rfl⟩
      obtain ⟨rfl,rfl⟩ := done args
      exact ⟨⟨rfl,rfl,by simp⟩,rfl⟩
    · rintro ⟨h,rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero h.count
      exact .done
  | cons item bs ih =>
    obtain ⟨q,a⟩ := item
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [supplied_cons]
      constructor
      · intro args
        cases args with
        | arg term rest =>
          rw [instantiate_prepend] at rest
          obtain ⟨more,eq⟩ := (ih (Nat.succ.inj len)).mp rest
          exact ⟨⟨_,_,rfl,term,more⟩,by simpa using eq⟩
      · rintro ⟨⟨u,us,rfl,term,more⟩,eq⟩
        refine .arg term ?_
        rw [instantiate_prepend]
        exact (ih (Nat.succ.inj len)).mpr ⟨more,by simpa using eq⟩

theorem Supplied.append (l : Supplied σ env bs xs us)
    (r : Supplied σ (xs.reverse ++ env) cs ys vs) :
    Supplied σ env (bs ++ cs) (xs ++ ys) (us ++ vs) := by
  induction xs generalizing bs env us with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero l.arity.symm
    obtain rfl := List.eq_nil_of_length_eq_zero l.count
    exact r
  | cons x xs ih =>
    match bs with
    | [] => have := l.arity; contradiction
    | b::bs =>
      obtain ⟨u,us,rfl,head,tail⟩ := supplied_cons.mp l
      exact supplied_cons.mpr ⟨_,_,rfl,head,ih tail (by simpa using r)⟩

#print axioms supplied_iff
#print axioms Supplied.append

def flowAt (us : List (Grade × Flow)) (i : Nat) : Flow :=
  (us[i]?.map Prod.snd).getD .blocked

def charges (bs : Telescope) (f : Nat → Flow) :=
  bs.zipIdx.map fun b => (b.1.1,f b.2)

theorem Supplied.at_field (h : Supplied σ env bs xs us)
    {i} (hit : bs[i]? = some (q,a)) (arg : xs[i]? = some x) :
    Has σ x (instantiate ((xs.take i).reverse ++ env) 0 a) (flowAt us i) := by
  obtain ⟨u,read,typed⟩ := h.field _ _ _ _ hit arg
  simpa [flowAt,read] using typed

theorem Supplied.charge_eq (h : Supplied σ env bs xs us) : us = charges bs (flowAt us) := by
  apply List.ext_getElem?
  intro i
  cases hit : bs[i]? with
  | none =>
    have missed : us[i]? = none := by simpa [List.getElem?_eq_none_iff,h.count] using hit
    simp [charges,List.getElem?_zipIdx,hit,missed]
  | some row =>
    obtain ⟨q,a⟩ := row
    obtain ⟨x,arg⟩ : ∃ x, xs[i]? = some x := Option.isSome_iff_exists.mp
      (by simpa [h.arity] using (List.getElem?_eq_some_iff.mp hit).choose)
    obtain ⟨_,found,_⟩ := h.field _ _ _ _ hit arg
    simp [charges,List.getElem?_zipIdx,hit,found,flowAt]

theorem rebuild (a : Raw) : products (telescope a).1 (telescope a).2 = a := by
  induction a with
  | pi q x y _ ih => exact congrArg (Raw.pi q x) ih
  | _ => rfl

theorem Operands.supplied (args : Operands σ a xs t us)
    (len : xs.length = (telescope a).1.length) :
    Supplied σ [] (telescope a).1 xs us := by
  have start : instantiate [] 0 (products (telescope a).1 (telescope a).2) = a := by
    rw [rebuild,←serial_parallel [],serial]
  rw [← start] at args
  exact ((supplied_iff len).mp args).1

theorem Supplied.apply {method : Raw} (args : Supplied σ [] (telescope method).1 xs us) :
    Operands σ method xs (instantiate xs.reverse 0 (telescope method).2) us := by
  have terms := (supplied_iff (endTy:=(telescope method).2) args.arity).mpr
    ⟨args,rfl⟩
  rwa [←serial_parallel [],serial,rebuild,List.append_nil] at terms

theorem Operands.change_target {xs us method}
    (args : Operands σ a xs t us)
    (len : xs.length = (telescope a).1.length)
    (same : (telescope method).1 = (telescope a).1) :
    Operands σ method xs (instantiate xs.reverse 0 (telescope method).2) us :=
  Supplied.apply (same.symm ▸ args.supplied len)

#print axioms Supplied.charge_eq
variable {r : Rules} {u : Flow}

private theorem const {k} (r : Rules) (known : σ.globals k = some a) :
    synth r σ (.atom k) = some (a,.skip) := by
  simp [synth,Signature.infer,Spine.ty,known,←serial_parallel [],serial]

theorem erased {us : List (Grade × Flow)} (free : ∀ p ∈ us, p.1 = .zero) (v : Flow) :
    run (charge v us) = run v := by
  induction us generalizing v with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨zero,tail⟩ := List.forall_mem_cons.mp free
    change run (charge (.seq v (Quantitative.arg p.1 p.2)) ps) = _
    rw [ih tail,zero]
    funext i
    simp [run,Quantitative.arg]

private inductive Static : Raw → Prop where
  | atom {i} : Static (.atom i)
  | empty : Static .universe
  | pair {l r} : Static l → Static r → Static (.pair l r)

private theorem empty_use (typed : Has σ t a u) (constant : Static t) :
    run u = run .skip := by
  induction typed with
  | spine hit =>
    cases constant <;> simp [Signature.check,Signature.infer,Signature.fit,Option.bind_eq_some_iff] at hit
    obtain ⟨_,⟨_,_,rfl⟩,_,rfl⟩ := hit
    rfl
  | pair _ _ ih ik =>
    cases constant with
    | pair l h =>
      funext i
      simp [run,ih l,ik h]
  | convert _ _ ih => exact ih constant
  | _ => cases constant

def algebra (rows : List Global) := bundle (rows.map fun g => Raw.atom g.key)

private theorem algebra_closed {rows} (typed : Has σ (algebra rows) a u) :
    run u = run .skip := by
  cases rows with
  | nil => exact empty_use typed .empty
  | cons v vs =>
    apply empty_use typed
    clear typed
    induction vs generalizing v with
    | nil => exact .atom
    | cons v' vs ih => exact .pair .atom (ih v')

-- Peel the handler and the subject off the actual synthesized call.
-- The motive and index arguments all have grade zero.
theorem caller_data {op p is subject rows f goal mode}
    (sound : r.Sound σ.env)
    (head : σ.globals op = some (generated f mode))
    (width : List.length is = f.indices.length)
    (ok : test r σ goal (apps (.atom op) ([p] ++ is ++ [subject,algebra rows])) = some u) :
    ∃ v pu w, Origin r σ subject v ∧ run u = run v ∧
      Has σ p (motive f mode) pu ∧ Has σ (algebra rows)
        (instantiate (outer p is subject) 0 (handlers f mode)) w ∧ run w = run .skip := by
  obtain ⟨_,call,_⟩ := test_result ok
  rw [show apps (.atom op) ([p] ++ is ++ [subject,algebra rows]) =
      .app (.app (apps (.atom op) ([p] ++ is)) subject) (algebra rows) by
        simp [apps]] at call
  obtain ⟨h,_,_,_,w,first,alg,_,_,rfl,_⟩ := synth_application sound call
  obtain ⟨q,_,_,_,v,preCall,_,origin,outerTy,rfl,_⟩ := synth_application sound first
  obtain ⟨_,_,us,start,args,rfl,_⟩ := operands sound preCall
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (start.symm.trans (const _ head)))
  let bs := [(.zero,motive f mode)] ++ f.erased
  let tail := products [(.one,f.subject),(handlerGrade mode,handlers f mode)]
    (Eliminators.result f.indices.length mode)
  have pre : generated f mode = instantiate [] 0 (products bs tail) := by
    rw [←serial_parallel [],serial]
    simp only [generated,products,bs,tail,List.foldr_append]
  rw [pre] at args
  obtain ⟨all,applied⟩ := (supplied_iff (by simp [bs,Family.erased,width])).mp args
  have free : ∀ p ∈ us, p.1 = .zero := by
    intro y mem
    rw [all.charge_eq] at mem
    obtain ⟨b,inside,rfl⟩ := List.mem_map.mp mem
    have atBinder : b.1 ∈ bs := by rw [(List.mem_zipIdx inside).2.2]; exact List.get_mem ..
    rcases List.mem_cons.mp atBinder with first|later
    · exact congrArg Prod.fst first
    · obtain ⟨_,_,same⟩ := List.mem_map.mp later
      exact congrArg Prod.fst same.symm
  obtain ⟨pu,_,_,motiveTyped,_⟩ := supplied_cons.mp all
  simp only [tail,products,List.foldr_cons,List.foldr_nil,instantiate,Raw.pi.injEq] at applied
  rw [applied.2.2,instantiate,instantiate_prepend] at outerTy
  obtain ⟨rfl,domain,_⟩ := Raw.pi.inj outerTy
  rw [domain] at alg
  obtain rfl := applied.1
  have empty := algebra_closed alg
  refine ⟨v,pu,w,origin,?_,?_,?_,empty⟩
  · cases mode <;> funext i <;> simp [run,Quantitative.arg,handlerGrade,erased free,empty]
  · simpa [←serial_parallel [],serial] using motiveTyped
  · simpa [outer] using alg

theorem caller {op p is subject rows f goal}
    (sound : r.Sound σ.env)
    (head : σ.globals op = some (generated f .dependent))
    (width : List.length is = f.indices.length)
    (ok : test r σ goal (apps (.atom op) ([p] ++ is ++ [subject,algebra rows])) = some u) :
    ∃ v, Origin r σ subject v ∧ run u = run v := by
  obtain ⟨v,_,_,origin,same,_⟩ := caller_data sound head width ok
  exact ⟨v,origin,same⟩

#print axioms caller_data

-- Recover the actual source product of the head. The graph reader
-- enforces the object-key namespace for every successful lookup.
theorem caller_fields {h extra dag g slot name f xs}
    (sound : r.Sound σ.env) (recover : r.Recover)
    (source : h.objects[slot]? = some (name,f))
    (graph : read h extra dag = some g) (env : σ.globals = g.globals)
    (subject : Origin r σ (apps (.atom (objectKey slot)) xs) u) :
    ∃ result us, Has σ (apps (.atom (objectKey slot)) xs) result u ∧
      Operands σ f.dataRaw xs result us ∧ u = charge .skip us := by
  obtain ⟨evidence,origin⟩ := subject
  obtain ⟨s,a,valid,readback⟩ : ∃ s a, Rules.Sound s σ.env ∧
      synth s σ (apps (.atom (objectKey slot)) xs) = some (a,u) := by
    rcases origin with hit|intro
    · exact ⟨_,_,sound,hit⟩
    · apply recover _ intro
      intro b eq
      have impossible := congrArg (fun t => (spine t).1) eq
      simp [spine_apps,spine] at impossible
  obtain ⟨ty,used,us,head,args,rfl,_⟩ := operands valid readback
  cases look : σ.globals (objectKey slot) with
  | none => simp [synth,Signature.infer,look] at head
  | some declared =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (head.symm.trans (const s look)))
    rw [env] at look
    obtain ⟨row,mem,key,rfl⟩ := Graph.declared look
    obtain ⟨_,_,_,_,all⟩ := Subject.checked graph
    rw [(all row mem).at_object_key source key] at args
    exact ⟨_,_,synthesized valid readback,args,rfl⟩

theorem of_global (k : Nat) (known : σ.globals k = some a) : Has σ (.atom k) a .skip := by
  exact synthesized (plain _) (const {} known)

private theorem tuple_type {rows : List Global}
    (known : ∀ e ∈ rows, σ.globals e.key = some e.ty) (live : rows ≠ []) :
    ∃ u, Has σ (algebra rows) (tuple (rows.map Global.ty)) u := by
  induction rows with
  | nil => contradiction
  | cons e rest ih =>
    have decl := of_global _ (known e (by simp))
    cases rest with
    | nil => exact ⟨_,decl⟩
    | cons e' rest =>
      obtain ⟨_,tail⟩ := ih (fun e found => known e (List.mem_cons_of_mem _ found)) (by simp)
      exact ⟨_,.pair decl tail⟩

theorem projection_type {j : Nat} {ts : List Raw} {rows : List Global} {e fn b}
    (known : ∀ e ∈ rows, σ.globals e.key = some e.ty)
    (width : ts.length = rows.length) (entry : rows[j]? = some e)
    (pick : Eliminators.project (algebra rows) j ts = some (fn,b)) :
    ∃ u, Has σ fn e.ty u ∧ run u = run .skip := by
  have live : rows ≠ [] := by rintro rfl; simp at entry
  obtain ⟨u,whole⟩ := tuple_type known live
  refine ⟨u,?_,algebra_closed whole⟩
  generalize eq : algebra rows = head at pick whole
  clear eq known live
  induction j generalizing ts rows head with
  | zero =>
    cases rows <;> cases ts <;> simp at entry width
    rename_i x rest y tys
    subst x
    cases rest <;> cases tys <;> simp at width
    · cases pick; exact whole
    · cases pick; exact .project (side:=true) whole
  | succ j ih =>
    cases rows <;> cases ts <;> simp at entry width
    rename_i x rest y tys
    cases rest with
    | nil => simp at entry
    | cons z zs => exact ih width entry (.proj false head) pick (.project (side:=false) whole)

theorem charge_same {u v} (eq : run u = run v) (vs) : run (charge u vs) = run (charge v vs) := by
  induction vs generalizing u v with
  | nil => exact eq
  | cons x xs ih =>
    apply ih
    funext i
    simp [run,eq]

private theorem close_has {bs : Telescope}
    (typed : Has {σ with locals := bs.reverse ++ σ.locals} x a u) :
    Has σ (closeLams bs.length x) (products bs a) (wrap bs u) := by
  induction bs generalizing σ with
  | nil => exact typed
  | cons b bs ih =>
    exact .lam (ih (σ:={σ with locals := b::σ.locals}) (by simpa using typed))

theorem carry {bs : Telescope} {v}
    (typed : Has {σ with locals := bs.reverse ++ σ.locals} x a u)
    (paid : ∀ tail, run (wrap bs v) tail = some tail) (same : run v = run u) :
    InScope σ bs a x (wrap bs u) := by
  have direct := fun tail => unbind (paid tail)
  rw [same] at direct
  refine ⟨close_has typed,u,rfl,typed,direct,?_⟩
  intro p path i limit
  simpa [units,List.getElem?_replicate,limit] using balance (direct []) path i

#print axioms Operands.change_target
#print axioms caller
#print axioms caller_fields
#print axioms projection_type
#print axioms carry
end No.EventText.Subject.Replay
