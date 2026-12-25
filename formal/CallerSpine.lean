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

variable {σ : Eliminators.Signature} {r : Rules} {a t x : Raw} {u : Flow}

private theorem rebuild (a : Raw) : products (telescope a).1 (telescope a).2 = a := by
  induction a with
  | pi q x y _ ih => exact congrArg (Raw.pi q x) ih
  | _ => rfl

-- Every already checked argument still sees the same instantiated
-- domain. Even a type-level operand occupies its original position.
private theorem retarget {env bs last xs us}
    (args : Operands σ (instantiate env 0 (products bs last)) xs t us)
    (len : xs.length = bs.length) :
    t = instantiate (xs.reverse ++ env) 0 last ∧
    us.map Prod.fst = bs.map Prod.fst ∧
    ∀ result, Operands σ (instantiate env 0 (products bs result)) xs
      (instantiate (xs.reverse ++ env) 0 result) us := by
  induction bs generalizing env xs us t with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero len
    have done {b : Raw} (ok : Operands σ b [] t us) : b = t ∧ us = [] := by cases ok; exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := done args
    exact ⟨rfl,rfl,fun _ => .done⟩
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases args with
      | arg term rest =>
        rw [instantiate_prepend] at rest
        obtain ⟨ret,grades,move⟩ := ih rest (Nat.succ.inj len)
        refine ⟨by simpa using ret,congrArg (List.cons _) grades,fun result => .arg term ?_⟩
        rw [instantiate_prepend]
        simpa using move result

theorem Operands.change_target {xs us method}
    (args : Operands σ a xs t us)
    (len : xs.length = (telescope a).1.length)
    (same : (telescope method).1 = (telescope a).1) :
    Operands σ method xs (instantiate xs.reverse 0 (telescope method).2) us := by
  have start : instantiate [] 0 (products (telescope a).1 (telescope a).2) = a := by
    rw [rebuild,←serial_parallel [],serial]
  rw [← start] at args
  have moved := (retarget args len).2.2 (telescope method).2
  rwa [←same,←serial_parallel [],serial,rebuild,List.append_nil] at moved

private theorem const {k} (r : Rules) (known : σ.globals k = some a) :
    synth r σ (.atom k) = some (a,.skip) := by
  simp [synth,Signature.infer,Spine.ty,known,←serial_parallel [],serial]

private theorem erased {us : List (Grade × Flow)} (free : ∀ p ∈ us, p.1 = .zero) (v : Flow) :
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
theorem caller {op p is subject rows f goal}
    (sound : r.Sound σ.env)
    (head : σ.globals op = some (generated f .dependent))
    (width : List.length is = f.indices.length)
    (ok : test r σ goal (apps (.atom op) ([p] ++ is ++ [subject,algebra rows])) = some u) :
    ∃ v, Origin r σ subject v ∧ run u = run v := by
  obtain ⟨_,call,_⟩ := test_result ok
  rw [show apps (.atom op) ([p] ++ is ++ [subject,algebra rows]) =
      .app (.app (apps (.atom op) ([p] ++ is)) subject) (algebra rows) by
        simp [apps]] at call
  obtain ⟨h,_,_,_,_,first,alg,_,_,rfl,_⟩ := synth_application sound call
  obtain ⟨q,_,_,_,v,preCall,_,origin,outerTy,rfl,_⟩ := synth_application sound first
  obtain ⟨_,_,us,start,args,rfl,_⟩ := operands sound preCall
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (start.symm.trans (const _ head)))
  let bs := [(.zero,motive f .dependent)] ++ f.erased
  let tail := products [(.one,f.subject),(handlerGrade .dependent,handlers f .dependent)]
    (Eliminators.result f.indices.length .dependent)
  have pre : generated f .dependent = instantiate [] 0 (products bs tail) := by
    rw [←serial_parallel [],serial]
    simp only [generated,products,bs,tail,List.foldr_append]
  rw [pre] at args
  obtain ⟨applied,grades,_⟩ := retarget args (by simp [bs,Family.erased,width])
  have free : ∀ p ∈ us, p.1 = .zero := by
    intro p mem
    have hit : p.1 ∈ us.map Prod.fst := List.mem_map_of_mem mem
    rw [grades] at hit
    simp [bs,Family.erased,Function.comp_def] at hit
    exact hit.elim id (fun h => h.2.symm)
  have gradesAt : q = .one ∧ h = .one := by
    simp [tail,products,instantiate,handlerGrade] at applied
    rw [applied.2.2] at outerTy
    exact ⟨applied.1,(Raw.pi.inj outerTy).1⟩
  obtain ⟨rfl,rfl⟩ := gradesAt
  exact ⟨v,origin,by funext i;simp [run,Quantitative.arg,erased free,algebra_closed alg]⟩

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
