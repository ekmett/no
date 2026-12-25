import MixedSchema

/- Object arguments retain the declared visibility of their constructor
   fields. Only a saturated prefix may become an argument or an answer. -/
namespace No.Coverage.Schedule.Data
open RuleTree (Term Spine)

private def complete (d : Checked) (c : Nat × Spine) : Option Term := do
  let decl ← d.sig.lookup c.1
  guard (c.2.length = decl.params.length)
  return .app (← d.names[c.1/2]?) c.2

private def build (d : Checked) : P → Option (Nat × Spine)
  | .var _ => none
  | .symbol k => some (k,[])
  | .app f x => do
    let (k,args) ← build d f
    let decl ← d.sig.lookup k
    let p ← decl.params[args.length]?
    let t ← (build d x).bind (complete d)
    return (k,args ++ [(p.hidden,t)])

def emit (d : Checked) (x : P) : Option Term := (build d x).bind (complete d)

variable {d : Checked}

private def quoted (d : Checked) (c : Nat × Spine) :=
  (c.2.map fun a => Ground.quoteTerm d.names a.2).foldl P.app (.symbol c.1)

private theorem complete_quote {c t} (ok : complete d c = some t) :
    Ground.quoteTerm d.names t = quoted d c := by
  simp [complete,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨decl,found,_,name,entry,rfl⟩ := ok
  have even := (d.labels _ _ found).1
  have index := List.getElem?_inj (List.getElem?_eq_some_iff.mp entry).1 d.unique
    (entry.trans (Ground.address (List.mem_of_getElem? entry)).symm)
  rw [Ground.quoteTerm, Ground.symbol]
  rw [show 2 * d.names.idxOf name = c.1 by omega]
  rfl

private theorem built {x c} (ok : build d x = some c) : quoted d c = x := by
  induction x generalizing c with
  | var => contradiction
  | symbol => cases ok; rfl
  | app f x left right =>
    rw [build] at ok
    obtain ⟨⟨k,args⟩,fn,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨decl,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨t,field,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨child,sub,done⟩ := Option.bind_eq_some_iff.mp field
    cases eq
    have val := (complete_quote done).trans (right sub)
    simp [quoted,List.foldl_append,val]
    exact left fn

theorem emit_quote {x t} (ok : emit d x = some t) : Ground.quoteTerm d.names t = x := by
  obtain ⟨c,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact (complete_quote done).trans (built seen)

-- Induct over the actual emitted arguments. Their order and visibility
-- come from the same telescope lookup that completed the application.
theorem emit_induct {x t} {R : Term → Prop} (ok : emit d x = some t)
    (step : ∀ k decl name (args : Spine), d.sig.lookup k = some decl →
      d.names[k/2]? = some name → args.map Prod.fst = decl.params.map Parameter.hidden →
      (∀ a ∈ args, R a.2) → R (.app name args)) : R t := by
  let Fields := fun (c : Nat × Spine) => ∀ decl, d.sig.lookup c.1 = some decl →
    c.2.map Prod.fst = (decl.params.take c.2.length).map Parameter.hidden ∧
    ∀ a ∈ c.2, R a.2
  have finish {c v} (done : complete d c = some v) (valid : Fields c) : R v := by
    simp [complete,guard,Option.bind_eq_some_iff] at done
    obtain ⟨decl,found,len,name,entry,rfl⟩ := done
    obtain ⟨flags,children⟩ := valid _ found
    rw [len,List.take_length] at flags
    exact step _ _ _ _ found entry flags children
  have fields {y c} (read : build d y = some c) : Fields c := by
    induction y generalizing c with
    | var => contradiction
    | symbol => cases read; simp [Fields]
    | app f a fn arg =>
      rw [build] at read
      obtain ⟨⟨k,args⟩,prefixRead,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨decl,found,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨p,slot,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨v,child,eq⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨u,body,done⟩ := Option.bind_eq_some_iff.mp child
      cases eq
      intro other same
      cases Option.some.inj (found.symm.trans same)
      obtain ⟨flags,earlier⟩ := fn prefixRead _ found
      simp only at flags earlier ⊢
      constructor
      · simp [List.take_add_one,slot,flags]
      · rw [List.forall_mem_append]
        exact ⟨earlier,List.forall_mem_singleton.mpr (finish done (arg body))⟩
  obtain ⟨c,read,done⟩ := Option.bind_eq_some_iff.mp ok
  exact finish done (fields read)

private theorem finish {k decl f args} (known : d.sig.lookup k = some decl)
    (xs : Row) (seen : build d f = some (k,args))
    (len : args.length + xs.length = decl.params.length)
    (children : ∀ x ∈ xs, ∃ t, emit d x = some t) :
    ∃ t, emit d (xs.foldl P.app f) = some t := by
  induction xs generalizing f args with
  | nil =>
    obtain ⟨name,entry⟩ := (d.labels _ _ known).2
    exact ⟨.app name args,by simp [emit,seen,complete,known,entry,guard,show args.length = _ from len]⟩
  | cons x xs ih =>
    obtain ⟨⟨t,printed⟩,rest⟩ := List.forall_mem_cons.mp children
    have lt : args.length < decl.params.length := by simp at len; omega
    refine ih (args:=args ++ [(decl.params[args.length].hidden,t)]) ?_ ?_ rest
    · unfold emit at printed
      simp [build,seen,known,lt,printed]
    · simp at len ⊢; omega

private theorem printable {x a} (ok : Typed d.sig x a) : ∃ t, emit d x = some t := by
  obtain ⟨k,xs,decl,known,shape,_,len,children⟩ := ok.invert
  rw [shape]
  refine finish known xs (args:=[]) rfl (by simpa) ?_
  intro x hx
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp hx
  have lt : i < decl.params.length := len ▸ (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨y,found,h⟩ := children i _ (List.getElem?_eq_getElem lt)
  cases Option.some.inj (found.symm.trans hit)
  exact printable h
termination_by sizeOf x
decreasing_by rw [shape]; exact (size_args _ _).2 _ hx

theorem emit_of_typed {x a} (ok : Typed d.sig x a) :
    ∃ t, emit d x = some t ∧ Ground.quoteTerm d.names t = x := by
  obtain ⟨t,hit⟩ := printable (d:=d) ok
  exact ⟨t,hit,emit_quote hit⟩

#print axioms emit_induct
#print axioms emit_quote
#print axioms emit_of_typed
end No.Coverage.Schedule.Data
