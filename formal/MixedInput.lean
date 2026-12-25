import DependentPattern
import ScheduleGroup

/- Recover canonical input trees from typed terms and the complete
   constructor telescopes, with hidden indices in their original slots. -/
namespace No.Coverage.Schedule.Data

def argumentsAt (sig : Signature) (env : Env) (params : List Parameter) (xs : Row) :=
  xs.length == params.length &&
    params.zipIdx.all fun (p,i) =>
      xs[i]?.any fun v => has sig env v (act (assignment xs) p.domain)

theorem argumentsAt_iff {sig env params xs} :
    argumentsAt sig env params xs = true ↔ xs.length = params.length ∧
      ∀ (i : Nat) (p : Parameter), params[i]? = some p →
        ∃ v, xs[i]? = some v ∧ has sig env v (act (assignment xs) p.domain) = true := by
  simp only [argumentsAt,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Option.any_eq_true]
  refine and_congr_right fun _ => ⟨fun h i p atIx => h (p,i) ?_,?_⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr atIx
  · rintro h ⟨p,i⟩ mem
    exact h i p (List.mem_zipIdx_iff_getElem?.mp mem)

def arguments (sig : Signature) := argumentsAt sig (fun _ => none)

theorem arguments_iff {sig params xs} :
    arguments sig params xs = true ↔ xs.length = params.length ∧
      ∀ (i : Nat) (p : Parameter), params[i]? = some p →
        ∃ v, xs[i]? = some v ∧ Typed sig v (act (assignment xs) p.domain) :=
  argumentsAt_iff

-- A constructor instance renames its absolute declaration levels into
-- the levels of this one choice. The same renaming applies to every
-- field domain and to the result, including indices hidden in source.
private def levels (q : Choice) := (vars q.1).map P.var

private def diagram (k : Nat) (t : Telescope) (q : Choice) :=
  head q.1 == some k && decide ((vars q.1).Nodup) &&
  (vars q.1).length == t.params.length &&
  decide (q.1 = (levels q).foldl P.app (.symbol k)) &&
  inScope (levels q).length t.result &&
  decide (q.2 = act (assignment (levels q)) t.result) &&
  t.params.all fun b => inScope (levels q).length b.domain

private def choices (sig : Signature) (ty : P) (qs : List Choice)
    (fields : Telescope → Choice → Bool) :=
  let constructors := sig.filter fun e => head e.2.result == head ty
  let keys := constructors.map fun e => some e.1
  (head ty).isSome && !keys.isEmpty && decide keys.Nodup &&
  decide ((qs.map fun q => head q.1).Perm keys) &&
  constructors.all fun (k,t) => qs.any fun q => diagram k t q && fields t q

def matchesOutput (sig : Signature) (p : Plan) :=
  choices sig p.output p.choices fun _ _ => true

private def children (p : Plan) (t : Telescope) (q : Choice) :=
  let actual := (p.fields.filter (direct p q)).map fun f => (f.level,f.grade,f.hidden,f.domain)
  let wanted : List (Nat × Kernel.Grade × Bool × P) := t.params.zipIdx.filterMap fun (b,i) =>
    if head b.domain == head t.result then
      (vars q.1)[i]?.map fun j => (j,b.grade,b.hidden,act (assignment (levels q)) b.domain)
    else none
  decide (actual.Perm wanted)

-- Visible inputs split, hidden indices remain in the input assignment.
-- Match pairs so permuting axes cannot exchange their dependent sorts.
private def visible (params : List Parameter) (xs : Row) :=
  params.zipIdx.filterMap fun (b,i) =>
    if b.hidden then none else xs[i]?.map fun x => (x,b.domain)

def matchesInputs (sig : Signature) (params : List Parameter) (p : Plan) :=
  p.inputs.length == params.length &&
  decide ((p.axes.map fun a => (a.input,a.domain)).Perm (visible params p.inputs)) &&
  (sig.all fun e => (head e.2.result).isSome) &&
  (p.fields.all fun f => p.axes.any fun a => a.choices.any fun q => direct p q f) &&
  p.axes.all fun a => choices sig a.domain a.choices (children p)

-- New payload symbols leave an existing case split untouched if their
-- result heads are all distinct from the sort being split.
private theorem choices_append {sig} {extra : Signature} {ty qs f}
    (old : choices sig ty qs f)
    (apart : ∀ e ∈ extra, head e.2.result ≠ head ty) :
    choices (sig ++ extra) ty qs f := by
  have keep : extra.filter (fun e => head e.2.result == head ty) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun e mem h => apart e mem (beq_iff_eq.mp h)
  simpa only [choices,List.filter_append,keep,List.append_nil] using old

theorem matchesInputs_append {sig} {extra : Signature} {params p} (old : matchesInputs sig params p)
    (rigid : ∀ e ∈ extra, (head e.2.result).isSome)
    (apart : ∀ e ∈ extra, ∀ a ∈ p.axes, head e.2.result ≠ head a.domain) :
    matchesInputs (sig ++ extra) params p := by
  simp only [matchesInputs,Bool.and_eq_true,List.all_eq_true,List.forall_mem_append] at old ⊢
  exact ⟨⟨⟨old.1.1.1,old.1.1.2,rigid⟩,old.1.2⟩,fun a h =>
    choices_append (old.2 _ h) (fun e mem => apart e mem a h)⟩

theorem matchesOutput_append {sig} {extra : Signature} {p} (old : matchesOutput sig p)
    (apart : ∀ e ∈ extra, head e.2.result ≠ head p.output) :
    matchesOutput (sig ++ extra) p :=
  choices_append old apart

private theorem fixed_head {ty : P} (ok : (head ty).isSome = true) (s : Sub) :
    head (act s ty) = head ty := by
  induction ty with
  | var => contradiction
  | symbol => rfl
  | app f _ ih _ => exact ih ok

private theorem child_at {p : Plan} {t : Telescope} {q : Choice} {f : Field}
    (ok : children p t q = true) (mem : f ∈ p.fields) (child : direct p q f = true) :
    ∃ (i : Nat) (b : Parameter), t.params[i]? = some b ∧ head b.domain = head t.result ∧
      (vars q.1)[i]? = some f.level ∧
      f.domain = act (assignment (levels q)) b.domain := by
  unfold children at ok
  have hit := (of_decide_eq_true ok).mem_iff.mp
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,child⟩))
  obtain ⟨⟨b,i⟩,member,atIx⟩ := List.mem_filterMap.mp hit
  refine ⟨i,b,List.mem_zipIdx_iff_getElem?.mp member,?_⟩
  simp only [beq_iff_eq] at atIx
  split at atIx
  · rename_i same
    obtain ⟨j,pos,eq⟩ := Option.map_eq_some_iff.mp atIx
    simp only [Prod.mk.injEq] at eq
    exact ⟨same,eq.1 ▸ pos,eq.2.2.2.symm⟩
  · contradiction

private theorem constructor_at {sig : Signature} {p : Plan} {a : Axis} {k : Nat} {t : Telescope}
    (ok : choices sig a.domain a.choices (children p) = true)
    (decl : (k,t) ∈ sig) (same : head t.result = head a.domain) :
    ∃ q ∈ a.choices, diagram k t q = true ∧ children p t q = true := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (k,t)
    (List.mem_filter.mpr ⟨decl,beq_iff_eq.mpr same⟩)
  simpa only [List.any_eq_true,Bool.and_eq_true] using hit

private theorem from_constructor {sig : Signature} {p : Plan} {a : Axis}
    (ok : choices sig a.domain a.choices (children p) = true)
    (rigid : ∀ e ∈ sig, (head e.2.result).isSome = true)
    (k : Nat) (args : Row) (t : Telescope) (decl : sig.lookup k = some t)
    (len : args.length = t.params.length)
    (ih : ∀ (i : Nat) (b : Parameter), t.params[i]? = some b →
      ∃ v, args[i]? = some v ∧ Typed sig v (act (assignment args) b.domain) ∧
        (head (act (assignment args) b.domain) = head a.domain →
          Canonical p a v (act (assignment args) b.domain)))
    (same : head (act (assignment args) t.result) = head a.domain) :
    Canonical p a (args.foldl P.app (.symbol k)) (act (assignment args) t.result) := by
  have mem : (k,t) ∈ sig := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp decl
    simp [eq]
  have fixed : (head t.result).isSome = true := rigid _ mem
  rw [fixed_head fixed] at same
  obtain ⟨q,hq,form,fields⟩ := constructor_at ok mem same
  simp only [diagram,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    and_assoc] at form
  obtain ⟨_,fresh,count,shape,res,result,scopes⟩ := form
  obtain ⟨u,assigned⟩ := allocate fresh (len.trans count.symm)
  have inst {y : P} (scope : inScope (levels q).length y = true) :
      act u (act (assignment (levels q)) y) = act (assignment args) y := by
    have eq : request u (levels q) = args := by
      simpa only [levels,request,List.map_map,Function.comp_def,act] using assigned
    rw [assignment_act scope,eq]
  have node : Canonical p a (act u q.1) (act u q.2) := by
    refine .node hq ?_
    intro f hf child
    obtain ⟨i,b,slot,key,level,domain⟩ := child_at fields hf child
    obtain ⟨v,atIx,_,canonical⟩ := ih i b slot
    rw [←assigned,List.getElem?_map,level,Option.map_some] at atIx
    rw [Option.some.inj atIx,domain,inst (scopes _ (List.mem_of_getElem? slot))]
    apply canonical
    rw [fixed_head (ty:=b.domain) (by rw [key]; exact fixed),key,same]
  rw [shape,levels,instantiate,act,assigned,result,inst res] at node
  exact node

theorem input {sig params p xs} (ok : matchesInputs sig params p = true)
    (fresh : shapes p = true) (args : arguments sig params xs = true) :
    Input p xs := by
  simp only [matchesInputs,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    and_assoc] at ok
  obtain ⟨len,axes,rigid,_,profiles⟩ := ok
  obtain ⟨size,given⟩ := arguments_iff.mp args
  refine ⟨size.trans len.symm,?_,?_⟩
  · intro v mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    have bound : i < params.length := by
      rw [←size]
      exact (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨x,pos,typed⟩ := given i _ (List.getElem?_eq_getElem bound)
    rw [hit] at pos
    cases pos
    exact typed.closed
  intro a ha
  have entry := axes.mem_iff.mp (List.mem_map_of_mem ha)
  obtain ⟨⟨b,i⟩,mem,visible⟩ := List.mem_filterMap.mp entry
  have slot : params[i]? = some b := List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨v,hit,typed⟩ := given i b slot
  have bound : i < p.inputs.length := by
    rw [len]
    exact (List.getElem?_eq_some_iff.mp slot).choose
  have seq := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fresh).1).1
  have ref : p.inputs[i]? = some (.var i) := by
    rw [seq,List.getElem?_map,List.getElem?_range bound]
    rfl
  simp only [ref,Option.map_some] at visible
  split at visible
  · contradiction
  obtain ⟨x,y⟩ := Prod.mk.inj (Option.some.inj visible)
  have ok := profiles a ha
  have key : (head a.domain).isSome = true := by
    simp only [choices,Bool.and_eq_true] at ok
    exact ok.1.1.1.1
  rw [←x,←y,act]
  simp only [assignment,hit,Option.getD_some]
  apply Typed.induct (R:=fun t r => head r = head a.domain → Canonical p a t r)
    typed (from_constructor ok rigid)
  rw [y,fixed_head key]

#print axioms arguments_iff
#print axioms input
end No.Coverage.Schedule.Data
