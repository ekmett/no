import OpenExecution

/- Give each ambient slot a fresh nullary symbol for the duration of a
   coverage proof. The schedule keeps its original numbering. Reopening
   a symbol recovers its lexical address, even at repeated types. -/
namespace No.Coverage.Schedule.Data.Live.Ambient

-- Leave the namespace of proof symbols free as well. These keys are
-- internal to coverage and cannot name a relation or a clause either.
def marker (d : Checked) (i : Nat) := 2 * ((Source.required d).length + i)
@[simp] theorem marker_inj (d i j) : marker d i = marker d j ↔ i = j := by
  unfold marker
  omega

def close (d : Checked) : Sub := fun i => .symbol (marker d i)
def original (d : Checked) (k : Nat) := decide (k / 2 < d.names.length)
def prior (d : Checked) := usesOnly (original d)

def reopen (d : Checked) : P → P
  | .var i => .var i
  | .symbol k => if original d k then .symbol k else .var (k / 2 - (Source.required d).length)
  | .app f x => .app (reopen d f) (reopen d x)

theorem known {d : Checked} {k t} (slot : d.sig.lookup k = some t) : original d k := by
  obtain ⟨_,_,atName⟩ := d.labels _ _ slot
  exact decide_eq_true (List.getElem?_eq_some_iff.mp atName).choose

@[simp] theorem not_original (d i) : original d (marker d i) = false := by
  simp [original,marker,Source.required]
  omega

theorem not_global (d i) : (Source.required d)[marker d i / 2]? = none :=
  List.getElem?_eq_none (by simp [marker])

@[simp] theorem local_ref (d i) : reopen d (close d i) = .var i := by
  simp only [close,reopen,not_original,Bool.false_eq_true,if_false]
  simp [marker]

theorem commute {d p} (ok : prior d p) (s : Sub) :
    reopen d (act s p) = act (reopen d ∘ s) p := by
  induction p with
  | var => rfl
  | symbol k => simp [act,reopen,show original d k = true from ok]
  | app f x l r =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simp only [act,reopen,l a,r b]

theorem roundtrip {d p} (ok : prior d p) : reopen d (act (close d) p) = p := by
  rw [commute ok]
  have e : reopen d ∘ close d = P.var := funext (local_ref d)
  rw [e]
  induction p <;> simp_all [act,prior,usesOnly]

theorem assigned (d xs) : reopen d ∘ assignment xs = assignment (xs.map (reopen d)) := by
  funext i
  simp only [Function.comp_apply,assignment,List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem closed (d p) : Closed (act (close d) p) := by
  induction p <;> simp_all [Closed,vars,act,close]

def localType (d : Checked) (ctx : Context) (i : Nat) :=
  Telescope.mk [] (act (close d) ((env ctx i).getD (.var i)))

def locals (d : Checked) (ctx : Context) : Signature :=
  (List.range ctx.length).map fun i => (marker d i,localType d ctx i)

def extend (d : Checked) (ctx : Context) := d.sig ++ locals d ctx

theorem fresh {d : Checked} (i) : d.sig.lookup (marker d i) = none := by
  cases hit : d.sig.lookup (marker d i) with
  | none => rfl
  | some t => exact False.elim (by simpa using known hit)

theorem lookup {ctx i a} (d : Checked) (seen : env ctx i = some a) :
    (extend d ctx).lookup (marker d i) = some ⟨[],act (close d) a⟩ := by
  obtain ⟨_,slot,rfl⟩ := Option.map_eq_some_iff.mp seen
  have bound := (List.getElem?_eq_some_iff.mp slot).choose
  have seek (js : List Nat) :
      (js.map (fun j => (marker d j,localType d ctx j))).lookup (marker d i) =
        if i ∈ js then some (localType d ctx i) else none := by
    induction js with
    | nil => simp
    | cons j js ih =>
      by_cases eq : j = i
      · subst j; simp
      · have ne : marker d j ≠ marker d i := by unfold marker; omega
        simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne),ih,Ne.symm eq]
  rw [extend,List.lookup_append,fresh,locals,seek]
  simp [bound,localType,seen]

theorem close_typed {d : Checked} {ctx x ty} (typed : has d.sig (env ctx) x ty) :
    Typed (extend d ctx) (act (close d) x) (act (close d) ty) ∧
    reopen d (act (close d) x) = x := by
  obtain ⟨larger,stable⟩ := has_append typed (locals d ctx) (ok:=original d) (fun _ _ => known)
  refine ⟨(has_act larger (close d)).mpr ?_,roundtrip stable⟩
  intro i hit
  obtain ⟨a,entry⟩ := Option.isSome_iff_exists.mp (has_local typed i hit)
  refine ⟨a,entry,?_⟩
  have h := has_constructor (env:=fun _ => none) (args:=[]) (lookup d entry) rfl
    (by simp [inScope,show vars (act (close d) a) = [] from closed d a]) (by simp)
  have id : act (assignment []) (act (close d) a) = act (close d) a := by
    rw [compose]; rfl
  rwa [id] at h

-- Any lookup in the appended signature comes from exactly one side.
theorem split {d ctx k t} (slot : (extend d ctx).lookup k = some t) :
    d.sig.lookup k = some t ∨
    ∃ i a, env ctx i = some a ∧ k = marker d i ∧ t = ⟨[],act (close d) a⟩ := by
  rw [extend,List.lookup_append] at slot
  cases h : d.sig.lookup k with
  | some u => rw [h] at slot; exact .inl slot
  | none =>
    rw [h] at slot
    have mem : (k,t) ∈ locals d ctx := by
      have extra : (locals d ctx).lookup k = some t := slot
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp extra
      simp [eq]
    obtain ⟨i,inside,same⟩ := List.mem_map.mp mem
    cases same
    obtain ⟨a,hit⟩ : ∃ a, env ctx i = some a := by
      unfold env
      rw [List.getElem?_eq_getElem (List.mem_range.mp inside)]
      exact ⟨_,rfl⟩
    exact .inr ⟨i,a,hit,rfl,by simp [localType,hit]⟩

def clean (d : Checked) (t : Telescope) :=
  (prior d t.result && inScope t.params.length t.result) &&
    t.params.zipIdx.all fun (p,i) => prior d p.domain && inScope i p.domain

private theorem emit_prefix {d : Checked} {k t} (decl : d.sig.lookup k = some t)
    {args : Row} (bound : args.length ≤ t.params.length)
    (fields : ∀ x ∈ args, ∃ tree, object d x = some tree) :
    ∃ name ts, object d (args.foldl P.app (.symbol k)) = some (.app name ts) ∧
      ts.length = args.length ∧ head (args.foldl P.app (.symbol k)) = some k := by
  obtain ⟨even,name,atName⟩ := d.labels k t decl
  rw [← List.reverse_reverse args] at bound fields ⊢
  generalize args.reverse = xs at bound fields ⊢
  induction xs with
  | nil => exact ⟨name,[],by simp [object,Source.labelAt,even,guard,atName],rfl,by simp [head,even]⟩
  | cons x xs ih =>
    rw [List.reverse_cons] at fields bound ⊢
    have lt : xs.reverse.length < t.params.length := by simpa using bound
    obtain ⟨label,ts,prev,len,tag⟩ := ih (Nat.le_of_lt lt) (fun y hy =>
      fields y (List.mem_append_left _ hy))
    obtain ⟨v,arg⟩ := fields x (by simp)
    have pos : ts.length < t.params.length := len.symm ▸ lt
    refine ⟨label,ts ++ [(t.params[ts.length].hidden,v)],?_,by simp [len],?_⟩
    · simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,object,prev,tag,
        Option.bind_eq_bind,Option.bind_some,decl,List.getElem?_eq_getElem pos,arg]
      rfl
    · simpa [List.foldl_append,head] using tag

private theorem map_fold (d : Checked) (args : Row) (x) :
    reopen d (args.foldl P.app x) = (args.map (reopen d)).foldl P.app (reopen d x) := by
  induction args generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih (.app x y)

def ready (d : Checked) (ctx : Context) :=
  d.sig.all (fun e => clean d e.2) && ctx.all fun b => prior d b.2

theorem recovered {d ctx x ty} (ok : ready d ctx) (h : Typed (extend d ctx) x ty) :
    has d.sig (env ctx) (reopen d x) (reopen d ty) ∧ ∃ tree, object d (reopen d x) = some tree := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true] at ok
  apply Typed.induct (R:=fun x ty =>
    has d.sig (env ctx) (reopen d x) (reopen d ty) ∧ ∃ tree, object d (reopen d x) = some tree) h
  intro k args t hit len fields
  rcases split hit with originalSlot | ⟨i,a,read,rfl,rfl⟩
  · have present : (k,t) ∈ d.sig := by
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp originalSlot
      simp [eq]
    have well := ok.1 _ present
    simp only [clean,Bool.and_eq_true,List.all_eq_true] at well
    have tag : reopen d (.symbol k) = .symbol k := by simp [reopen,known originalSlot]
    rw [map_fold,tag,commute well.1.1,assigned]
    constructor
    · apply has_constructor originalSlot (by simpa using len) well.1.2
      intro i p pos
      obtain ⟨prior,scope⟩ := well.2 (p,i) (List.mem_zipIdx_iff_getElem?.mpr pos)
      obtain ⟨v,read,_,typed,_⟩ := fields i p pos
      rw [commute prior,assigned] at typed
      exact ⟨scope,_,by rw [List.getElem?_map,read]; rfl,typed⟩
    · obtain ⟨_,_,out,_⟩ := emit_prefix originalSlot (args:=args.map (reopen d))
        (by simp [len]) (by
          intro v mem
          obtain ⟨e,atArg,rfl⟩ := List.mem_map.mp mem
          obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp atArg
          have inside : i < t.params.length := len ▸ (List.getElem?_eq_some_iff.mp pos).choose
          obtain ⟨_,other,_,_,printed⟩ := fields i _ (List.getElem?_eq_getElem inside)
          cases Option.some.inj (pos.symm.trans other)
          exact printed)
      exact ⟨_,out⟩
  · have empty : args = [] := List.length_eq_zero_iff.mp len
    subst args
    obtain ⟨p,atSlot,rfl⟩ := Option.map_eq_some_iff.mp read
    have stable := ok.2 p (List.mem_of_getElem? atSlot)
    change has d.sig (env ctx) (reopen d (close d i))
      (reopen d (act (assignment []) (act (close d) p.2))) ∧
      ∃ tree, object d (reopen d (close d i)) = some tree
    rw [local_ref,compose]
    change has d.sig (env ctx) (.var i) (reopen d (act (close d) p.2)) ∧ _
    rw [roundtrip stable,has_var]
    exact ⟨read,_,rfl⟩

#print axioms not_global
#print axioms close_typed
#print axioms recovered

end No.Coverage.Schedule.Data.Live.Ambient
