import ScheduleText

/- A first-order constructor telescope uses absolute argument levels.
   Each domain sees the preceding fields and the result sees the whole
   spine. Variables denote complete arguments, never partial heads. -/
namespace No.Coverage.Schedule.Data

structure Parameter where
  grade : Kernel.Grade
  hidden : Bool
  domain : P
  deriving DecidableEq

structure Telescope where
  params : List Parameter
  result : P
  deriving DecidableEq

abbrev Signature := List (Nat × Telescope)
abbrev Env := Nat → Option P

def inScope (n : Nat) (p : P) := (vars p).all (· < n)

private inductive State where
  | bound (ty : P)
  | ctor (t : Telescope) (args : Row)

private def finish : State → Option P
  | .bound ty => some ty
  | .ctor t args => do
    guard (args.length = t.params.length ∧ inScope args.length t.result)
    return act (assignment args) t.result

private def scan (sig : Signature) (env : Env) : P → Option State
  | .var i => return .bound (← env i)
  | .symbol k => return .ctor (← sig.lookup k) []
  | .app f x => do
    let .ctor t args ← scan sig env f | failure
    let field ← t.params[args.length]?
    guard (inScope args.length field.domain)
    let u ← scan sig env x
    guard (finish u = some (act (assignment args) field.domain))
    return .ctor t (args ++ [x])

def infer (sig : Signature) (env : Env) (p : P) : Option P :=
  (scan sig env p).bind finish

def has (sig : Signature) (env : Env) (x ty : P) := decide (infer sig env x = some ty)

abbrev Typed (sig : Signature) (x ty : P) := has sig (fun _ => none) x ty = true

theorem has_iff {sig env x ty} : has sig env x ty = true ↔ infer sig env x = some ty :=
  decide_eq_true_eq.to_iff

theorem assignment_act {xs : Row} {dom : P} (ok : inScope xs.length dom = true) (s : Sub) :
    act s (act (assignment xs) dom) = act (assignment (request s xs)) dom := by
  rw [compose]
  apply agree
  intro i hi
  have bound : i < xs.length := of_decide_eq_true (List.all_eq_true.mp ok i hi)
  simp [request,assignment,bound]

private theorem finish_ctor {t xs a} :
    finish (.ctor t xs) = some a ↔ xs.length = t.params.length ∧
      inScope xs.length t.result = true ∧ a = act (assignment xs) t.result := by
  simp [finish,guard,Option.bind_eq_some_iff,and_assoc]
  exact fun _ _ => eq_comm

private theorem scan_app {sig env f x u} :
    scan sig env (.app f x) = some u ↔
      ∃ (t : Telescope) (xs : Row) (p : Parameter),
        scan sig env f = some (.ctor t xs) ∧ t.params[xs.length]? = some p ∧
        inScope xs.length p.domain = true ∧
        has sig env x (act (assignment xs) p.domain) = true ∧
        u = .ctor t (xs ++ [x]) := by
  cases h : scan sig env f with
  | none => simp [scan,h]
  | some state =>
    cases state with
    | bound => simp [scan,h]
    | ctor t xs =>
      cases field : t.params[xs.length]? with
      | none => simp [scan,h,field]
      | some p =>
        simp [scan,h,field,guard,Option.bind_eq_some_iff,has_iff,infer]
        constructor
        · rintro ⟨scope,u,read,typed,rfl⟩
          exact ⟨t,xs,⟨rfl,rfl⟩,p,field,scope,⟨u,read,typed⟩,rfl⟩
        · rintro ⟨_,_,⟨rfl,rfl⟩,q,pos,scope,⟨u,read,typed⟩,rfl⟩
          cases Option.some.inj (field.symm.trans pos)
          exact ⟨scope,u,read,typed,rfl⟩

private def Supplied (sig : Signature) (env : Env) (s : Sub) (p : P) :=
  ∀ i ∈ vars p, ∃ ty, env i = some ty ∧ Typed sig (s i) (act s ty)

-- Closing a constructor prefix determines its whole argument vector.
-- A variable can only be used as a complete argument.
private def Preserved (sig : Signature) (env : Env) (s : Sub) (p : P) (u : State) :=
  (∀ a, finish u = some a → (Typed sig (act s p) (act s a) ↔ Supplied sig env s p)) ∧
  (∀ t xs, u = .ctor t xs → ∀ z, scan sig (fun _ => none) (act s p) = some z ↔
    z = .ctor t (request s xs) ∧ Supplied sig env s p)

private theorem preserved_ctor {sig env s p t xs}
    (prefixes : ∀ z, scan sig (fun _ => none) (act s p) = some z ↔
      z = .ctor t (request s xs) ∧ Supplied sig env s p) :
    Preserved sig env s p (.ctor t xs) := by
  constructor
  · intro a done
    obtain ⟨len,scope,rfl⟩ := finish_ctor.mp done
    rw [Typed,has_iff,infer,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨z,seen,_⟩
      exact ((prefixes z).mp seen).2
    · intro supplied
      refine ⟨_,(prefixes _).mpr ⟨rfl,supplied⟩,finish_ctor.mpr ?_⟩
      rw [request,List.length_map]
      exact ⟨len,scope,assignment_act scope s⟩
  · rintro _ _ eq
    cases eq
    exact prefixes

private theorem scan_act {sig env p u} (ok : scan sig env p = some u) (s : Sub) :
    Preserved sig env s p u := by
  induction p generalizing u with
  | var i =>
    simp [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨a,hit,rfl⟩ := ok
    constructor
    · intro b done
      cases done
      simp [Supplied,vars,act,hit]
    · intro _ _ eq; contradiction
  | symbol i =>
    simp [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨t,hit,rfl⟩ := ok
    apply preserved_ctor
    intro z
    simp [act,scan,hit,Supplied,vars,request]
    exact eq_comm
  | app f x left right =>
    obtain ⟨t,xs,p,fn,slot,scope,checked,rfl⟩ := scan_app.mp ok
    have earlier := (left fn).2 t xs rfl
    obtain ⟨v,arg,done⟩ := Option.bind_eq_some_iff.mp (has_iff.mp checked)
    have later := (right arg).1 _ done
    rw [assignment_act scope s] at later
    apply preserved_ctor
    intro z
    rw [act,scan_app]
    have supplied : Supplied sig env s (.app f x) ↔
        Supplied sig env s f ∧ Supplied sig env s x := List.forall_mem_append
    rw [supplied]
    have len : (request s xs).length = xs.length := List.length_map _
    have cons : request s (xs ++ [x]) = request s xs ++ [act s x] := by simp [request]
    rw [cons]
    constructor
    · rintro ⟨q,ys,b,read,hit,_,ty,rfl⟩
      obtain ⟨eq,init⟩ := (earlier _).mp read
      cases eq
      rw [len,slot] at hit
      cases hit
      exact ⟨rfl,init,later.mp ty⟩
    · rintro ⟨rfl,init,last⟩
      exact ⟨t,request s xs,p,(earlier _).mpr ⟨rfl,init⟩,by rwa [len],by rwa [len],later.mpr last,rfl⟩

theorem has_act {sig env p a} (ok : has sig env p a = true) (s : Sub) :
    Typed sig (act s p) (act s a) ↔
      ∀ i ∈ vars p, ∃ ty, env i = some ty ∧ Typed sig (s i) (act s ty) := by
  obtain ⟨u,read,done⟩ := Option.bind_eq_some_iff.mp (has_iff.mp ok)
  exact (scan_act read s).1 a done

private theorem scan_closed {sig p u} (ok : scan sig (fun _ => none) p = some u) : Closed p := by
  induction p generalizing u with
  | var => simp [scan] at ok
  | symbol => rfl
  | app f x left right =>
    obtain ⟨_,_,_,fn,_,_,arg,_⟩ := scan_app.mp ok
    obtain ⟨_,seen,_⟩ := Option.bind_eq_some_iff.mp (has_iff.mp arg)
    exact List.append_eq_nil_iff.mpr ⟨left fn,right seen⟩

theorem Typed.closed {sig x ty} (h : Typed sig x ty) : Closed x := by
  obtain ⟨_,seen,_⟩ := Option.bind_eq_some_iff.mp (has_iff.mp h)
  exact scan_closed seen

-- A field's later siblings cannot change the meaning of its domain.
private theorem suffix {i : Nat} {dom : P} {xs : Row}
    (ok : inScope i dom = true) (bound : i ≤ xs.length) (ys : Row) :
    act (assignment (xs ++ ys)) dom = act (assignment xs) dom := by
  apply agree
  intro j hj
  have lt : j < i := of_decide_eq_true (List.all_eq_true.mp ok j hj)
  unfold assignment
  rw [List.getElem?_append_left (Nat.lt_of_lt_of_le lt bound)]

private theorem fields {sig env x t xs} (ok : scan sig env x = some (.ctor t xs)) :
    ∃ k, sig.lookup k = some t ∧ x = xs.foldl P.app (.symbol k) ∧
      ∀ i v, xs[i]? = some v → ∃ p, t.params[i]? = some p ∧ inScope i p.domain = true ∧
        has sig env v (act (assignment xs) p.domain) = true := by
  induction x generalizing xs with
  | var => simp [scan,Option.bind_eq_some_iff] at ok
  | symbol k =>
    simp [scan,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hit,rfl,rfl⟩ := ok
    exact ⟨k,hit,rfl,by simp⟩
  | app f x ih _ =>
    obtain ⟨_,prev,p,fn,slot,scope,arg,eq⟩ := scan_app.mp ok
    cases eq
    obtain ⟨k,hit,rfl,earlier⟩ := ih fn
    refine ⟨k,hit,by simp [List.foldl_append],?_⟩
    intro i v atIx
    by_cases lt : i < prev.length
    · rw [List.getElem?_append_left lt] at atIx
      obtain ⟨q,pos,sc,h⟩ := earlier i v atIx
      exact ⟨q,pos,sc,by rwa [suffix sc (Nat.le_of_lt lt)]⟩
    · have size := (List.getElem?_eq_some_iff.mp atIx).choose
      simp only [List.length_append,List.length_singleton] at size
      have same : i = prev.length := by omega
      subst i
      simp at atIx
      subst v
      exact ⟨p,slot,scope,by rwa [suffix scope (Nat.le_refl _)]⟩

theorem Typed.invert {sig x ty} (h : Typed sig x ty) :
    ∃ (k : Nat) (args : Row) (t : Telescope),
      sig.lookup k = some t ∧ x = args.foldl P.app (.symbol k) ∧
      ty = act (assignment args) t.result ∧ args.length = t.params.length ∧
      ∀ (i : Nat) (p : Parameter), t.params[i]? = some p →
        ∃ v, args[i]? = some v ∧ Typed sig v (act (assignment args) p.domain) := by
  obtain ⟨state,seen,done⟩ := Option.bind_eq_some_iff.mp (has_iff.mp h)
  cases state with
  | bound =>
    cases x with
    | app =>
      obtain ⟨_,_,_,_,_,_,_,eq⟩ := scan_app.mp seen
      contradiction
    | _ => simp [scan,Option.bind_eq_some_iff] at seen
  | ctor t args =>
    obtain ⟨k,decl,shape,typed⟩ := fields seen
    obtain ⟨len,_,eq⟩ := finish_ctor.mp done
    refine ⟨k,args,t,decl,shape,eq,len,?_⟩
    intro i p pos
    have lt : i < args.length := len.symm ▸ (List.getElem?_eq_some_iff.mp pos).choose
    have found := List.getElem?_eq_getElem lt
    obtain ⟨q,other,_,term⟩ := typed i _ found
    cases Option.some.inj (other.symm.trans pos)
    exact ⟨_,found,term⟩

theorem size_args (f : P) (args : Row) :
    sizeOf f ≤ sizeOf (args.foldl P.app f) ∧
    ∀ v ∈ args, sizeOf v < sizeOf (args.foldl P.app f) := by
  induction args generalizing f with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := ih (.app f x)
    simp only [List.foldl_cons,List.forall_mem_cons]
    simp only [P.app.sizeOf_spec] at le
    exact ⟨by omega,by omega,tail⟩

-- Recurse at the instantiated field types recovered from this very
-- term. Hidden parameters and visible arguments share the same order.
theorem Typed.induct {sig x ty} {R : P → P → Prop} (h : Typed sig x ty)
    (step : ∀ (k : Nat) (args : Row) (t : Telescope),
      sig.lookup k = some t → args.length = t.params.length →
      (∀ (i : Nat) (p : Parameter), t.params[i]? = some p →
        ∃ v, args[i]? = some v ∧ Typed sig v (act (assignment args) p.domain) ∧
          R v (act (assignment args) p.domain)) →
      R (args.foldl P.app (.symbol k)) (act (assignment args) t.result)) :
    R x ty := by
  obtain ⟨k,args,t,hit,shape,result,len,each⟩ := h.invert
  subst x ty
  apply step k args t hit len
  intro i p pos
  obtain ⟨v,found,typed⟩ := each i p pos
  exact ⟨v,found,typed,Typed.induct typed step⟩
termination_by sizeOf x
decreasing_by rw [shape]; exact (size_args (.symbol k) args).2 v (List.mem_of_getElem? found)

-- Appending fresh entries cannot change the interpretation of a
-- successful lookup. A completed term uses only registered symbols.
def usesOnly (ok : Nat → Bool) : P → Bool
  | .var _ => true
  | .symbol k => ok k
  | .app f x => usesOnly ok f && usesOnly ok x

private theorem scan_append {sig env x u} (hit : scan sig env x = some u)
    (extra : Signature) {ok : Nat → Bool} (known : ∀ k t, sig.lookup k = some t → ok k) :
    scan (sig ++ extra) env x = some u ∧ usesOnly ok x := by
  induction x generalizing u with
  | var i => exact ⟨hit,rfl⟩
  | symbol k =>
    simp [scan,Option.bind_eq_some_iff] at hit
    obtain ⟨t,found,rfl⟩ := hit
    exact ⟨by simp [scan,List.lookup_append,found],known k t found⟩
  | app f x ih jh =>
    obtain ⟨t,xs,p,left,slot,within,right,rfl⟩ := scan_app.mp hit
    obtain ⟨v,child,done⟩ := Option.bind_eq_some_iff.mp (has_iff.mp right)
    obtain ⟨prefixRead,prior⟩ := ih left
    obtain ⟨read,valid⟩ := jh child
    refine ⟨scan_app.mpr ⟨_,_,_,prefixRead,slot,within,?_,rfl⟩,Bool.and_eq_true_iff.mpr ⟨prior,valid⟩⟩
    exact has_iff.mpr (Option.bind_eq_some_iff.mpr ⟨_,read,done⟩)

theorem has_append {sig env x a} (typed : has sig env x a)
    (extra : Signature) {ok : Nat → Bool} (known : ∀ k t, sig.lookup k = some t → ok k) :
    has (sig ++ extra) env x a ∧ usesOnly ok x := by
  obtain ⟨u,hit,done⟩ := Option.bind_eq_some_iff.mp (has_iff.mp typed)
  obtain ⟨read,valid⟩ := scan_append hit extra known
  exact ⟨has_iff.mpr (Option.bind_eq_some_iff.mpr ⟨_,read,done⟩),valid⟩

theorem has_var {sig env i a} : has sig env (.var i) a ↔ env i = some a := by
  cases h : env i <;> simp [has_iff,infer,scan,finish,h]

theorem has_local {sig env p ty} (typed : has sig env p ty) (i) (mem : i ∈ vars p) :
    (env i).isSome := by
  obtain ⟨z,read,done⟩ := Option.bind_eq_some_iff.mp (has_iff.mp typed)
  clear typed done
  induction p generalizing z with
  | var j =>
    simp [vars] at mem
    cases mem
    simp [scan,Option.bind_eq_some_iff] at read
    exact Option.isSome_iff_exists.mpr ⟨_,read.choose_spec.1⟩
  | symbol => contradiction
  | app f x ih jh =>
    obtain ⟨_,_,_,fn,_,_,arg,_⟩ := scan_app.mp read
    rcases List.mem_append.mp mem with h|h
    · exact ih h _ fn
    · obtain ⟨_,seen,_⟩ := Option.bind_eq_some_iff.mp (has_iff.mp arg)
      exact jh h _ seen

-- The converse of constructor inversion works in an open environment.
-- At each argument only earlier fields can affect its domain.
theorem has_constructor {sig : Signature} {env : Env} {k t} {args : Row} (entry : sig.lookup k = some t)
    (len : args.length = t.params.length)
    (scope : inScope t.params.length t.result)
    (given : ∀ (i : Nat) p, t.params[i]? = some p →
      inScope i p.domain ∧ ∃ v, args[i]? = some v ∧ has sig env v (act (assignment args) p.domain)) :
    has sig env (args.foldl P.app (.symbol k)) (act (assignment args) t.result) := by
  suffices exactPrefix : ∀ fields : Row, fields.length ≤ t.params.length →
      (∀ (i : Nat) v, fields[i]? = some v → ∃ p, t.params[i]? = some p ∧
        inScope i p.domain ∧ has sig env v (act (assignment fields) p.domain)) →
        scan sig env (fields.foldl P.app (.symbol k)) = some (.ctor t fields) by
    refine has_iff.mpr (Option.bind_eq_some_iff.mpr
      ⟨_,exactPrefix args (Nat.le_of_eq len) ?_,finish_ctor.mpr ⟨len,by rwa [len],rfl⟩⟩)
    intro i v hit
    have h : i < t.params.length := len ▸ (List.getElem?_eq_some_iff.mp hit).choose
    have atIndex := List.getElem?_eq_getElem h
    obtain ⟨early,_,read,value⟩ := given i _ atIndex
    cases Option.some.inj (hit.symm.trans read)
    exact ⟨_,atIndex,early,value⟩
  intro fields
  rw [← List.reverse_reverse fields]
  generalize fields.reverse = rev
  induction rev with
  | nil => intros; simp [scan,entry]
  | cons x tail ih =>
    rw [List.reverse_cons]
    let fields := tail.reverse
    intro length provided
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨p,pos,early,value⟩ := provided fields.length x (by simp [fields])
    rw [suffix early (Nat.le_refl _)] at value
    refine scan_app.mpr ⟨t,fields,p,ih (by simp at length ⊢; omega) ?_,pos,early,value,rfl⟩
    intro i v hit
    have small := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨b,atB,scope,valid⟩ := provided i v (by rwa [List.getElem?_append_left small])
    exact ⟨b,atB,scope,by rwa [suffix scope (Nat.le_of_lt small)] at valid⟩

#print axioms has_append
#print axioms has_constructor
#print axioms assignment_act
#print axioms has_act
#print axioms Typed.closed
#print axioms Typed.invert
#print axioms Typed.induct
end No.Coverage.Schedule.Data
