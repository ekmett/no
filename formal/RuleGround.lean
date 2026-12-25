import RuleTree

/- Adequacy for the ground, fully applied fragment of a free signature.
   Ground uses the actual argument spine of each application as a single
   substitution, including hidden arguments and premise proofs. Each
   premise belongs to the family declared at that telescope position. -/
namespace No.RuleTree

-- Each argument carries the hidden bit of its formal binder.
inductive Term where
  | app (name : String) (args : List (Bool × Term))

abbrev Spine := List (Bool × Term)

def encode {s} : Tree s → Term
  | .node op xs => .app op.val.1 (List.ofFn fun i => (false, encode (xs i)))

theorem faithful {s} : Function.Injective (@encode s) := by
  intro x
  induction x with
  | node op xs ih =>
    rintro ⟨op',ys⟩ eq
    simp only [encode, Term.app.injEq] at eq
    have arity := congrArg List.length eq.2
    simp only [List.length_ofFn] at arity
    have : op = op' := Subtype.ext (Prod.ext eq.1 arity)
    subst op'
    have : xs = ys := by
      funext i
      have same := congrArg (fun l => l[i.val]?) eq.2
      exact ih i (by simpa [List.getElem?_ofFn,i.isLt] using same)
    rw [this]

def read (a : Spine) (i : Nat) : Option Term := a[i]?.map Prod.snd

-- The two object spines of the conclusion use the same pattern grammar.
-- Each argument of a constructor is a visible application at its own index.
def Inst (a : Spine) : Output → Term → Prop
  | .alias x,t => read a x = some t
  | .make h xs,.app op args => op = h ∧ args.length = xs.length ∧
    ∀ (i x : Nat), xs[i]? = some x → ∃ t, read a x = some t ∧ args[i]? = some (false,t)

mutual
  inductive Ground (p : Plan) : String → Tree p.inputs → Tree p.outputs → Term → Prop where
    | apply {r : Clause} {a : Spine} {x y} : r ∈ p.rules →
        a.length = r.telescope.length →
        (∀ i b, r.telescope[i]? = some b → Typed p a i b) →
        Inst a (.make r.ctor r.fields) (encode x) →
        Inst a r.result (encode y) →
        Ground p r.family x y (.app r.name a)

  inductive Typed (p : Plan) : Spine → Nat → Binder → Prop where
    | input {x : Tree p.inputs} : a[i]? = some (h,encode x) → Typed p a i (.param h p.src)
    | output {y : Tree p.outputs} : a[i]? = some (h,encode y) → Typed p a i (.param h p.dst)
    | premise {x : Tree p.inputs} {y : Tree p.outputs} :
        u < i → v < i → read a u = some (encode x) → read a v = some (encode y) →
        a[i]? = some (false,d) → Ground p f x y d → Typed p a i (.call f u v)
end

variable {p : Plan} {r : Clause} {a : Spine}

private theorem Inst.unique {o u v} (l : Inst a o u) (q : Inst a o v) : u = v := by
  cases o with
  | alias i => exact Option.some.inj (l.symm.trans q)
  | make h xs =>
    cases u with
    | app f us =>
      cases v with
      | app g vs =>
        simp only [Inst] at l q
        refine Term.app.injEq .. |>.mpr ⟨l.1.trans q.1.symm, ?_⟩
        apply List.ext_getElem (l.2.1.trans q.2.1.symm)
        intro i hi hj
        have index := List.getElem?_eq_getElem (show i < xs.length by rwa [← l.2.1])
        obtain ⟨t,ht,left⟩ := l.2.2 _ _ index
        obtain ⟨w,hw,right⟩ := q.2.2 _ _ index
        rw [List.getElem?_eq_getElem hi] at left
        rw [List.getElem?_eq_getElem hj] at right
        have := Option.some.inj (ht.symm.trans hw)
        subst w
        exact Option.some.inj (left.trans right.symm)

private theorem field_index {α} [BEq α] [LawfulBEq α] {xs : List α} {i x} (n : xs.Nodup)
    (atIx : xs[i]? = some x) : xs.idxOf x = i := by
  induction xs generalizing i with
  | nil => cases i <;> cases atIx
  | cons y ys ih =>
    cases i with
    | zero => have : y = x := Option.some.inj atIx; subst y; exact List.idxOf_cons_self
    | succ i =>
      rw [List.getElem?_cons_succ] at atIx
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp n
      have ne : y ≠ x := by
        rintro rfl
        exact fresh (List.mem_iff_getElem?.mpr ⟨i,atIx⟩)
      rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,ih tail atIx]
      rfl

-- A validated signature gives each proof constructor a single owner.
-- This is independent of the chosen object sorts and argument values.
private theorem clause_unique {r s : Clause} (ok : validate p = true)
    (left : r ∈ p.rules) (right : s ∈ p.rules) (eq : r.name = s.name) : r = s := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp left
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp right
  have l := field_index (names_unique ok) (i:=i) (x:=r.name) (by simp [hi])
  have u := field_index (names_unique ok) (i:=j) (x:=s.name) (by simp [hj])
  rw [eq,u] at l
  subst j
  exact Option.some.inj (hi.symm.trans hj)

private theorem Ground.origin {f x y name a} (g : Ground p f x y (.app name a)) :
    ∃ r ∈ p.rules, r.name = name ∧ r.family = f ∧
      Inst a (.make r.ctor r.fields) (encode x) ∧ Inst a r.result (encode y) := by
  cases g with
  | apply mem _ _ src dst => exact ⟨_,mem,rfl,rfl,src,dst⟩

theorem Ground.family_unique {f k t u x y name a b} (ok : validate p = true)
    (left : Ground p f t u (.app name a)) (right : Ground p k x y (.app name b)) :
    f = k := by
  obtain ⟨r,l,hr,rfl,_⟩ := left.origin
  obtain ⟨s,h,hs,rfl,_⟩ := right.origin
  exact congrArg Clause.family (clause_unique ok l h (hr.trans hs.symm))

-- The complete evidence fixes both objects as well as the family.
-- This leaves room for overlapping clauses at one input.
theorem Ground.unique {f k t u x y d} (ok : validate p = true)
    (left : Ground p f t u d) (right : Ground p k x y d) :
    f = k ∧ t = x ∧ u = y := by
  cases d
  obtain ⟨r,l,hr,rfl,src,dst⟩ := left.origin
  obtain ⟨s,h,hs,rfl,src',dst'⟩ := right.origin
  cases clause_unique ok l h (hr.trans hs.symm)
  exact ⟨rfl,faithful (src.unique src'),faithful (dst.unique dst')⟩

private def Inputs {s} (a : Spine) (r : Clause) (t : Tree s) : Prop :=
  ∀ i ∈ r.fields, ∃ x, child r t i = some x ∧ read a i = some (encode x)

-- A lookup by parameter level must recover the right child, even when
-- declaration order, premise order and constructor order all differ.
private theorem input_iff {s} {t : Tree s} (n : r.fields.Nodup) :
    Inst a (.make r.ctor r.fields) (encode t) ↔
      (r.ctor,r.fields.length) = head t ∧ Inputs a r t := by
  cases t with
  | node op xs =>
    simp only [encode, Inst, List.length_ofFn, head]
    constructor
    · rintro ⟨h,len,get⟩
      refine ⟨Prod.ext h.symm len.symm,?_⟩
      intro k hk
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hk
      obtain ⟨t,ht,atIx⟩ := get i k hi
      have lt : i < op.val.2 := by rw [len]; exact (List.getElem?_eq_some_iff.mp hi).1
      simp [lt] at atIx
      refine ⟨xs ⟨i,lt⟩,by simp [child,field_index n hi,lt],?_⟩
      rw [atIx]
      exact ht
    · rintro ⟨shape,get⟩
      obtain ⟨h,len⟩ := Prod.mk.inj shape
      refine ⟨h.symm,len.symm,?_⟩
      intro i k hi
      obtain ⟨t,atIx,ht⟩ := get k (List.mem_iff_getElem?.mpr ⟨i,hi⟩)
      have lt : i < op.val.2 := by rw [←len]; exact (List.getElem?_eq_some_iff.mp hi).1
      simp [child,field_index n hi,lt] at atIx
      exact ⟨encode t,ht,by simp [lt,atIx]⟩

private def Results {s} (a : Spine) (env : Env s) (ys : List Nat) : Prop :=
  ∀ i ∈ ys, ∃ y, env.lookup i = some y ∧ read a i = some (encode y)

private theorem picked {s} {env : Env s} {ys us} (ok : pick env ys = some us) :
    us.length = ys.length ∧
    ∀ (i k : Nat), ys[i]? = some k → us[i]? = env.lookup k := by
  induction ys generalizing us with
  | nil => simp [pick] at ok; simp [ok]
  | cons y ys ih =>
    simp [pick, Option.bind_eq_some_iff] at ok
    obtain ⟨v,hv,vs,hvs,rfl⟩ := ok
    obtain ⟨len,atIx⟩ := ih hvs
    refine ⟨by simp [len],?_⟩
    intro i k hi
    cases i with
    | zero => simp at hi; subst k; simp [hv]
    | succ i => exact atIx i k hi

private theorem output_ok {s env ys o} {y : Tree s} (valid : Output.valid s ys o = true)
    (results : Results a env ys) (ok : o.construct env = some y) :
    Inst a o (encode y) := by
  cases o with
  | alias k =>
    obtain ⟨v,hv,ht⟩ := results k (by simpa [Output.valid] using valid)
    have := Option.some.inj (hv.symm.trans ok)
    subst v
    exact ht
  | make op xs =>
    simp [Output.valid] at valid
    simp [Output.construct,Option.bind_eq_some_iff] at ok
    obtain ⟨us,pickedArgs,ok⟩ := ok
    split at ok <;> cases ok
    obtain ⟨len,atIx⟩ := picked pickedArgs
    simp only [encode,Inst,List.length_ofFn]
    refine ⟨trivial,len,?_⟩
    intro i k hi
    obtain ⟨v,hv,ht⟩ := results k (valid.2 k (List.mem_iff_getElem?.mpr ⟨i,hi⟩))
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp ((atIx i k hi).trans hv)
    exact ⟨encode v,ht,by simp [lt,e]⟩

theorem call_iff {c : Call} :
    c ∈ r.calls ↔ r.telescope[c.position]? = some (.call c.family c.input c.result) := by
  simp only [Clause.calls,List.mem_filterMap]
  constructor
  · rintro ⟨⟨b,i⟩,mem,h⟩
    cases b <;> cases h
    exact List.mk_mem_zipIdx_iff_getElem?.mp mem
  · intro h
    exact ⟨(.call c.family c.input c.result,c.position),List.mk_mem_zipIdx_iff_getElem?.mpr h,rfl⟩

private theorem bound {i sort} (h : r.param i sort = true) :
    ∃ hidden, r.telescope[i]? = some (.param hidden sort) := by
  unfold Clause.param at h
  split at h
  · rename_i hidden s hit
    rw [beq_iff_eq] at h
    exact ⟨hidden,h ▸ hit⟩
  · contradiction

private theorem parameter {i h sort} (valid : r.valid p = true)
    (given : r.telescope[i]? = some (.param h sort)) :
    (i ∈ r.fields ∧ sort = p.src) ∨
    (i ∈ r.calls.map Call.result ∧ sort = p.dst) := by
  obtain ⟨_,inputs,calls,_⟩ := schedule valid
  simp only [Clause.valid,Bool.and_eq_true,List.all_eq_true] at valid
  have slot := valid.1.1.2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr given)
  simp only [List.contains_iff,List.mem_append] at slot
  rcases slot with lhs | rhs
  · exact .inl ⟨lhs,by simpa [Clause.param,given] using inputs i lhs⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp rhs
    exact .inr ⟨List.mem_map_of_mem hc,by simpa [Clause.param,given] using (calls c hc).2.2.2⟩

private theorem unchanged {t cs env final i}
    (ps : Premises p r t cs env final) (fresh : i ∉ cs.map Call.result) :
    final.lookup i = env.lookup i := by
  induction cs generalizing env with
  | nil => cases ps; rfl
  | cons c cs ih =>
    cases ps with
    | cons _ _ next =>
      simp only [List.map_cons,List.mem_cons,not_or] at fresh
      rw [ih next fresh.2]
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr fresh.1]

private theorem collect {t : Tree p.inputs} (cs : List Call) (env : Env p.outputs)
    (fresh : (cs.map Call.result).Nodup)
    (given : ∀ c ∈ cs, ∃ x y, child r t c.input = some x ∧
      read a c.result = some (encode y) ∧ Derives p c.family x y) :
    ∃ final, Premises p r t cs env final ∧ Results a final (cs.map Call.result) := by
  induction cs generalizing env with
  | nil => exact ⟨env,.nil,by simp [Results]⟩
  | cons c cs ih =>
    obtain ⟨x,y,hx,hy,proof⟩ := given c (by simp)
    obtain ⟨head,tail⟩ := List.nodup_cons.mp fresh
    obtain ⟨final,rest,results⟩ := ih ((c.result,y)::env) tail
      (fun b hb => given b (List.mem_cons_of_mem _ hb))
    refine ⟨final,.cons hx proof rest,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | more
    · exact ⟨y,by rw [unchanged rest head]; simp,hy⟩
    · exact results i more

-- Every well-typed clause application supplies all recursive derivations.
-- Recover their order from the telescope and the environment from the spine.
theorem recover {f t u d} (valid : ∀ r ∈ p.rules, r.valid p = true)
    (g : Ground p f t u d) : Derives p f t u := by
  induction g using Ground.rec (motive_2 := fun a _ b _ =>
    ∀ family i j, b = .call family i j → ∃ x y,
      read a i = some (encode x) ∧ read a j = some (encode y) ∧ Derives p family x y) with
  | input | output => intros; contradiction
  | premise _ _ hx hy _ _ ih =>
    rename_i family i j h
    cases h
    exact ⟨_,_,hx,hy,ih⟩
  | @apply r a t u mem _ _ input out ih =>
    have valid := valid r mem
    obtain ⟨fresh,_,scope,returns⟩ := schedule valid
    obtain ⟨shape,fields⟩ := (input_iff (List.nodup_append.mp fresh).1).mp input
    have ready (c : Call) (hc : c ∈ r.calls) :
        ∃ x y, child r t c.input = some x ∧ read a c.result = some (encode y) ∧
          Derives p c.family x y := by
      obtain ⟨x,y,hx,hy,proof⟩ := ih _ _ (call_iff.mp hc) _ _ _ rfl
      obtain ⟨x',get,hx'⟩ := fields c.input (scope c hc).2.2.1
      have := faithful (Option.some.inj (hx.symm.trans hx'))
      subst x'
      exact ⟨x,y,get,hy,proof⟩
    obtain ⟨env,ps,results⟩ := collect r.calls [] (List.nodup_append.mp fresh).2.1 ready
    obtain ⟨v,hv⟩ := output_covered returns env (by
      intro i hi
      obtain ⟨_,hit,_⟩ := results i hi
      obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
      simp)
    have := faithful (out.unique (output_ok returns results hv))
    subst v
    exact .apply mem shape ps hv

private def Evidence (p : Plan) (r : Clause) (t : Tree p.inputs)
    (cs : List Call) (env : Env p.outputs) : Prop :=
  ∀ c ∈ cs, ∃ x y d, child r t c.input = some x ∧ env.lookup c.result = some y ∧
    Ground p c.family x y d

-- Fill each original position. The proof argument at a call occupies one
-- position, even though it never binds a variable of the conclusion.
def Fills (p : Plan) (r : Clause) (t : Tree p.inputs) (env : Env p.outputs)
    (i : Nat) (b : Binder) (arg : Bool × Term) : Prop :=
  match b with
  | .param h _ =>
    (i ∈ r.fields → ∃ x, child r t i = some x ∧ arg = (h,encode x)) ∧
    (i ∈ r.calls.map Call.result → ∃ y, env.lookup i = some y ∧ arg = (h,encode y))
  | .call f u v =>
    ∃ x y d, child r t u = some x ∧ env.lookup v = some y ∧
      Ground p f x y d ∧ arg = (false,d)

private theorem tabulate {xs : List α} {P : Nat → α → β → Prop}
    (each : ∀ i x, xs[i]? = some x → ∃ y, P i x y) :
    ∃ ys : List β, ys.length = xs.length ∧
      ∀ i x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ P i x y := by
  induction xs generalizing P with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := each 0 x rfl
    obtain ⟨ys,len,atIx⟩ := ih (P := fun i => P (i+1)) (fun i => each (i+1))
    refine ⟨y::ys,by simp [len],?_⟩
    intro i z given
    cases i with
    | zero => have : x = z := Option.some.inj given; subst z; exact ⟨y,rfl,hy⟩
    | succ i => exact atIx i z given

private theorem fill {t env} (valid : r.valid p = true)
    (shape : (r.ctor,r.fields.length) = head t) (ps : Evidence p r t r.calls env) :
    ∃ a : Spine, a.length = r.telescope.length ∧
      ∀ i b, r.telescope[i]? = some b → ∃ d, a[i]? = some d ∧ Fills p r t env i b d := by
  have slot (i : Nat) (b : Binder) (given : r.telescope[i]? = some b) :
      ∃ d, Fills p r t env i b d := by
    cases b with
    | param h sort =>
      have disjoint := (List.nodup_append.mp (schedule valid).1).2.2
      rcases parameter valid given with ⟨input,_⟩ | ⟨output,_⟩
      · obtain ⟨x,hx⟩ := child_exists shape input
        exact ⟨(h,encode x),fun _ => ⟨x,hx,rfl⟩,fun ho => (disjoint _ input _ ho rfl).elim⟩
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp output
        obtain ⟨_,y,_,_,hy,_⟩ := ps c hc
        exact ⟨(h,encode y),fun hi => (disjoint _ hi _ (List.mem_map_of_mem hc) rfl).elim,
          fun _ => ⟨y,hy,rfl⟩⟩
    | call f u v =>
      obtain ⟨x,y,d,hx,hy,g⟩ := ps ⟨i,f,u,v⟩ (call_iff.mpr given)
      exact ⟨(false,d),x,y,d,hx,hy,g,rfl⟩
  exact tabulate slot

theorem apply_spine {t env u} (mem : r ∈ p.rules) (valid : r.valid p = true)
    (shape : (r.ctor,r.fields.length) = head t) (len : a.length = r.telescope.length)
    (slots : ∀ i b, r.telescope[i]? = some b → ∃ d, a[i]? = some d ∧ Fills p r t env i b d)
    (out : r.result.construct env = some u) : Ground p r.family t u (.app r.name a) := by
  obtain ⟨n,inputs,calls,returns⟩ := schedule valid
  have fields : Inputs a r t := by
    intro i hi
    obtain ⟨h,given⟩ := bound (inputs i hi)
    obtain ⟨arg,hit,atIx⟩ := slots i _ given
    obtain ⟨x,hx,rfl⟩ := atIx.1 hi
    exact ⟨x,hx,by simp [read,hit]⟩
  have results : Results a env (r.calls.map Call.result) := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
    obtain ⟨h,given⟩ := bound (calls c hc).2.2.2
    obtain ⟨arg,hit,atIx⟩ := slots _ _ given
    obtain ⟨y,hy,rfl⟩ := atIx.2 (List.mem_map_of_mem hc)
    exact ⟨y,hy,by simp [read,hit]⟩
  refine .apply mem len ?_
    ((input_iff (List.nodup_append.mp n).1).mpr ⟨shape,fields⟩)
    (output_ok returns results out)
  intro i b given
  obtain ⟨arg,hit,atIx⟩ := slots i b given
  cases b with
  | param h sort =>
    rcases parameter valid given with ⟨hi,rfl⟩ | ⟨ho,rfl⟩
    · obtain ⟨_,_,rfl⟩ := atIx.1 hi
      exact .input hit
    · obtain ⟨_,_,rfl⟩ := atIx.2 ho
      exact .output hit
  | call f k l =>
    have hc : (⟨i,f,k,l⟩ : Call) ∈ r.calls := call_iff.mpr given
    obtain ⟨lt,lt',input,_⟩ := calls _ hc
    obtain ⟨x,y,d,hx,hy,g,rfl⟩ := atIx
    obtain ⟨x',hx',left⟩ := fields k input
    obtain ⟨y',hy',right⟩ := results l (List.mem_map_of_mem hc)
    have := Option.some.inj (hx.symm.trans hx')
    subst x'
    have := Option.some.inj (hy.symm.trans hy')
    subst y'
    exact .premise lt lt' left right hit g

theorem represents {f t u} (valid : ∀ r ∈ p.rules, r.valid p = true)
    (d : Derives p f t u) :
    ∃ e, Ground p f t u e := by
  induction d using Derives.rec (motive_2 := fun r t cs _ final _ =>
    (cs.map Call.result).Nodup → Evidence p r t cs final) with
  | @apply r t env u mem shape _ out ih =>
    have valid := valid r mem
    have n := (List.nodup_append.mp (schedule valid).1).2.1
    obtain ⟨a,len,slots⟩ := fill valid shape (ih n)
    exact ⟨_,apply_spine mem valid shape len slots out⟩
  | nil => simp [Evidence]
  | @cons r t x y rest env final c child _ ps proof ih =>
    rename_i n
    intro k hk
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp n
    rcases List.mem_cons.mp hk with rfl | more
    · obtain ⟨e,ground⟩ := proof
      exact ⟨x,y,e,child,by rw [unchanged ps fresh]; simp,ground⟩
    · exact ih tail k more

-- Adequacy needs only valid clauses. Exhaustiveness enters at checked_ground.
-- Overlapping clauses may give distinct proofs or outputs for the same input.
theorem adequate {f t u} (valid : ∀ r ∈ p.rules, r.valid p = true) :
    Derives p f t u ↔ ∃ d, Ground p f t u d :=
  ⟨represents valid,fun ⟨_,g⟩ => recover valid g⟩

theorem checked_ground {s : String} (ok : accept s = true) :
    ∃ p, decode s = some p ∧ validate p = true ∧ ∀ (f : Member p) (t : Tree p.inputs),
      ∃ u d, Totality.run (rules p) (rank t + 1) (f,t) = some u ∧ Ground p f.val t u d := by
  obtain ⟨p,parsed,valid,total⟩ := checked ok
  refine ⟨p,parsed,valid,?_⟩
  intro f t
  obtain ⟨u,computed,h⟩ := total f t
  obtain ⟨d,g⟩ := represents (coverage valid).1 h
  exact ⟨u,d,computed,g⟩

#print axioms faithful
#print axioms Ground.family_unique
#print axioms Ground.unique
#print axioms adequate
#print axioms checked_ground
end No.RuleTree
