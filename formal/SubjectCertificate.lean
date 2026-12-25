import SubjectSource
import HandlerFields
import SubjectOpen

/- A certificate for the full dependent call on the source and graph.
   Opaque declarations have their usual interpretation as hypotheses.
   Instantiating the predicate at an argument always retains its tree. -/
namespace No.EventText.Subject
open Eliminators
open Explicit (Raw)
open Kernel (Grade)
open Usage (Flow run)
open IndexPositive (World address)
open IndexPositive.Subject (member Build charge value)

private theorem closed_lambdas {t : Raw} {n i}
    (hit : Ref.bound i ∈ refs 0 (closeLams n t)) : Ref.bound (i+n) ∈ refs 0 t := by
  induction n generalizing i with
  | zero => exact hit
  | succ n ih =>
    rw [show i+(n+1) = i+1+n by omega]
    exact ih ((refs_step ..).mp hit)

theorem Source.motive_closed (s : Source) : Scoped 0 s.motive := by
  intro i hit
  have inside : Scoped (s.d.params.length+1)
      (apps (.atom (predicateKey s.h)) (variables (s.d.params.length+1) 0)) :=
    Scoped.apps (by simp [Scoped,refs]) (scoped_variables (by omega))
  have := inside _ (closed_lambdas (n:=s.d.params.length+1) hit)
  omega

theorem Source.apply_motive (s : Source) (env) {args : List Raw}
    (len : args.length = s.d.params.length + 1) :
    Forward env (apps s.motive args) (apps (.atom (predicateKey s.h)) args) := by
  have beta := (CoreReduct.beta_parallel args
    (apps (.atom (predicateKey s.h)) (variables args.length 0))).2 env
  have vars := instantiate_variables args [] []
  simp only [List.nil_append,List.append_nil,List.length_nil] at vars
  rw [instantiate_apps,vars] at beta
  rw [Source.motive,←len]
  exact beta

theorem Source.method_types (s : Source) :
    s.rows.map Global.ty = s.d.family.ctors.map (methodType s.h s.d s.mode) := by
  have listed := congrArg (List.map Prod.snd) s.methodsAt
  change _ = (s.d.family.ctors.zipIdx.map fun (c,i) =>
    (methodKey s.h (s.premises.length+i),methodType s.h s.d s.mode c)).map Prod.snd at listed
  simp only [List.map_map] at listed
  change _ = s.d.family.ctors.zipIdx.map (methodType s.h s.d s.mode ∘ Prod.fst) at listed
  conv at listed => rhs; rw [← List.map_map,List.zipIdx_map_fst]
  exact listed

private theorem instantiate_tuple (xs : List Raw) (sub : List Raw) (k : Nat) :
    instantiate sub k (tuple xs) = tuple (xs.map (instantiate sub k)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      simp only [tuple,instantiate,List.map_cons]
      exact congrArg (Raw.both _) ih

theorem Source.specialize (s : Source) (env) {t}
    (ok : ArmUse s.mode s.d.params.length 0 t)
    (xs : List Raw) (x : Raw) (size : xs.length = s.d.params.length) :
    Forward env (instantiate (outer s.motive xs x) 0 t)
      (instantiate [.atom (predicateKey s.h)] (s.d.params.length+1) t) := by
  apply ok.specialize (outer:=x::xs.reverse) _ (by simp [size])
  intro k args len _
  rw [lift_fixed s.motive_closed.no_bound]
  apply s.apply_motive
  rwa [if_neg (by rcases s.dependent with h | h <;> simp [h])] at len

theorem Source.handlers_at (s : Source) (env) (xs : List Raw) (x : Raw)
    (size : xs.length = s.d.params.length) :
    Forward env (instantiate (outer s.motive xs x) 0 (handlers s.d.family s.mode))
      (tuple (s.rows.map Global.ty)) := by
  have use := handler_use s.mode s.d.checkedCase.2.2.1
  rw [s.d.indexCount] at use
  have replace := s.specialize env use xs x size
  rw [s.method_types]
  simpa only [handlers,instantiate_tuple,List.map_map,s.d.indexCount] using replace

theorem Source.result_at (s : Source) (env) :
    Forward env (resultAt (generated s.d.family s.mode) s.motive s.indices s.subject
      (bundle (s.rows.map fun g => .atom g.key)))
      (.app (apps (.atom (predicateKey s.h)) s.indices) s.subject) := by
  rw [Eliminators.result_at (s:=s.d.family) (m:=s.mode) rfl _ _ _ _
    (s.arity.trans s.d.indexCount.symm), conclusion, if_neg (by
      rcases s.dependent with h | h <;> simp [h])]
  simpa only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil] using
    s.apply_motive env (args:=s.indices ++ [s.subject]) (by simp [s.arity])

def MethodAt (s : Source) (g : Graph) (j : Nat) (f : Form) (row : Declaration) : Prop :=
  row ∈ g.declarations ∧ ∃ e, s.extra[j+1]? = some e ∧ row.name = e.name ∧
    row.symbol = e.symbol ∧ e.key = methodKey s.h (s.premises.length+j) ∧
    e.ty = methodType s.h s.d s.mode (objectKey (s.d.first+j),f.dataRaw)

variable {s : Source} {g : Graph} {W : World} {P : IndexPositive.Subject.Fiber}

-- The same specialization locates the actual declaration of any
-- one constructor's method, including its erased child references.
theorem MethodAt.specialize {j name f r} (atRow : MethodAt s g j f r)
    (slot : s.d.ctors[j]? = some (name,f)) (env)
    (xs : List Raw) (x : Raw) (size : xs.length = s.d.params.length) :
    Forward env (instantiate (outer s.motive xs x) 0
      (arm s.mode s.d.family.id s.d.params.length (objectKey (s.d.first+j),f.dataRaw)))
      r.symbol.ty := by
  obtain ⟨_,e,_,_,symbol,_,body⟩ := atRow
  rw [symbol]
  change Forward _ _ e.ty
  rw [body]
  exact s.specialize env (arm_use s.mode (s.d.constructorAt slot).2) xs x size

theorem Aligned.methodAt (h : Aligned s g) {j name f}
    (slot : s.d.ctors[j]? = some (name,f)) : ∃ row, MethodAt s g j f row := by
  obtain ⟨e,entry,key,ty⟩ := s.method_at slot
  obtain ⟨r,mem,decl,sym⟩ := h.2.2.2.2.2.2 e (List.mem_of_getElem? entry)
  exact ⟨r,mem,e,entry,decl,sym,key,ty⟩

-- A quantity-zero object still has a proof position. No intervening
-- type, motive, natural or object can make that position readable.
def Erased (q : Grade) : Prop :=
  q = .zero ∧
  (∀ (before after : Index.Grades),
    (Index.Proof.localVar ((before.map Prod.fst).count .proof)).flow
      (before ++ (.proof,q) :: after) = .blocked) ∧
  (∀ (t : Flow) r, run (Quantitative.arg q t) r = some r)

theorem erased : Erased .zero := by
  refine ⟨rfl,?_,fun _ _ => rfl⟩
  intro before after
  suffices ∀ n, Index.use .proof (before ++ (.proof,.zero)::after)
      ((before.map Prod.fst).count .proof) n = .blocked from this 0
  induction before with
  | nil => intro n; rfl
  | cons x xs ih =>
    obtain ⟨k,q⟩ := x
    intro n
    cases k <;> simp [Index.use,ih]

private theorem same_chain {α} {xs : List α} {a b : α → Flow}
    (atRow : ∀ x ∈ xs, run (a x) = run (b x)) :
    run (chain (xs.map a)) = run (chain (xs.map b)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext r
    simp only [List.map_cons,chain,run,atRow x (by simp),ih (fun y m => atRow y (by simp [m]))]

private theorem zero_at {c : Nat × Raw} {i : Nat} {a}
    (field : (telescope c.2).1[i]? = some (.zero,a))
    {r : Row} (old : r ∈ (telescope c.2).1.zipIdx) (pos : r.2 = i) : r.1.1 = .zero := by
  obtain ⟨⟨q,t⟩,j⟩ := r
  change j = i at pos
  subst j
  have entry : (telescope c.2).1[i]? = some (q,t) := by
    rw [List.getElem?_eq_getElem (by simpa using (List.mem_zipIdx old).2.1)]
    simpa using (List.mem_zipIdx old).2.2.symm
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (field.symm.trans entry))
  rfl

-- Replacing the operand by a blocked flow preserves both runs. This
-- includes every occurrence in a recursive call on that operand.
theorem erased_runs {c : Nat × Raw} {i : Nat} {a}
    (field : (telescope c.2).1[i]? = some (.zero,a))
    (m f) (flows : Nat → Flow) (algebra : Flow) :
    let blocked := fun j => if j = i then Flow.blocked else flows j
    run (redexFlow m c blocked algebra) = run (redexFlow m c flows algebra) ∧
    run (reductFlow m f c blocked algebra) = run (reductFlow m f c flows algebra) := by
  intro blocked
  let rows := (telescope c.2).1.zipIdx
  let keep := fun (fs : Nat → Flow) (r : Row) => fieldFlow fs r (splitField m f r).1
  have start : run (chain (rows.map (original blocked))) =
      run (chain (rows.map (original flows))) := by
    apply same_chain
    intro r mem
    by_cases eq : r.2 = i
    · simp [original,zero_at field mem eq,Quantitative.arg,run]
    · simp [original,blocked,eq]
  have rest : run (chain (rows.map (keep blocked))) =
      run (chain (rows.map (keep flows))) := by
    apply same_chain
    intro r mem
    by_cases eq : r.2 = i
    · have vanish : (splitField m f r).1.1 = .zero := by
        unfold splitField; split <;> first | exact zero_at field mem eq | rfl
      simp [keep,fieldFlow,vanish,Quantitative.arg,run]
    · simp [keep,fieldFlow,blocked,eq]
  have calls : run (chain ((children m f c).map (callFlow blocked algebra))) =
      run (chain ((children m f c).map (callFlow flows algebra))) := by
    apply same_chain
    intro child member
    by_cases eq : child.level = i
    · obtain ⟨_,row,entry⟩ := List.mem_filterMap.mp member
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
      unfold splitField at entry
      split at entry <;> try contradiction
      cases entry
      simp [callFlow,zero_at field mem eq,Quantitative.arg,run]
    · simp [callFlow,blocked,eq]
  constructor
  · funext r
    simp only [redexFlow,run,show (telescope c.2).1.zipIdx = rows from rfl,start]
  · change run (.seq algebra (.seq (chain (rows.map (keep blocked))) _)) =
      run (.seq algebra (.seq (chain (rows.map (keep flows))) _))
    funext r
    simp only [run,rest,calls]

-- Both direct and computed predicates use these same generated grades.
def ArmGrades (d : DataBlock) (mode : Rule) (c : Nat × Raw) (ty : Raw) :=
  (telescope ty).1.map Prod.fst =
    (telescope (arm mode d.family.id d.params.length c)).1.map Prod.fst

-- An erased recursive field occupies two erased positions in the
-- actual induction method. The second remains a real recursive call.
theorem ArmGrades.zero_child {d : DataBlock} {j : Nat} {name} {f : Form} {ty} {i : Nat} {a is}
    (agree : ArmGrades d .induction (objectKey (d.first+j),f.dataRaw) ty)
    (slot : d.ctors[j]? = some (name,f))
    (field : (telescope f.dataRaw).1[i]? = some (.zero,a))
    (head : direct d.family.id a = some is) :
    let c := (objectKey (d.first+j),f.dataRaw)
    let child := (⟨i,.zero,is⟩ : Child)
    let grades := (telescope ty).1.map Prod.fst
    ∃ k, (children .induction d.family.id c)[k]? = some child ∧
      grades[i]? = some .zero ∧
      grades[(telescope f.dataRaw).1.length+k]? = some child.grade ∧
      Erased child.grade ∧
      (∀ flows handlers r, run (callFlow flows handlers child) r = some r) ∧
      ∀ xs : List Raw, xs.length = (telescope f.dataRaw).1.length →
        ∀ op p h, ∃ x, xs[i]? = some x ∧
          (arguments .induction d.family.id op c p h xs)[xs.length+k]? =
            some (apps (.atom op) ([p] ++ childArgs xs child ++ [x,h])) := by
  intro c child grades
  let bs := (telescope f.dataRaw).1
  let rows := bs.zipIdx.map (splitField .induction d.family.id)
  have inside := (List.getElem?_eq_some_iff.mp field).choose
  have located : rows[i]? = some ((.zero,a),some child) := by
    simp [rows,bs,List.getElem?_map,List.getElem?_zipIdx,field,splitField,head,child]
  have mem : child ∈ children .induction d.family.id c :=
    List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? located,rfl⟩
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
  have trace := (branch_target (c:=c) (d.constructorAt slot).2 .induction).1
  have roles : grades = (rows.map Prod.fst).map Prod.fst ++
      (((children .induction d.family.id c).zipIdx.map fun (ch,k) =>
        hypothesis d.params.length bs.length ch k).map Prod.fst) := by
    unfold grades
    rw [agree,trace,List.map_append]
    rfl
  refine ⟨k,hit,?_,?_,erased,fun _ _ _ => rfl,?_⟩
  · rw [roles,List.getElem?_append_left (by simpa [rows,bs] using inside)]
    simp only [List.getElem?_map,located]
    rfl
  · rw [roles,List.getElem?_append_right (by simp [rows,bs])]
    simp only [List.length_map,rows,bs,List.length_zipIdx,Nat.add_sub_cancel_left,
      List.getElem?_map,List.getElem?_zipIdx,hit]
    rfl
  · intro xs arity op p h
    obtain ⟨x,found⟩ := child_bound arity mem
    refine ⟨x,found,?_⟩
    unfold arguments
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,hit]
    simp [recurse,childArgs,funext (serial_parallel (xs.take child.level).reverse),found]

#print axioms erased
#print axioms erased_runs
#print axioms ArmGrades.zero_child

-- A predicate symbol cannot expose new products at the tail.
theorem predicate_products (t : Raw) (key d : Nat) :
    (telescope (instantiate [.atom key] d t)).1.map Prod.fst = (telescope t).1.map Prod.fst ∧
    (telescope (instantiate [.atom key] d t)).2 =
      instantiate [.atom key] (d + (telescope t).1.length) (telescope t).2 := by
  induction t generalizing d with
  | pi q a b _ ih =>
    simp only [instantiate,telescope,List.length_cons]
    constructor
    · exact congrArg (List.cons q) (ih _).1
    rw [(ih (d+1)).2,show d+1+(telescope b).1.length = d+((telescope b).1.length+1) by omega]
  | var i =>
    by_cases lt : i < d
    · simp [instantiate,telescope,lt]
    · cases e : i-d <;> simp [instantiate,Eliminators.read,telescope,lt,e,lift]
  | _ => exact ⟨rfl,rfl⟩

theorem MethodAt.grades {j f row} (h : MethodAt s g j f row) :
    ArmGrades s.d s.mode (objectKey (s.d.first+j),f.dataRaw) row.symbol.ty := by
  obtain ⟨_,e,_,_,symbol,_,ty⟩ := h
  rw [symbol]
  change ArmGrades _ _ _ e.ty
  rw [ty]
  exact (predicate_products ..).1

#print axioms MethodAt.grades

-- Each assumption refers to the actual declaration at that ordinal.
def Premises (s : Source) (g : Graph) (W : World) (P : IndexPositive.Subject.Fiber) :=
  ∀ j name f a row, s.d.ctors[j]? = some (name,f) → IndexEvents.readTy [] f = some a →
    MethodAt s g j f row → ∀ ρ δ μ, IndexPositive.Subject.Method s.d W s.mode P j a ρ δ μ

theorem Aligned.methods (h : Aligned s g) :
    Premises s g W P ↔ IndexPositive.Subject.Methods s.d W s.mode P := by
  refine ⟨?_,fun methods j name f a _ slot ty _ => methods j name f a slot ty⟩
  intro use j name f a slot ty
  obtain ⟨r,row⟩ := h.methodAt slot
  exact use j name f a r slot ty row

-- A universally quantified subject, a constructor with the declared
-- fields as parameters, or a fully observed closed constructor tree.
-- The middle judgment evaluates the actual raw index expression in
-- the same fields used for the motive and all child premises.
inductive Denotes (d : DataBlock) (W : World) (P : IndexPositive.Subject.Fiber) :
    Telescope → List Raw → Raw → Prop where
  | arbitrary : (∀ i v, member d W i v → P i v) →
      Denotes d W P (d.family.erased ++ [(.one,d.family.subject)])
        (variables d.params.length 1) (.var 0)
  | constructor {j name f a scope indices} :
      d.ctors[j]? = some (name,f) → IndexEvents.readTy [] f = some a →
      telescope f.dataRaw = (scope,apps (.atom d.family.id) indices) →
      (∀ i ρ δ μ fs, Build d.family.id W (member d W) i ρ δ μ a fs →
        fs.map charge = scope.map Prod.fst ∧ ∃ ns,
          indices.mapM (value fs.reverse) = some ns ∧ i = address ns ∧
          member d W i (.node d.family.id (d.first+j) fs) ∧
          P i (.node d.family.id (d.first+j) fs)) →
      Denotes d W P scope indices (apps (.atom (objectKey (d.first+j))) (variables scope.length 0))
  | closed {indices t ns v} :
      IndexPositive.Subject.read d t = some (ns,v) →
      indices.mapM IndexPositive.Subject.natural = some ns →
      IndexPositive.Subject.Concrete d t ns v →
      member d W (address ns) v → P (address ns) v → Denotes d W P [] indices t

theorem Goal.meaning {d : DataBlock} {mode out scope indices subject}
    (goal : Goal d scope indices subject)
    (readable : ∀ {j : Nat} {name : String} {f : Form}, d.ctors[j]? = some (name,f) →
      ∃ a, IndexEvents.readTy [] f = some a)
    (projection : d.projected mode = some out)
    (methods : IndexPositive.Subject.Methods d W mode P) :
    Denotes d W P scope indices subject := by
  rcases goal with ⟨rfl,rfl,rfl⟩ | ⟨_,c,mem,shape,rfl⟩ | ⟨rfl,ns,hit,idx⟩
  · exact .arbitrary methods.eliminate
  · obtain ⟨j,atSlot⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨name,f,slot,rfl⟩ := actual_slot atSlot
    obtain ⟨a,ty⟩ := readable slot
    refine .constructor slot ty shape ?_
    intro i ρ δ μ fs built
    obtain ⟨grades,ns,eval,atIndex⟩ := built.open_address projection slot ty shape
    have live : member d W i (.node d.family.id (d.first+j) fs) :=
      IndexPositive.Subject.member_iff.mpr ⟨j,name,f,a,ρ,δ,μ,fs,slot,ty,rfl,built⟩
    exact ⟨grades,ns,eval,atIndex,live,methods.eliminate i _ live⟩
  · obtain ⟨⟨_,v⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    have live := IndexPositive.Subject.read_member ok W
    exact .closed ok idx (IndexPositive.Subject.read_concrete ok) live (methods.eliminate _ _ live)

-- The equation at each earlier declaration includes both the type
-- address and product visibility. The final graph roots must be the
-- generated application and its exact result at the same subject.
structure Certificate (s : Source) (g : Graph) : Prop where
  aligned : Aligned s g
  operator : ∃ row ∈ g.declarations, row.name = s.d.operatorName s.mode ∧
    row.symbol.head = .atom (operatorKey s.h s.ledger s.d s.mode) ∧
    row.symbol.ty = generated s.d.family s.mode ∧
    ∃ n b, s.d.projected s.mode = some (.allMotive false n b) ∧
      row.symbol.binders = "pi" :: (List.replicate n "pi" ++ "arrow" :: visibility b)
  arms : ∀ j name f, s.d.ctors[j]? = some (name,f) →
    ∃ a row, IndexEvents.readTy [] f = some a ∧ MethodAt s g j f row
  methods : ∀ env, Forward env (instantiate (outer s.motive s.indices s.subject) 0
    (handlers s.d.family s.mode)) (tuple (s.rows.map Global.ty))
  result : ∀ env, Forward env (resultAt (generated s.d.family s.mode) s.motive s.indices s.subject
    (bundle (s.rows.map fun g => .atom g.key)))
    (.app (apps (.atom (predicateKey s.h)) s.indices) s.subject)
  meaning : ∀ seed P, let W := IndexPositive.model seed s.h.data
                      Premises s g W P → Denotes s.d W P s.scope s.indices s.subject
  erase : ∀ seed (R : IndexPositive.Fiber), let W := IndexPositive.model seed s.h.data
              Premises s g W (fun i _ => R i) ↔ IndexPositive.Sub (W s.d.family.id) R

theorem Aligned.certificate {dag} (h : Aligned s g)
    (graph : read s.h s.ledger dag = some g) : Certificate s g := by
  obtain ⟨r,inGraph,name,symbol⟩ := h.operator graph
  obtain ⟨head,ty,n,b,projection,tags⟩ := generated_exact symbol
  refine ⟨h,
    ⟨r,inGraph,name,head,ty,n,b,projection,tags⟩,?_,(fun env => s.handlers_at env _ _ s.arity),
    s.result_at,?_,?_⟩
  · intro j c f slot
    obtain ⟨a,ready⟩ := s.readable slot
    obtain ⟨row,present⟩ := h.methodAt slot
    exact ⟨a,row,ready,present⟩
  · exact fun _ _ prem => s.goal_ok.meaning s.readable projection (h.methods.mp prem)
  · intro seed R
    exact h.methods.trans (IndexPositive.Subject.address_methods
      (IndexPositive.realizes s.h.history seed) s.declared)

theorem certified {text dag mode} (ok : accept text dag mode) :
    ∃ s g, source text mode = some s ∧ read s.h s.ledger dag = some g ∧ s.mode = mode ∧
      Checked s.h s.ledger dag g ∧ Roots s.h s.ledger dag g ∧ Certificate s g := by
  obtain ⟨s,g,src,graph,eq,h⟩ := accepted ok
  exact ⟨s,g,src,graph,eq,checked graph,read_roots graph,h.certificate graph⟩

#print axioms Source.handlers_at
#print axioms MethodAt.specialize
#print axioms Source.result_at
#print axioms Aligned.methods
#print axioms Goal.meaning
#print axioms certified
end No.EventText.Subject
