import OperandAction

/- Actual LF arguments can contain open terms as well as numerals.
   The checker may already have reduced a beta redex or arithmetic
   subtree while comparing the declared domains. Preserve those
   reductions without assuming that the new types are in normal form. -/
namespace No.EventText.Subject.Replay
open Eliminators Usage Footprint
open Quantitative Substitution
open Explicit (Raw)
open Kernel (Grade)

private theorem raise (env : List Raw) (n d : Nat) (t : Raw) (k : Nat) :
    instantiate env (d+k+n) (lift n k t) = lift n k (instantiate env (d+k) t) := by
  induction t generalizing k with
  | var i =>
    by_cases low : i < k
    · simp [instantiate,lift,low,show i < d+k by omega,show i < d+k+n by omega]
    by_cases bound : i < d+k
    · simp [instantiate,lift,low,bound]
    · simp only [instantiate,lift,low,bound,Nat.add_lt_add_iff_right,if_false,
        Nat.add_sub_add_right]
      simpa using (lift_comp (Eliminators.read env (i-(d+k))) n (d+k) 0 k (by omega)).symm
  | _ => simp_all [instantiate,lift,show ∀ j, d+j+n+1 = d+(j+1)+n by omega,
      show ∀ j,d+j+1 = d+(j+1) by omega]

private theorem drop_one (y z : Raw) (d k : Nat) :
    instantiate [y] k (lift (d+1+k) 0 z) = lift (d+k) 0 z := by
  have drop := cancel_lift [y] [] k (lift (d+k) 0 z)
  have eq : lift 1 k (lift (d+k) 0 z) = lift (d+1+k) 0 z := by
    simpa only [Nat.zero_add,show d+k+1=d+1+k by omega] using lift_comp z 1 (d+k) 0 k (by omega)
  have empty (t : Raw) (i : Nat) : instantiate [] i t = t := by
    induction i generalizing t with
    | zero => exact (serial_parallel [] t).symm
    | succ i ih => exact Raw.lam.inj (by rw [←instantiate,ih])
  simpa only [List.length_singleton,List.append_nil,eq,empty] using drop

theorem substitute_beta (env : List Raw) (x b : Raw) (d k : Nat) :
    instantiate env (d+k) (instantiate [x] k b) =
      instantiate [instantiate env d x] k (instantiate env (d+1+k) b) := by
  induction b generalizing k with
  | var i =>
    by_cases low : i < k
    · simp [instantiate,low,show i < d+k by omega,show i < d+1+k by omega]
    by_cases atSlot : i = k
    · subst i
      simp only [instantiate,Nat.lt_irrefl,if_false,Nat.sub_self,
        show k < d+1+k by omega,if_true,Eliminators.read,List.getElem?_cons_zero,Option.getD_some]
      simpa using raise env k d x 0
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+k+1 := ⟨i-k-1,by omega⟩
      have base (t) : instantiate [t] k (.var (j+k+1)) = .var (j+k) := by
        simp [instantiate,low,show j+k+1-k=j+1 by omega,Eliminators.read,lift]
      rw [base,instantiate,instantiate]
      by_cases active : j < d
      · rw [if_pos (by omega),if_pos (by omega),base]
      · rw [if_neg (by omega),if_neg (by omega),
          show j+k+1-(d+1+k)=j+k-(d+k) by omega,drop_one]
  | _ => simp_all [instantiate,show ∀ n j : Nat, n+j+1 = n+(j+1) by omega]

-- Zero fuel never opens a declaration. Otherwise a transparent
-- global must be closed, even when its value has another global head.
private def AliasScope (p : Prefix) (n : Nat) :=
  n = 0 ∨ ∀ i body, p.body i = some body → Scoped 0 body

private theorem exposed_closed {p : Prefix} {n : Nat} (safe : AliasScope p n)
    {t : Raw} (start : Scoped 0 t) : Scoped 0 (expose p n t) := by
  induction n generalizing t with
  | zero => exact start
  | succ n ih =>
    obtain h|closed := safe
    · contradiction
    rw [expose]
    split
    · split
      · rename_i b body
        apply ih (.inr closed)
        apply Scoped.apps (closed _ _ body)
        intro x mem i free
        apply start
        rw [←spine_eq t,refs_apps]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,mem,free⟩)
      · exact start
    · exact start

theorem exposed_atom {p : Prefix} {stop : Nat} (ok : Ordered p stop) (fuel i : Nat) :
    Scoped 0 (aliases p fuel (.atom i)) :=
  exposed_closed (n:=fuel) (.inr fun _ _ body => (ok.definition body).2.2) (by simp)

private theorem alias_inst {p : Prefix} {n : Nat} (safe : AliasScope p n)
    (env : List Raw) (d : Nat) (t : Raw) :
    Forward p (instantiate env d t) (instantiate env d (aliases p n t)) := by
  induction t generalizing d with
  | atom i =>
    have closed := exposed_closed safe (t := .atom i) (by simp)
    rw [aliases,(closed.mono (Nat.zero_le d)).instantiate_fixed]
    exact exposed p n _
  | app f x ih ik =>
    rw [instantiate,aliases]
    apply Forward.trans (.app (ih d) (ik d))
    cases aliases p n f with
    | lam b =>
      rw [contract,show instantiate env d (instantiate [_] 0 _) = _ from
        substitute_beta env (aliases p n x) b d 0]
      exact .beta
    | _ => exact .refl
  | pi _ _ _ l r => exact .pi (l d) (r (d+1))
  | both _ _ l r => exact .both (l d) (r d)
  | neg _ ih => exact .neg (ih d)
  | _ => exact .refl

private theorem arithmetic_inst (p : Prefix) (env : List Raw) (x : Index.Ix) :
    Forward p (instantiate env 0 (indexRaw x)) (instantiate env 0 (indexRaw x.normal)) := by
  induction x with
  | var | lit => exact .refl
  | add x y l r | mul x y l r =>
    apply Forward.trans (.app (.app .refl l) r)
    rw [Index.Ix.normal]
    cases x.normal <;> cases y.normal <;>
      first | exact .refl | exact .add | exact .mul

private theorem stable_key (σ : Eliminators.Signature) (safe : AliasScope σ.env σ.fuel)
    (env : List Raw) (t : Raw) :
    Forward σ.env (instantiate env 0 t) (instantiate env 0 (typeKey σ t)) := by
  have each (x : Raw) : Forward σ.env (instantiate env 0 x) (instantiate env 0 (indexKey x)) := by
    cases found : parseIndex x with
    | none => simp [indexKey,found,Forward.refl]
    | some i => rw [parseIndex_iff.mp found,indexKey_raw]; exact arithmetic_inst ..
  apply Forward.trans (alias_inst safe env 0 t)
  simp only [typeKey]
  generalize aliases σ.env σ.fuel t = a
  have forward (h : Raw) (xs : List Raw) :
      Forward σ.env (instantiate env 0 (apps h xs))
        (instantiate env 0 (apps h (xs.map indexKey))) := by
    suffices ∀ f g, Forward σ.env (instantiate env 0 f) (instantiate env 0 g) →
        Forward σ.env (instantiate env 0 (apps f xs)) (instantiate env 0 (apps g (xs.map indexKey)))
        from this h h .refl
    induction xs with
    | nil => exact fun _ _ same => same
    | cons x xs ih => exact fun f g same => ih (.app f x) (.app g (indexKey x)) (.app same (each x))
  have law := forward (spine a).1 (spine a).2
  rw [spine_eq] at law
  exact law

-- Inspect only the original applicative body and the declarations
-- it uses. In particular, no substituted result is sent to the checker.
def applicable (globals : Nat → Option Raw) : Raw → Bool
  | .var _ | .num _ | .nat | .add | .mul => true
  | .atom k => (globals k).any fun a => (refs 0 a).all fun
      | .global _ => true
      | .bound _ => false
  | .app f x => applicable globals f && applicable globals x
  | _ => false

variable {σ : Eliminators.Signature} {bs : Telescope} {xs : List Raw}
  {us : List (Grade × Flow)} {t a : Raw} {u : Flow} {m : Action}

private theorem node (ok : applicable σ.globals t) : ∀ b, t ≠ .lam b := by
  rintro b rfl
  contradiction

theorem Supplied.grades (given : Supplied σ [] bs xs us) : us.map Prod.fst = bs.map Prod.fst := by
  rw [given.charge_eq,charges,List.map_map]
  change bs.zipIdx.map (Prod.fst ∘ Prod.fst) = _
  rw [←List.map_map,List.zipIdx_map_fst]

private theorem supply_lookup (given : Supplied σ [] bs xs us)
    (action : MapsUses m us.reverse) {i : Nat} {q a}
    (atSlot : bs.reverse[i]? = some (q,a)) :
    ∃ v, Has σ (instantiate xs.reverse 0 (.var i))
      (instantiate xs.reverse 0 (lift (i+1) 0 a)) v ∧
      Moves m (lookup (bs.reverse.map Prod.fst) i) v := by
  have hi : i < bs.length := by simpa using (List.getElem?_eq_some_iff.mp atSlot).choose
  let j := bs.length-1-i
  have hj : j < bs.length := by unfold j; omega
  have reverse {α : Type} {l : List α} (len : l.length = bs.length) :
      l.reverse[i]? = l[j]? := by
    rw [List.getElem?_eq_getElem (by simpa [len] using hi),List.getElem_reverse]
    simp [j,len]
  rw [reverse rfl] at atSlot
  have field : j < xs.length := by rwa [given.arity]
  obtain ⟨v,loc,term⟩ := given.field j q a _ atSlot (List.getElem?_eq_getElem field)
  have arity : (xs.drop j).reverse.length = i+1 := by
    simp only [List.length_reverse,List.length_drop,given.arity,j]; omega
  have tail : xs.reverse = (xs.drop j).reverse ++ (xs.take j).reverse := by
    rw [←List.reverse_append,List.take_append_drop]
  refine ⟨v,?_,?_⟩
  · have atVar : instantiate xs.reverse 0 (.var i) = xs[j] := by
      simp [instantiate,Eliminators.read,reverse given.arity,field]
    rw [atVar,tail,←arity,cancel_lift]
    simpa using term
  · have hit := action i q v ((reverse given.count).trans loc)
    simpa only [List.map_reverse,given.grades] using hit

private theorem transport_fit {source : Eliminators.Signature} (same : source.env = σ.env)
    (safe : AliasScope source.env source.fuel) {b : Raw} (eq : typeKey source b = typeKey source a)
    {env v} (typed : Has σ t (instantiate env 0 b) v) :
    Has σ t (instantiate env 0 a) v := by
  refine .convert typed ?_
  rw [←same]
  exact ⟨_,stable_key source safe env _,by rw [eq]; exact stable_key source safe env _⟩

-- A lexical global remains at the head after substitution. Keep
-- its original declaration and the checked spine at the new operands.
-- A head supplied by a variable gives no declaration-order guarantee.
def HeadAt (σ : Eliminators.Signature) (source value ty : Raw) (u : Flow) :=
  ∀ k, (spine source).1 = .atom k →
    (spine value).1 = .atom k ∧ ∃ decl uses, σ.globals k = some decl ∧
      Operands σ decl (spine value).2 ty uses ∧ u = charge .skip uses

private theorem snoc {decl args uses x q a b v}
    (typed : Operands σ decl args (.pi q a b) uses) (term : Has σ x a v) :
    Operands σ decl (args ++ [x]) (instantiate [x] 0 b) (uses ++ [(q,v)]) := by
  generalize eq : Raw.pi q a b = ty at typed
  induction typed with
  | done => cases eq; exact .arg term .done
  | arg t _ ih => exact .arg t (ih eq)

private theorem HeadAt.apply {f g y x q a b v}
    (head : HeadAt σ f g (.pi q a b) u) (term : Has σ x a v) :
    HeadAt σ (.app f y) (.app g x) (instantiate [x] 0 b) (.seq u (arg q v)) := by
  intro k atHead
  obtain ⟨same,decl,uses,entry,typed,rfl⟩ := head k atHead
  exact ⟨same,decl,_,entry,snoc typed term,by simp [charge]⟩

-- Carry the final conversion separately. It applies equally to a
-- later result at the synthesized type and preserves its own usage.
def Continuation (σ : Eliminators.Signature) (source value goal : Raw) (u : Flow) :=
  ∃ ty, Has σ value ty u ∧ HeadAt σ source value ty u ∧
    ∀ {x v}, Has σ x ty v → Has σ x goal v

theorem Continuation.typed {source goal}
    (h : Continuation σ source t goal u) : Has σ t goal u := by
  obtain ⟨_,actual,_,cast⟩ := h
  exact cast actual

theorem Continuation.convert {source goal}
    (h : Continuation σ source t a u) (next : ∀ {x v}, Has σ x a v → Has σ x goal v) :
    Continuation σ source t goal u := by
  obtain ⟨ty,actual,head,cast⟩ := h
  exact ⟨ty,actual,head,fun term => next (cast term)⟩

-- The two existing readers differ on application. The raw signature
-- delays substitution in a spine, the method reader advances the type
-- at each field. Use the same induction after exposing that field.
private def Read (s : Eliminators.Signature) (t a : Raw) (u : Flow) : Prop :=
  infer s t = some (a,u) ∨ (s.infer t).map (fun e => (e.ty,e.flow)) = some (a,u)

private theorem raw_key (ready : applicable σ.globals t)
    (ok : σ.check a t = some u) :
    ∃ ty, Read σ t ty u ∧ typeKey σ ty = typeKey σ a := by
  rw [Signature.check.eq_2 _ _ _ _ (node ready)] at ok
  obtain ⟨e,read,fit⟩ := Option.bind_eq_some_iff.mp ok
  simp [Signature.fit,Signature.agrees] at fit
  obtain ⟨same,rfl⟩ := fit
  exact ⟨_,.inr (by rw [read]; rfl), by simp [typeKey,same]⟩

private theorem read_app {f x : Raw} (ready : applicable σ.globals x)
    (read : Read σ (.app f x) a u) :
    ∃ q dom cod v w ty, Read σ f (.pi q dom cod) v ∧ Read σ x ty w ∧
      typeKey σ ty = typeKey σ dom ∧ a = instantiate [x] 0 cod ∧
      u = .seq v (arg q w) := by
  rcases read with hit|hit
  · obtain ⟨q,dom,cod,v,w,head,operand,rfl,rfl,_⟩ := application_read hit
    rcases operand with checked|intro
    · obtain ⟨ty,h,e⟩ := check_key checked
      exact ⟨_,_,_,_,_,_,.inl head,.inl h,e,rfl,rfl⟩
    · cases x <;> contradiction
  obtain ⟨e,step,eq⟩ := Option.map_eq_some_iff.mp hit
  rw [Signature.infer] at step
  obtain ⟨⟨ty,args,v⟩,fn,next⟩ := Option.bind_eq_some_iff.mp step
  cases ty <;> simp [Signature.push,Option.bind_eq_some_iff] at next
  rename_i q dom cod
  obtain ⟨w,operand,rfl⟩ := next
  obtain ⟨ty,h,same⟩ := raw_key ready operand
  cases eq
  exact ⟨q,instantiate args 0 dom,instantiate args 1 cod,v,w,ty,
    .inr (by rw [fn]; rfl),h,same,(instantiate_prepend args x cod).symm,rfl⟩

private theorem moved {context : Telescope} {env : List Raw}
    (localAt : ∀ i q b, context[i]? = some (q,b) →
      ∃ v, Has σ (instantiate env 0 (.var i)) (instantiate env 0 (lift (i+1) 0 b)) v ∧
        Moves m (lookup (context.map Prod.fst) i) v)
    (safe : AliasScope σ.env σ.fuel) (ready : applicable σ.globals t)
    (hit : Read {σ with locals := context} t a u) :
    ∃ v, Has σ (instantiate env 0 t) (instantiate env 0 a) v ∧
      Moves m u v ∧ HeadAt σ t (instantiate env 0 t) (instantiate env 0 a) v := by
  induction t generalizing a u with
  | var i =>
    cases found : context[i]? with
    | none => simp [Read,infer,synth,Signature.infer,found] at hit
    | some pair =>
      obtain ⟨q,dom⟩ := pair
      simp [Read,infer,synth,Signature.infer,Spine.ty,←serial_parallel [],serial,found] at hit
      obtain ⟨rfl,rfl⟩ := hit
      obtain ⟨v,typed,use⟩ := localAt i q dom found
      exact ⟨v,typed,use,by simp [HeadAt,spine]⟩
  | atom k =>
    cases found : σ.globals k with
    | none => simp [Read,infer,synth,Signature.infer,found] at hit
    | some ty =>
      simp [Read,infer,synth,Signature.infer,Spine.ty,←serial_parallel [],serial,found] at hit
      obtain ⟨rfl,rfl⟩ := hit
      simp only [applicable,found,Option.any_some,List.all_eq_true] at ready
      have closed : Scoped 0 ty := fun i mem => by have := ready (.bound i) mem; contradiction
      rw [closed.instantiate_fixed]
      refine ⟨_,of_global _ found,Moves.skip _,?_⟩
      intro r eq
      cases Raw.atom.inj eq
      exact ⟨rfl,_,[],found,.done,rfl⟩
  | num n | nat | add | mul =>
    simp [Read,infer,synth,Signature.infer,Spine.ty,←serial_parallel [],serial] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨.skip,synthesized (plain _) (by
      simp [synth,Signature.infer,Spine.ty,instantiate]),Moves.skip _,by simp [HeadAt,spine]⟩
  | app f x l r =>
    obtain ⟨fn,val⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨q,dom,cod,_,_,_,head,read,eq,rfl,rfl⟩ := read_app (σ := {σ with locals := context}) val hit
    obtain ⟨_,typed,movedF,route⟩ := l fn head
    obtain ⟨_,term,movedX,_⟩ := r val read
    have actual := transport_fit (σ:=σ) rfl safe eq term
    rw [instantiate,show instantiate env 0 (instantiate [x] 0 cod) = _
      from substitute_beta env x cod 0 0]
    exact ⟨_,.app typed actual,movedF.seq (movedX.arg q),route.apply actual⟩
  | _ => contradiction

-- In an open caller only the newest lexical binder is replaced.
-- Older variables retain their original types and packed usage slots.
private theorem replace_lookup {q : Grade} {x v z}
    (typed : Has σ x a v) (used : Uses (arg q v) z) (i r b)
    (slot : ((q,a)::σ.locals)[i]? = some (r,b)) :
    ∃ w, Has σ (instantiate [x] 0 (.var i)) (instantiate [x] 0 (lift (i+1) 0 b)) w ∧
      Moves (replace z q) (lookup (((q,a)::σ.locals).map Prod.fst) i) w := by
  cases i with
  | zero =>
    cases slot
    rw [instantiate_lift]
    exact ⟨v,by simpa [instantiate,Eliminators.read] using typed,replace_head used⟩
  | succ i =>
    change σ.locals[i]? = some (r,b) at slot
    have old : Has σ (.var i) (lift (i+1) 0 b) (lookup (σ.locals.map Prod.fst) i) := by
      apply Has.spine
      simp [Signature.check,Signature.infer,slot,Signature.fit,Spine.ty,←serial_parallel [],
        serial,Signature.agrees]
    have keep : instantiate [x] 0 (.var (i+1)) = .var i := by
      simp [instantiate,Eliminators.read]
    rw [keep,show instantiate [x] 0 (lift (i+1+1) 0 b) = _ from drop_one x b (i+1) 0]
    exact ⟨_,old,replace_tail ..⟩

-- The map is checked under its exposed product. The result returns
-- to the original (possibly dependent) codomain without a second check.
theorem open_beta {q : Grade} {b x v} {r o : Env}
    (closed : ∀ i body, σ.env.body i = some body → Scoped 0 body)
    (ready : applicable σ.globals t)
    (fn : σ.check (.pi q a b) (.lam t) = some u)
    (input : σ.check a x = some v)
    (paid : run (.seq u (arg q v)) r = some o) :
    ∃ w, Has σ (instantiate [x] 0 t) (instantiate [x] 0 b) w ∧
      run w = run (.seq u (arg q v)) := by
  obtain ⟨_,_,_,flow,product,body,rfl⟩ := Signature.lambda fn
  rw [aliases] at product
  cases product
  have supplied : Has σ x (aliases σ.env σ.fuel a) v :=
    .convert (.spine input) ⟨_,aliases_forward ..,.refl⟩
  obtain ⟨_,used,_⟩ := extract paid
  obtain ⟨_,value,finish⟩ := redex used
  have safe : AliasScope σ.env σ.fuel := .inr closed
  obtain ⟨ty,read,agree⟩ := raw_key (σ:={σ with locals := (q,aliases σ.env σ.fuel a)::σ.locals})
    ready body
  obtain ⟨w,term,moves,_⟩ := moved (replace_lookup supplied value) safe ready read
  have atBody := transport_fit (σ:=σ) rfl safe agree term
  exact ⟨w,.convert atBody ⟨_,.refl,alias_inst safe [x] 0 b⟩,(finish moves).run_eq used⟩

#print axioms open_beta

-- The declaration and supplied terms are checked independently.
-- A successful application budget bounds each substituted subflow.
theorem Supplied.resume {r o : Env} (given : Supplied σ [] bs xs us)
    (fuel : σ.fuel = 0) (ready : applicable σ.globals t)
    (typed : check {σ with locals := bs.reverse} a t = some u)
    (covered : run u (List.replicate (slots bs) true) = some (List.replicate (slots bs) false))
    (paid : run (charge .skip us) r = some o) :
    ∃ v, Continuation σ t (instantiate xs.reverse 0 t) (instantiate xs.reverse 0 a) v ∧
      run v = run (charge .skip us) := by
  obtain ⟨z,used,_⟩ := extract paid
  obtain ⟨m,action,total⟩ := operand_action used
  rw [given.grades] at total
  obtain ⟨ty,hit,same⟩ := check_key typed
  obtain ⟨v,term,moves,route⟩ :=
    moved (fun _ _ _ h => supply_lookup given action h) (.inl fuel) ready (.inl hit)
  have exact := moves ((exhausts _ _).mp covered) (by rw [slots,total]; exact used.bit)
  rw [slots,total] at exact
  exact ⟨v,⟨_,term,route,fun h => transport_fit rfl (.inl fuel) same h⟩,exact.run_eq used⟩

-- Simultaneous beta at any checked actuals. The declaration can
-- depend on erased indices as well as the live object arguments.
theorem method_continuation {r o : Env} {flow : Flow}
    (given : Supplied σ [] bs xs us)
    (fuel : σ.fuel = 0) (ready : applicable σ.globals t)
    (typed : under {} {σ with locals := []} (products bs a)
      (closeLams bs.length t) = some flow)
    (closed : run flow [] = some []) (paid : run (charge .skip us) r = some o) :
    Has {σ with locals := []} (closeLams bs.length t) (products bs a) flow ∧
    ∃ v, Continuation σ t (instantiate xs.reverse 0 t) (instantiate xs.reverse 0 a) v ∧
      run v = run (charge .skip us) := by
  obtain ⟨⟨_,_⟩,entered,rfl⟩ := Option.map_eq_some_iff.mp typed
  obtain ⟨rfl,whole,u,wrapEq,checked⟩ := enteredAt (plain _) (.inl (node ready)) entered
  rw [wrapEq] at closed
  simp only [List.append_nil] at checked
  exact ⟨whole,given.resume fuel ready checked (by simpa using unbind closed) paid⟩

theorem Supplied.substitute {r o : Env} (given : Supplied σ [] bs xs us)
    (fuel : σ.fuel = 0) (ready : applicable σ.globals t)
    (typed : check {σ with locals := bs.reverse} a t = some u)
    (covered : run u (List.replicate (slots bs) true) = some (List.replicate (slots bs) false))
    (paid : run (charge .skip us) r = some o) :
    ∃ v, Has σ (instantiate xs.reverse 0 t) (instantiate xs.reverse 0 a) v ∧
      run v = run (charge .skip us) := by
  obtain ⟨v,continued,same⟩ := given.resume fuel ready typed covered paid
  exact ⟨v,continued.typed,same⟩

theorem method_beta {r o : Env} {flow : Flow}
    (given : Supplied σ [] bs xs us)
    (fuel : σ.fuel = 0) (ready : applicable σ.globals t)
    (typed : under {} {σ with locals := []} (products bs a)
      (closeLams bs.length t) = some flow)
    (closed : run flow [] = some []) (paid : run (charge .skip us) r = some o) :
    Has {σ with locals := []} (closeLams bs.length t) (products bs a) flow ∧
    ∃ v, Has σ (instantiate xs.reverse 0 t) (instantiate xs.reverse 0 a) v ∧
      run v = run (charge .skip us) := by
  obtain ⟨head,v,continued,same⟩ := method_continuation given fuel ready typed closed paid
  exact ⟨head,v,continued.typed,same⟩

-- Open a saturated global that was already present in the declaration.
-- Substitution may introduce other redexes through variables, but those
-- do not have the descending declaration order used by this rule.
theorem Continuation.resume {source value goal decl body flow k} {r o : Env}
    (current : Continuation σ source value goal u)
    (head : (spine source).1 = .atom k) (global : σ.globals k = some decl)
    (arity : (spine value).2.length = (telescope decl).1.length)
    (fuel : σ.fuel = 0) (ready : applicable σ.globals body)
    (typed : under {} {σ with locals := []} decl
      (closeLams (spine value).2.length body) = some flow)
    (closed : run flow [] = some []) (paid : run u r = some o) :
    (spine value).1 = .atom k ∧
    Has {σ with locals := []} (closeLams (spine value).2.length body) decl flow ∧
    ∃ v, Continuation σ body (instantiate (spine value).2.reverse 0 body) goal v ∧
      run v = run u := by
  obtain ⟨ty,_,keep,cast⟩ := current
  obtain ⟨atHead,entry,uses,read,args,rfl⟩ := keep k head
  obtain rfl := Option.some.inj (read.symm.trans global)
  have exposed : instantiate [] 0
      (products (telescope entry).1 (telescope entry).2) = entry := by
    rw [rebuild,←serial_parallel [],serial]
  rw [←exposed] at args
  obtain ⟨given,result⟩ := (supplied_iff arity).mp args
  simp only [List.append_nil] at result
  subst ty
  rw [←rebuild entry,arity] at typed
  obtain ⟨fn,v,next,same⟩ := method_continuation given fuel ready typed closed paid
  rw [rebuild] at fn
  exact ⟨atHead,by rw [arity]; exact fn,v,next.convert cast,same⟩

#print axioms Continuation.resume
#print axioms method_continuation
#print axioms substitute_beta
#print axioms Supplied.substitute
#print axioms method_beta

private theorem scope_lam {n : Nat} {b : Raw} (h : Scoped (n+1) b) : Scoped n (.lam b) := by
  intro i ref
  exact Nat.lt_of_succ_lt_succ (h _ ((refs_step ..).mp ref))

private theorem scope_app {n : Nat} {f x : Raw} (l : Scoped n f) (r : Scoped n x) :
    Scoped n (.app f x) := by
  simpa [Scoped,refs,or_imp,forall_and] using And.intro l r

private theorem scope_spine (σ : Eliminators.Signature) (t : Raw) :
    (∀ z, σ.infer t = some z → Scoped σ.locals.length t) ∧
    ∀ a u, σ.check a t = some u → Scoped σ.locals.length t := by
  have neutral (σ : Eliminators.Signature) (x : Raw) (plain : ∀ b, x ≠ .lam b)
      (infer : ∀ z, σ.infer x = some z → Scoped σ.locals.length x) :
      ∀ a u, σ.check a x = some u → Scoped σ.locals.length x := by
    intro a u ok
    rw [Signature.check.eq_2 _ _ _ _ plain] at ok
    obtain ⟨z,hit,_⟩ := Option.bind_eq_some_iff.mp ok
    exact infer z hit
  induction t generalizing σ with
  | var i =>
    have inside (z) (ok : σ.infer (.var i) = some z) : Scoped σ.locals.length (.var i) := by
      rw [Signature.infer] at ok
      obtain ⟨_,slot,_⟩ := Option.bind_eq_some_iff.mp ok
      simpa using (List.getElem?_eq_some_iff.mp slot).choose
    exact ⟨inside,neutral _ _ (by simp) inside⟩
  | lam b ih =>
    refine ⟨by simp [Signature.infer],?_⟩
    intro a u hit
    obtain ⟨q,x,_,_,_,body,_⟩ := Signature.lambda hit
    exact scope_lam ((ih {σ with locals := (q,x)::σ.locals}).2 _ _ body)
  | app f x l r =>
    have inside (z) (ok : σ.infer (.app f x) = some z) :
        Scoped σ.locals.length (.app f x) := by
      rw [Signature.infer] at ok
      obtain ⟨_,head,push⟩ := Option.bind_eq_some_iff.mp ok
      simp only [Signature.view_strict,Signature.argument_strict] at push
      unfold Signature.push at push
      split at push <;> try contradiction
      obtain ⟨_,arg,_⟩ := Option.bind_eq_some_iff.mp push
      exact scope_app ((l σ).1 _ head) ((r σ).2 _ _ arg)
    exact ⟨inside,neutral _ _ (by simp) inside⟩
  | _ => simp [Signature.check,Signature.infer,Scoped,refs]

private theorem scope_formed {s : Eliminators.Signature} {x : Raw} {c : Kernel.Class}
    (ok : s.formed x = some c) : Scoped s.locals.length x := by
  refine Signature.formed_induction (P := fun σ t _ => Scoped σ.locals.length t) ?_ ?_ ?_ ok
  · intro s
    simp [Scoped,refs]
  · exact fun _ _ _ h => (scope_spine ..).2 _ _ h
  · intro s q a b _ _ _ dom body i mem
    rcases List.mem_append.mp mem with left | right
    · exact dom i left
    exact Nat.lt_of_succ_lt_succ (body _ ((refs_step ..).mp right))

private theorem scope_small {s : Eliminators.Signature} {t : Raw}
    (ok : s.Small t) : Scoped s.locals.length t := by
  induction ok with
  | formed formed => exact scope_formed formed
  | both _ _ left right => simpa [Scoped,refs,or_imp,forall_and] using And.intro left right

theorem Has.closed_at (typed : Has σ t a u) : Scoped σ.locals.length t := by
  induction typed with
  | decision => simp [Scoped,refs]
  | spine ok => exact (scope_spine ..).2 _ _ ok
  | productArg _ formed fn => exact scope_app fn (scope_formed formed)
  | familyArg _ _ body fn => exact scope_app fn (scope_lam (scope_small body))
  | lam _ ih => exact scope_lam ih
  | app _ _ l r => exact scope_app l r
  | project _ ih | convert _ _ ih => exact ih
  | pair _ _ l r => simpa [Scoped,refs,or_imp,forall_and] using And.intro l r

#print axioms Has.closed_at
end No.EventText.Subject.Replay
