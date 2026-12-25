import ScheduleOrder

/- Which calls preserve the canonical input fragment? A direct recursive
   argument must be a field of the corresponding parent constructor at
   the *requested indices*. Variable-headed applications need a separate
   normalization or substitution theorem. -/
namespace No.Coverage.Schedule
open No.Totality

abbrev Choice := P × P

def direct (p : Plan) (q : Choice) (f : Field) :=
  f.args.isEmpty && (vars q.1).contains f.level &&
  (vars f.domain).all (vars q.1).contains && term p.names.length true f.domain

-- A finite constructor tree includes evidence at every direct recursive
-- field. All the other fields and the terms inside indices are opaque.
inductive CanonicalAt (p : Plan) (a : Axis) (given : P → P → Prop) : P → P → Prop where
  | hyp : given x y → CanonicalAt p a given x y
  | node {q : Choice} {u : Sub} :
      q ∈ a.choices →
      (∀ f ∈ p.fields, direct p q f = true → CanonicalAt p a given (u f.level) (act u f.domain)) →
      CanonicalAt p a given (act u q.1) (act u q.2)

def InputAt (p : Plan) (given : P → P → Prop) (xs : Row) :=
  xs.length = p.inputs.length ∧ (∀ x ∈ xs, Closed x) ∧
    ∀ a ∈ p.axes, CanonicalAt p a given (act (assignment xs) a.input) (act (assignment xs) a.domain)

-- Generic inversion and coverage use only the global constructors.
abbrev Canonical p a := CanonicalAt p a (fun _ _ => False)
abbrev Input p := InputAt p (fun _ _ => False)

private def support (a : Axis) := a.choices.flatMap fun q => vars q.1

def shapes (p : Plan) :=
  decide (p.inputs = (List.range p.inputs.length).map P.var) &&
  decide (List.range p.inputs.length ++ p.axes.flatMap support).Nodup &&
  p.axes.all fun a =>
    (vars a.input ++ vars a.domain).all (· < p.inputs.length) &&
    a.choices.all fun q =>
      (head q.1).isSome && (vars q.2).all (vars q.1).contains &&
      decide ((a.choices.find? fun b => head b.1 == head q.1) = some q)

variable {p : Plan} {a : Axis} {r : Clause} {c : Call} {xs : Row} {s : Sub}

private theorem shape_facts (ok : shapes p = true) (ha : a ∈ p.axes) :
    (∀ i ∈ vars a.input ++ vars a.domain, i < p.inputs.length) ∧
    ∀ q ∈ a.choices, (head q.1).isSome = true ∧
      (∀ i ∈ vars q.2, i ∈ vars q.1) ∧
      (a.choices.find? fun b => head b.1 == head q.1) = some q := by
  simp only [shapes,Bool.and_eq_true,List.all_eq_true,List.contains_iff,decide_eq_true_eq] at ok
  obtain ⟨bound,choices⟩ := ok.2 a ha
  exact ⟨bound,fun q hq => ⟨(choices q hq).1.1,(choices q hq).1.2,(choices q hq).2⟩⟩

private theorem head_fixed {x} (h : (head x).isSome = true) (t : Sub) :
    head (act t x) = head x := by
  induction x with
  | var => contradiction
  | symbol => rfl
  | app f _ ih _ => exact ih h

private theorem invert_fields {x} {t : Sub} (eq : act t x = act s x) :
    Agree s t (vars x) := by
  induction x with
  | var i =>
    intro j h
    simp [vars] at h
    subst j
    exact eq
  | symbol => simp [Agree,vars]
  | app f y l r =>
    simp only [act,P.app.injEq] at eq
    exact List.forall_mem_append.mpr ⟨l eq.1,r eq.2⟩

private theorem project {q : Choice} {f : Field} (ok : shapes p = true)
    (ha : a ∈ p.axes) (hq : q ∈ a.choices) (hf : f ∈ p.fields) (field : direct p q f = true)
    (given : Canonical p a (act s q.1) (act s q.2)) :
    Canonical p a (s f.level) (act s f.domain) := by
  have invert {x y} (tree : Canonical p a x y) (eq : x = act s q.1) :
      Canonical p a (s f.level) (act s f.domain) := by
    cases tree with
    | hyp h => exact h.elim
    | @node v t hv sub =>
      have choices := (shape_facts ok ha).2
      have same : head v.1 = head q.1 := by
        rw [←head_fixed (choices v hv).1 t,eq,head_fixed (choices q hq).1 s]
      have unique := (choices v hv).2.2
      rw [same,(choices q hq).2.2] at unique
      cases unique
      have fields := invert_fields eq
      have tree := sub f hf field
      simp only [direct,Bool.and_eq_true,List.contains_iff,List.all_eq_true] at field
      rw [fields _ field.1.1.2,agree (x:=f.domain) (fun i hi => fields i (field.1.2 i hi))] at tree
      exact tree
  exact invert given rfl

-- Canonical evidence for the separate axes must yield one simultaneous
-- selection. Constructor variables are fresh for each axis. The input
-- indices stay fixed when the choice of the next constructor is added.
private theorem joint {axes : List Axis} {ks : List Nat}
    (ok : shapes p = true) (member : ∀ a ∈ axes, a ∈ p.axes)
    (fresh : (ks ++ axes.flatMap support).Nodup)
    (retained : ∀ i < p.inputs.length, i ∈ ks)
    (tree : ∀ a ∈ axes, Canonical p a (act s a.input) (act s a.domain)) :
    ∃ eqs t, Selection axes eqs ∧ Satisfies t eqs ∧ Agree s t ks := by
  induction axes generalizing ks s with
  | nil => exact ⟨[],s,.nil,by simp [Satisfies],fun _ _ => rfl⟩
  | cons a rest ih =>
    rw [List.flatMap_cons,←List.append_assoc] at fresh
    have facts := shape_facts ok (member a (by simp))
    obtain ⟨q,hq,u,value,ty⟩ : ∃ q ∈ a.choices, ∃ u,
        act s a.input = act u q.1 ∧ act s a.domain = act u q.2 := by
      have unpack {x y} (h : Canonical p a x y) :
          ∃ q ∈ a.choices, ∃ u, x = act u q.1 ∧ y = act u q.2 := by
        cases h with
        | hyp h => exact h.elim
        | @node q u hq _ => exact ⟨q,hq,u,rfl,rfl⟩
      exact unpack (tree a (by simp))
    let v : Sub := fun i => if i ∈ support a then u i else s i
    have old : Agree s v ks := by
      intro i hi
      have disjoint := (List.nodup_append.mp (List.nodup_append.mp fresh).1).2.2
      have other : i ∉ support a := fun hx => disjoint i hi i hx rfl
      simp [v,other]
    have fixed (b) (hb : b ∈ p.axes) :
        act v b.input = act s b.input ∧ act v b.domain = act s b.domain := by
      have bound := (shape_facts ok hb).1
      exact ⟨agree fun i hi => old i (retained i (bound i (List.mem_append_left _ hi))),
        agree fun i hi => old i (retained i (bound i (List.mem_append_right _ hi)))⟩
    have tail (b) (hb : b ∈ rest) : b ∈ p.axes := member b (List.mem_cons_of_mem _ hb)
    obtain ⟨eqs,t,sel,sat,later⟩ := ih tail fresh
      (fun i hi => List.mem_append_left _ (retained i hi)) (s:=v) (by
        intro b hb
        rw [(fixed b (tail b hb)).1,(fixed b (tail b hb)).2]
        exact tree b (List.mem_cons_of_mem _ hb))
    have prior : Agree s t ks := fun i hi =>
      (later i (List.mem_append_left _ hi)).trans (old i hi)
    have args : Agree u t (vars q.1) := by
      intro i hi
      have hit : i ∈ support a := List.mem_flatMap.mpr ⟨q,hq,hi⟩
      rw [later i (List.mem_append_right _ hit)]
      simp [v,hit]
    refine ⟨_,t,.pick hq sel,?_,prior⟩
    simp only [Satisfies,List.forall_mem_cons]
    exact ⟨(agree fun i hi => prior i (retained i (facts.1 i (List.mem_append_right _ hi)))).trans
      (ty.trans (agree fun i hi => args i ((facts.2 q hq).2.1 i hi)).symm),
      (agree fun i hi => prior i (retained i (facts.1 i (List.mem_append_left _ hi)))).trans
        (value.trans (agree args).symm),sat⟩

theorem localResume {d} (valid : CoverageAt d p) (ok : shapes p = true)
    (given : Input p xs) :
    ∃ r ∈ p.clauses, ∃ s, request s r.inputs = xs ∧
      Resumes d p r xs (learn r.inputs) r.calls s := by
  obtain ⟨len,closed,tree⟩ := given
  have dims := ok
  simp only [shapes,Bool.and_eq_true,decide_eq_true_eq] at dims
  obtain ⟨eqs,t,chosen,sat,keeps⟩ := joint ok (fun a ha => ha) dims.1.2
    (fun i hi => List.mem_range.mpr hi) tree
  have exactInput : request t p.inputs = xs := by
    unfold request
    rw [dims.1.1]
    apply List.ext_getElem (by simp [len])
    intro i _ hi
    have hit : i ∈ List.range p.inputs.length := List.mem_range.mpr (len ▸ hi)
    simp [act,keeps _ hit,assignment,hi]
  rw [← exactInput] at closed ⊢
  exact coveredResume valid chosen sat closed

def part (xs : Row) (pattern : P) := act (assignment xs) pattern

-- Constructor fields live in each member's lexical namespace. Compare
-- in binder order so unrelated fields and the order of exported lines
-- cannot change the correspondence.
private def children (p : Plan) (q : Choice) :=
  (p.fields.filter (direct p q)).mergeSort fun x y => x.level ≤ y.level

private def domains (fs : List Field) : Row :=
  fs.flatMap fun f => [P.var f.level,f.domain]

private def fitsChoice (p : Plan) (q : Choice) (dst : Plan) (other : Choice) :=
  let src := children p q
  let next := children dst other
  let mode := fun f : Field => (f.grade,f.hidden)
  decide (src.map mode = next.map mode) &&
    matchesRow (q.1 :: q.2 :: domains src) (other.1 :: other.2 :: domains next)

def carries (p : Plan) (a : Axis) (dst : Plan) (b : Axis) :=
  a.choices.all fun q =>
    (b.choices.find? fun other => head other.1 == head q.1).any (fitsChoice p q dst)

-- Each pair is the variable for one recursive field and its full
-- indexed domain. Both columns must be equal under the very same
-- substitutions used for the constructors above them.
private theorem aligned {src dst : List Field} {t : Sub} {R : P → P → Prop}
    (same : request t (domains dst) = request s (domains src))
    (given : ∀ f ∈ src, R (s f.level) (act s f.domain)) :
    ∀ f ∈ dst, R (t f.level) (act t f.domain) := by
  induction dst generalizing src with
  | nil => simp
  | cons f fs ih =>
    cases src with
    | nil => simp [request,domains] at same
    | cons g gs =>
      simp only [request,domains,List.flatMap_cons,List.cons_append,List.nil_append,
        List.map_cons,List.cons.injEq,act] at same
      obtain ⟨first,domain,rest⟩ := same
      obtain ⟨here,later⟩ := List.forall_mem_cons.mp given
      exact List.forall_mem_cons.mpr ⟨by rw [first,domain]; exact here,ih rest later⟩

theorem carry {dst : Plan} {b : Axis} {x ty : P}
    (compatible : carries p a dst b = true) (tree : Canonical p a x ty) :
    Canonical dst b x ty := by
  induction tree with
  | hyp h => contradiction
  | @node q u hq _ ih =>
    have hit := List.all_eq_true.mp compatible _ hq
    rw [Option.any_eq_true] at hit
    obtain ⟨other,found,check⟩ := hit
    obtain ⟨t,eq⟩ := instanceOf (Bool.and_eq_true_iff.mp check).2 u
    simp only [List.map_cons,List.cons.injEq] at eq
    obtain ⟨term,ty,fields⟩ := eq
    rw [←term,←ty]
    refine .node (List.mem_of_find?_eq_some found) ?_
    intro f hf directField
    have child (g) (hg : g ∈ children p q) := by
      obtain ⟨mem,direct⟩ := List.mem_filter.mp (List.mem_mergeSort.mp hg)
      exact ih g mem direct
    exact aligned fields child f (List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨hf,directField⟩))

-- Check the parent and child with a *single* assignment to the fields
-- of the selected input constructor. Equal proof heads alone do not fix
-- their indices.
private def fitChild (a b : Axis) (r : Clause) (c : Call) (q : Choice) (f : Field) : Bool :=
  validate ⟨[part r.inputs a.input,part r.inputs a.domain,
    part c.inputs b.input,part c.inputs b.domain],[],
    [[q.1,q.2,.var f.level,f.domain]]⟩

def fits (a : Axis) := fitChild a a

private def childAt (p : Plan) (r : Clause) (c : Call) (a b : Axis) : Bool :=
  let parent := head (part r.inputs a.input)
  a.choices.any fun q => head q.1 == parent &&
    p.fields.any fun f => direct p q f && fitChild a b r c q f

def inherited (p : Plan) (r : Clause) (c : Call) (a : Axis) := childAt p r c a a

private theorem through {term : P} (s : Sub) (n : ∀ i ∈ vars term, i < xs.length) :
    act s (part xs term) = part (request s xs) term := by
  unfold part
  rw [compose]
  apply agree
  intro i hi
  have := n i hi
  simp [assignment,request,this]

private theorem inheritedFrom {dst : Plan} {b : Axis}
    (ok : shapes p = true) (other : shapes dst = true)
    (ha : a ∈ p.axes) (hb : b ∈ dst.axes) (valid : childAt p r c a b = true)
    (len : c.inputs.length = dst.inputs.length) (parent : Input p (request s r.inputs)) :
    Canonical p a (part (request s c.inputs) b.input) (part (request s c.inputs) b.domain) := by
  obtain ⟨q,hq,field⟩ := List.any_eq_true.mp valid
  obtain ⟨f,hf,pair⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp field).2
  obtain ⟨scope,test⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨row,mem,u,matched⟩ := all_cases (s:=s) test .nil (by simp [Satisfies])
  obtain rfl := List.mem_singleton.mp mem
  have root : r.inputs.length = p.inputs.length := by simpa [request] using parent.1
  have left {a : Axis} {p : Plan} {ys : Row} (shape : shapes p = true) (mem : a ∈ p.axes)
      (l : ys.length = p.inputs.length) :=
    through (term:=a.input) (xs:=ys) s
      (fun i hi => l.symm ▸ (shape_facts shape mem).1 i (List.mem_append_left _ hi))
  have right {a : Axis} {p : Plan} {ys : Row} (shape : shapes p = true) (mem : a ∈ p.axes)
      (l : ys.length = p.inputs.length) :=
    through (term:=a.domain) (xs:=ys) s
      (fun i hi => l.symm ▸ (shape_facts shape mem).1 i (List.mem_append_right _ hi))
  simp only [List.map_cons,List.map_nil,List.cons.injEq,act,and_true,
    left ok ha root,right ok ha root,left other hb len,right other hb len] at matched
  have tree : Canonical p a (part (request s r.inputs) a.input) (part (request s r.inputs) a.domain) :=
    parent.2.2 a ha
  obtain ⟨term,ty,child,target⟩ := matched
  rw [←term,←ty] at tree
  rw [←child,←target]
  exact project ok ha hq hf scope tree

theorem inherited_input (ok : shapes p = true) (ha : a ∈ p.axes)
    (valid : inherited p r c a = true)
    (len : c.inputs.length = p.inputs.length)
    (parent : Input p (request s r.inputs)) :
    Canonical p a (part (request s c.inputs) a.input) (part (request s c.inputs) a.domain) := by
  exact inheritedFrom ok ok ha ha valid len parent

-- For each requested axis, find a parent axis whose constructor offers
-- that field, at the exact child indices. A call may reorder its axes.
def directRequest (p dst : Plan) (r : Clause) (c : Call) : Bool :=
  dst.axes.all fun b => p.axes.any fun a =>
    head a.domain == head b.domain && childAt p r c a b && carries p a dst b

theorem direct_input {dst : Plan} (ok : shapes p = true) (other : shapes dst = true)
    (valid : directRequest p dst r c = true)
    (len : c.inputs.length = dst.inputs.length) (parent : Input p (request s r.inputs))
    (ground : ∀ x ∈ request s c.inputs, Closed x) : Input dst (request s c.inputs) := by
  refine ⟨by simpa [request] using len,ground,?_⟩
  intro b hb
  have someAxis := List.all_eq_true.mp valid b hb
  obtain ⟨a,ha,matchAt⟩ := List.any_eq_true.mp someAxis
  obtain ⟨child,shape⟩ := Bool.and_eq_true_iff.mp matchAt
  exact carry shape (inheritedFrom ok other ha hb (Bool.and_eq_true_iff.mp child).2 len parent)

def directCalls (p : Plan) (r : Clause) :=
  r.calls.all fun c => c.inputs.length == p.inputs.length && p.axes.all (inherited p r c)

def closedRequests (p : Plan) := p.world.isEmpty && shapes p && p.clauses.all (directCalls p)

def recursive (p : Plan) := accepts p && closedRequests p

-- A continuation may learn new values from any earlier answer. The
-- same property must hold at the entry to each clause, justify its
-- recursive requests, survive result matching and hold at its exit.
def Known (good : P → Prop) (s : Sub) (ks : List Nat) :=
  ∀ i ∈ ks, good (s i)

-- A recursive contract can depend on the resolved member, its actual
-- request, and the declaring clause of each observed variable.
structure Contract where
  inputs : Plan → Row → Prop
  output : Plan → Row → P → Prop
  binding : Clause → Sub → Nat → Prop

def uniform (good : P → Prop) : Contract :=
  ⟨Input,fun _ _ => good,fun _ s i => good (s i)⟩

structure Reentry (p : Plan) (spec : Contract) (d : Callees := .single p) : Prop where
  canonical : ∀ {xs}, spec.inputs p xs → Input p xs
  enter : ∀ {r : Clause} {s}, r ∈ p.clauses → spec.inputs p (request s r.inputs) →
    ∀ i ∈ learn r.inputs, spec.binding r s i
  call : ∀ {r : Clause} {c s}, r ∈ p.clauses → c ∈ r.calls →
    spec.inputs p (request s r.inputs) → ∀ m, d.resolve c = some m →
    c.inputs.length = (d.plan m).inputs.length →
    (∀ x ∈ request s c.inputs, Closed x) → (∀ i ∈ learn c.inputs, spec.binding r s i) →
    spec.inputs (d.plan m) (request s c.inputs)
  observe : ∀ {r : Clause} {c s}, r ∈ p.clauses → c ∈ r.calls →
    ∀ m, d.resolve c = some m →
    spec.output (d.plan m) (request s c.inputs) (act s c.result) →
    ∀ i ∈ vars c.result, spec.binding r s i
  emit : ∀ {r : Clause} {s}, r ∈ p.clauses →
    (∀ i ∈ vars r.result, spec.binding r s i) →
    spec.output p (request s r.inputs) (act s r.result)

-- Direct inheritance needs only closure of the child request. It makes
-- no claim about the shape of the result beyond ordinary coverage.
theorem Reentry.direct {d : Callees}
    (child : ∀ {r : Clause} {c s}, r ∈ p.clauses → c ∈ r.calls →
      Input p (request s r.inputs) → ∀ m, d.resolve c = some m →
      c.inputs.length = (d.plan m).inputs.length →
      (∀ x ∈ request s c.inputs, Closed x) → Input (d.plan m) (request s c.inputs)) :
    Reentry p (uniform fun _ => True) d where
  canonical := id
  enter := by intros; trivial
  call := fun hr hc parent m resolved len closed _ => child hr hc parent m resolved len closed
  observe := by intros; trivial
  emit := by intros; trivial

def AnswerFor (p : Plan) (spec : Contract) (prove : Row → P → Prop) (xs : Row) :=
  ∃ y : Result p xs, prove xs y.val ∧ spec.output p xs y.val

abbrev Answer (p : Plan) (good : P → Prop) := AnswerFor p (uniform good) (Derives p)

-- Agreement on an observed value alone need not fix its dependent type.
-- Re-establish each binding for every extension preserving the observed
-- row. The original input and all earlier calls stay fixed together.
def Established (spec : Contract) (r : Clause) (s : Sub) (ks : List Nat) :=
  ∀ t, Agree s t ks → ∀ i ∈ ks, spec.binding r t i

-- The logical and executable continuations use the same update.
theorem Established.advance {d : Callees} {spec ks m t y}
    (known : Established spec r s ks) (law : Reentry p spec d)
    (member : r ∈ p.clauses) (mem : c ∈ r.calls) (resolved : d.resolve c = some m)
    (visible : ∀ i ∈ learn c.inputs, i ∈ ks) (fixed : Agree s t ks)
    (returned : act t c.result = y) (safe : spec.output (d.plan m) (request s c.inputs) y) :
    Established spec r t (observed ks c.result) := by
  intro u keep i hi
  have earlier : Agree s u ks :=
    fun j hj => (keep j (List.mem_append_left _ hj)).trans (fixed j hj)
  rcases List.mem_append.mp hi with old | new
  · exact known u earlier i old
  have inputs : Agree s u (learn c.inputs) := fun j hj => earlier j (visible j hj)
  have answer : Agree t u (vars c.result) := fun j hj => keep j (List.mem_append_right _ hj)
  refine law.observe member mem m resolved ?_ i new
  rw [request_eq inputs,agree answer,returned]
  exact safe

private theorem follow_total {d : Callees} {spec ks cs prove}
    (law : Reentry p spec d) (member : r ∈ p.clauses)
    (given : spec.inputs p xs) (root : request s r.inputs = xs)
    (seen : ∀ i ∈ learn r.inputs, i ∈ ks)
    (known : Established spec r s ks)
    (tail : ∀ c ∈ cs, c ∈ r.calls)
    (trace : Resumes d p r xs ks cs s)
    (finish : Finish r ks cs s prove (prove p.family xs))
    (smaller : ∀ c ∈ r.calls, ∀ t m, d.resolve c = some m →
      request t r.inputs = xs → spec.inputs (d.plan m) (request t c.inputs) →
      AnswerFor (d.plan m) spec (prove c.family) (request t c.inputs)) :
    AnswerFor p spec (prove p.family) xs := by
  induction cs generalizing ks s with
  | nil =>
    obtain ⟨full,result,y,eq⟩ := trace
    refine ⟨y,?_⟩
    rw [←eq]
    refine ⟨finish _ (fun _ _ => rfl) full (by simp),?_⟩
    rw [←root]
    exact law.emit member fun i hi => known s (fun _ _ => rfl) i (result i hi)
  | cons c cs ih =>
    have mem := tail c (by simp)
    obtain ⟨m,resolved,len,visible,closed,resume⟩ := trace
    have child := law.call member mem (root.symm ▸ given) m resolved len closed
      (fun i hi => known s (fun _ _ => rfl) i (visible i hi))
    obtain ⟨actual,proof,safe⟩ := smaller c mem s m resolved root child
    obtain ⟨t,fixed,returned,rest⟩ := resume actual
    have prior : Agree s t (learn r.inputs) := fun i hi => fixed i (seen i hi)
    have extended := known.advance law member mem resolved visible fixed returned safe
    exact ih ((request_eq prior).trans root)
      (fun i h => List.mem_append_left _ (seen i h)) extended
      (fun d hd => tail d (List.mem_cons_of_mem _ hd)) rest
      (finish.advance visible fixed returned proof)

-- Discharge one actual clause using results of its named callees.
-- The caller supplies the induction hypothesis for its call relation.
theorem Reentry.step {d : Callees} {spec} {prove : String → Row → P → Prop}
    (law : Reentry p spec d) (valid : CoverageAt d p) (shape : shapes p = true)
    (given : spec.inputs p xs)
    (introRule : ∀ r ∈ p.clauses, ∀ t, Filled t r.params →
      (∀ c ∈ r.calls, prove c.family (request t c.inputs) (act t c.result)) →
      prove p.family (request t r.inputs) (act t r.result))
    (smaller : ∀ r ∈ p.clauses, ∀ c ∈ r.calls, ∀ t m, d.resolve c = some m →
      request t r.inputs = xs → spec.inputs (d.plan m) (request t c.inputs) →
      AnswerFor (d.plan m) spec (prove c.family) (request t c.inputs)) :
    AnswerFor p spec (prove p.family) xs := by
  obtain ⟨r,mem,s,root,trace⟩ := localResume valid shape (law.canonical given)
  refine follow_total law mem given root (fun _ h => h) ?_ (fun _ h => h)
    trace ?_ (smaller r mem)
  · intro t eq
    exact law.enter mem (by rwa [request_eq eq,root])
  intro t eq full prior
  rw [←root,←request_eq eq]
  exact introRule r mem t full prior

theorem Reentry.complete {spec} (law : Reentry p spec)
    (valid : covers p = true) (shape : shapes p = true)
    (wf : WellFounded (Calls p)) (given : spec.inputs p xs) :
    AnswerFor p spec (Derives p) xs := by
  induction xs using wf.induction with
  | h xs ih =>
    apply law.step (prove := fun _ => Derives p) (.single valid) shape given
    · exact fun _ hr _ full => DerivesVia.apply hr full
    · exact fun r hr c hc t _ _ root => ih _ ⟨r,hr,c,hc,t,rfl,root.symm⟩

-- Inheritance needs no property of the answer. Each recursive input is
-- already present in the parent at the requested indices.
theorem inherited_reentry (closed : closedRequests p = true) :
    shapes p = true ∧ Reentry p (uniform fun _ => True) := by
  simp only [closedRequests,directCalls,Bool.and_eq_true,List.all_eq_true] at closed
  obtain ⟨⟨_,shape⟩,direct⟩ := closed
  refine ⟨shape,.direct ?_⟩
  intro r c s hr hc parent _ _ length ground
  refine ⟨by simpa [request] using length,ground,?_⟩
  intro a ha
  exact inherited_input shape ha ((direct r hr c hc).2 a ha) length parent

theorem inherited_complete (valid : covers p = true) (closed : closedRequests p = true)
    (wf : WellFounded (Calls p)) (given : Input p xs) :
    ∃ y : Result p xs, Derives p xs y.val := by
  obtain ⟨shape,law⟩ := inherited_reentry closed
  obtain ⟨y,proof,_⟩ := law.complete valid shape wf given
  exact ⟨y,proof⟩

theorem complete (ok : recursive p = true) (given : Input p xs) :
    ∃ y : Result p xs, Derives p xs y.val := by
  obtain ⟨valid,closed⟩ := Bool.and_eq_true_iff.mp ok
  exact inherited_complete (coversWith_covers (accepts_coversWith valid)) closed
    (terminating (ordered_singleton valid)) given

theorem checked_recursive {text : String} (localOk : checkText text = some p)
    (closed : closedRequests p = true) (given : Input p xs) :
    ∃ y : Result p xs, Derives p xs y.val := by
  simp [checkText,Option.bind_eq_some_iff,guard] at localOk
  exact complete (Bool.and_eq_true_iff.mpr ⟨localOk.2,closed⟩) given

#print axioms localResume
#print axioms carry
#print axioms direct_input
#print axioms inherited_input
#print axioms Reentry.step
#print axioms Reentry.complete
#print axioms inherited_complete
#print axioms complete
#print axioms checked_recursive

-- Explain the remaining proof obligations. Identifying a field applied
-- to arguments never licenses it as a directly inherited input.
private def describe (p : Plan) : P → String
  | .var i => "v" ++ toString i
  | .symbol i => if i % 2 == 0 then p.names[i / 2]?.getD "?" else toString (i / 2)
  | .app f x => "(" ++ describe p f ++ " " ++ describe p x ++ ")"

private def gradeName : Kernel.Grade → String
  | .zero => "0"
  | .one => "1"
  | .many => "w"

private def application (p : Plan) (r : Clause) (c : Call) (a : Axis) (q : Choice)
    (f : Field) : Bool :=
  let applied := f.args.foldl (fun head arg => P.app head (.var arg.level)) (.var f.level)
  r.calls.any fun prev =>
    prev.position < c.position &&
    validate ⟨[prev.result,target p prev.inputs,part c.inputs a.input,part c.inputs a.domain],
      [],[[q.1,q.2,applied,f.domain]]⟩

private def obligation (p : Plan) (r : Clause) (c : Call) (a : Axis) : String :=
  let subject := describe p (part c.inputs a.input)
  let ty := describe p (part c.inputs a.domain)
  let site := s!"{r.name} premise {c.position} needs {subject} at {ty}"
  let origins := head (part r.inputs a.input) :: r.calls.map fun prev => head prev.result
  let why := a.choices.findSome? fun q => do
    guard (origins.contains (head q.1))
    p.fields.findSome? fun f => do
      guard ((vars q.1).contains f.level)
      if f.args.isEmpty then
        guard (fits a r c q f)
        return "index normalization"
      guard (application p r c a q f)
      let grades := String.intercalate "," (f.args.map fun arg => gradeName arg.grade)
      return s!"substitution under grade {gradeName f.grade} with arguments [{grades}]"
  site ++ " (" ++ why.getD "no matching inherited field" ++ ")"

def pending (p : Plan) (describe : Clause → Call → Axis → Option String :=
    fun _ _ _ => none) : List String :=
  p.clauses.flatMap fun r => r.calls.flatMap fun c =>
    p.axes.filterMap fun a =>
      if inherited p r c a then none
      else describe r c a <|> some (obligation p r c a)

end No.Coverage.Schedule
