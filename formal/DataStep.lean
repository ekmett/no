import EventProof
import EliminatorUsage

/- A principal simple case on the checked graph. Interpret each object
   constant by its slot in the same header that supplied its type.
   A saturated subject may compute the same closed natural indices
   as the ones supplied at the call site. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

-- Reuse the decoded mixed syntax. Arithmetic at type indices stays
-- unreduced, just as in the constructor signature.
def Graph.expand (g : Graph) : Nat → Nat → Option Raw
  | 0,_ => none
  | fuel+1,i =>
    let below := g.expand fuel
    match g.code i with
    | some (.global slot) => some (.atom (objectKey slot))
    | some (.var j) => some (.var j)
    | some (.app f x) => return .app (← below f) (← below x)
    | some (.lam b) => return .lam (← below b)
    | some (.pair x y) => return .pair (← below x) (← below y)
    | some (.proj first x) => return .proj first (← below x)
    | some (.inj first x) => return .inj first (← below x)
    | some (.cases s x y) => return .cases (← below s) (← below x) (← below y)
    | none =>
      match g.index i with
      | some x => some (indexRaw x)
      | none => (g.typeForm i).map Form.dataRaw

-- Every object key in the expansion must originate at a real object
-- node. A raw type atom and a raw family key cannot stand in for one.
theorem Graph.origin {g : Graph} {n i x k d} (got : g.expand n i = some x)
    (ref : Ref.global (objectKey k) ∈ refs d x) :
    ∃ j, g.code j = some (.global k) := by
  induction n generalizing i x d with
  | zero => contradiction
  | succ n ih =>
    rw [Graph.expand] at got
    cases c : g.code i with
    | none =>
      simp only [c] at got
      cases ix : g.index i with
      | some t =>
        rw [ix] at got
        cases got
        exact (ix_not_object t k d ref).elim
      | none =>
        rw [ix] at got
        obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp got
        exact (t.not_object k d ref).elim
    | some node =>
      cases node with
      | global j =>
        simp only [c,Option.some.injEq] at got
        subst x
        simp [refs,objectKey] at ref
        exact ⟨i,by rwa [show k = j from by omega]⟩
      | var j =>
        simp only [c,Option.some.injEq] at got
        subst x
        simp [refs] at ref
      | lam | proj | inj =>
        simp [c,Option.bind_eq_some_iff] at got
        obtain ⟨_,child,rfl⟩ := got
        exact ih child ref
      | app | pair =>
        simp [c,Option.bind_eq_some_iff] at got
        obtain ⟨_,a,_,b,rfl⟩ := got
        rcases List.mem_append.mp ref with l | r
        · exact ih a l
        · exact ih b r
      | cases =>
        simp [c,Option.bind_eq_some_iff] at got
        obtain ⟨_,a,_,b,_,c,rfl⟩ := got
        simp only [refs,List.mem_append] at ref
        rcases ref with (l|m)|r
        · exact ih a l
        · exact ih b m
        · exact ih c r

private theorem in_apps {j h xs} :
    Ref.global j ∈ refs 0 (apps h xs) ↔
      Ref.global j ∈ refs 0 h ∨ ∃ x ∈ xs, Ref.global j ∈ refs 0 x := by
  induction xs generalizing h with
  | nil => simp [apps]
  | cons x xs ih =>
    change Ref.global j ∈ refs 0 (apps (.app h x) xs) ↔ _
    rw [ih]
    simp [refs,or_assoc]

private theorem actual_slot {d : DataBlock} {i c} (slot : d.family.ctors[i]? = some c) :
    ∃ name ty, d.ctors[i]? = some (name,ty) ∧ c = (objectKey (d.first+i),ty.dataRaw) := by
  simp only [DataBlock.family,dataFamily,List.getElem?_map,List.getElem?_zipIdx] at slot
  cases e : d.ctors[i]? with
  | none => simp [e] at slot
  | some x =>
    rcases x with ⟨name,ty⟩
    exact ⟨name,ty,rfl,by simpa [e,eq_comm] using slot⟩

private theorem simple_args (id op c p h xs) : arguments .simple id op c p h xs = xs := by
  simp [arguments,simple_children]

-- Evaluate only closed natural expressions at entire index positions.
-- An open term or type argument must agree syntactically.
def indexKey (x : Raw) := ((Explicit.numeral x).map Raw.num).getD x

theorem indexKey_iff (x y : Raw) :
    indexKey x = indexKey y ↔ x = y ∨
      ∃ n, Explicit.numeral x = some n ∧ Explicit.numeral y = some n := by
  cases a : Explicit.numeral x <;> cases b : Explicit.numeral y <;>
    simp [indexKey,a,b]
  all_goals grind [Explicit.numeral]

-- Neither family nor motive applications have arithmetic heads. An
-- expression nested inside a type argument never changes its key.
theorem indexKey_type (t : Form) : indexKey t.dataRaw = t.dataRaw := by
  let safe (x : Raw) := (spine x).1 ≠ .add ∧ (spine x).1 ≠ .mul ∧
    ∀ n, (spine x).1 ≠ .num n
  have noOp : safe t.dataRaw := by
    induction t with
    | atom i => cases i <;> simp [safe,Form.dataRaw,spine]
    | natArg _ _ ih | tyArg _ _ ih _ => exact ih
    | _ => simp [safe,Form.dataRaw,spine]
  suffices ∀ x, safe x → indexKey x = x from this _ noOp
  intro x ok
  unfold indexKey
  induction x using Explicit.numeral.induct with
  | case4 x a b c => rw [Explicit.numeral.eq_4 x a b c]; rfl
  | _ => simp [safe,spine] at ok

private theorem numeral_forward {p x n} (value : Explicit.numeral x = some n) :
    Forward p x (.num n) := by
  induction x using Explicit.numeral.induct generalizing n with
  | case1 => cases value; exact .refl
  | case2 x y hx hy =>
    simp [Explicit.numeral,Option.bind_eq_some_iff] at value
    obtain ⟨_,a,_,b,rfl⟩ := value
    exact .trans (.app (.app .refl (hx a)) (hy b)) .add
  | case3 x y hx hy =>
    simp [Explicit.numeral,Option.bind_eq_some_iff] at value
    obtain ⟨_,a,_,b,rfl⟩ := value
    exact .trans (.app (.app .refl (hx a)) (hy b)) .mul
  | case4 x a b c =>
    rw [Explicit.numeral.eq_4 x a b c] at value
    contradiction

theorem indexKey_forward (p : Prefix) (x : Raw) : Forward p x (indexKey x) := by
  unfold indexKey
  cases eq : Explicit.numeral x with
  | some n => exact numeral_forward eq
  | none => exact .refl

-- Computing *both* spines to the same intermediate term is legitimate
-- conversion. Turning either equality backwards into a Forward step
-- would invalidate the positivity invariant.
def Join (p : Prefix) (a b : Raw) :=
  ∃ common, Forward p a common ∧ Forward p b common

private theorem forward_args {p a b} (fn : Forward p a b) (xs : List Raw) :
    Forward p (apps a xs) (apps b (xs.map indexKey)) := by
  induction xs generalizing a b with
  | nil => exact fn
  | cons x xs ih => exact ih (.app fn (indexKey_forward _ x))

theorem join_args {xs ys : List Raw} (same : xs.map indexKey = ys.map indexKey)
    (p : Prefix) (fn : Raw) : Join p (apps fn xs) (apps fn ys) := by
  refine ⟨apps fn (xs.map indexKey), forward_args .refl xs,?_⟩
  rw [same]
  exact forward_args .refl ys

def DataBlock.fire (d : DataBlock) (lhs : Raw) :=
  stepBy (List.map indexKey) d.family .simple (objectKey d.caseSlot) lhs

def Graph.caseStep (g : Graph) (d : DataBlock) :=
  (g.expand 256 g.root).bind d.fire

-- Recognition asks for the source constructor, field arity and matching
-- index keys. It does not assume that the branch projection succeeds.
def CaseRoot (g : Graph) (d : DataBlock) : Prop :=
  ∃ (i : Nat) (name : String) (ty : Form) (xs is : List Raw) (p h : Raw),
    let c := (objectKey (d.first+i),ty.dataRaw)
    d.ctors[i]? = some (name,ty) ∧ xs.length = (telescope ty.dataRaw).1.length ∧
    is.map indexKey = (indicesAt c xs).map indexKey ∧
    g.expand 256 g.root = some (apps (.atom (objectKey d.caseSlot))
      ([p] ++ is ++ [apps (.atom c.1) xs,h]))

theorem CaseRoot.progress {g : Graph} {d : DataBlock} (ready : CaseRoot g d) :
    ∃ rhs, g.caseStep d = some rhs := by
  obtain ⟨i,name,ty,xs,is,p,h,row,arity,same,root⟩ := ready
  let c := (objectKey (d.first+i),ty.dataRaw)
  have slot : d.family.ctors[i]? = some c := (d.constructorAt row).1
  have position : d.family.ctors.findIdx (fun a => a.1 == c.1) = i := by
    obtain ⟨bound,atI⟩ := List.getElem?_eq_some_iff.mp slot
    apply (List.findIdx_eq bound).mpr
    refine ⟨by simp [atI],?_⟩
    intro j lt
    have distinct := (List.nodup_cons.mp d.checkedCase.2.1).2
    have different := List.pairwise_iff_getElem.mp distinct j i
      (by simp; omega) (by simpa using bound) lt
    simp [atI] at different
    exact beq_eq_false_iff_ne.mpr different
  let branch := arm .simple d.family.id d.family.indices.length
  have hit : (d.family.ctors.map branch)[i]? = some (branch c) := by
    rw [List.getElem?_map,slot]; rfl
  obtain ⟨method,projected⟩ := projected hit h
  simp [Graph.caseStep,DataBlock.fire,root,stepBy,spine_apps,spine,guard]
  rw [position,slot,projected]
  simp [c,arity,same]

-- The unchanged registered operator fires on exactly the constructor's
-- spelling. The submitted redex and the exact one have a common reduct.
-- If the indices are identical, the submitted redex itself takes the step.
def CaseReduction (env : Prefix) (written exact rhs : Raw) : Prop :=
  Join env written exact ∧ Forward env exact rhs

private theorem reduction {env op p is js subject h rhs}
    (same : List.map indexKey is = List.map indexKey js)
    (step : Forward env (apps op ([p] ++ js ++ [subject,h])) rhs) :
    CaseReduction env (apps op ([p] ++ is ++ [subject,h]))
      (apps op ([p] ++ js ++ [subject,h])) rhs := by
  refine ⟨?_,step⟩
  obtain ⟨mid,l,r⟩ := join_args same env (.app op p)
  simp only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil] at l r ⊢
  exact ⟨_, .app (.app l .refl) .refl, .app (.app r .refl) .refl⟩

-- Keep the actual handler, constructor and projected method. The input
-- budget and operand flows remain parameters, as in checked_step.
def CaseAt (s : Header) (g : Graph) (d : DataBlock) (rhs : Raw) : Prop :=
  (∃ op, g.code op = some (.global d.caseSlot)) ∧
  s.objects[d.caseSlot]? = some (d.name ++ "_case",d.caseType) ∧
  ∃ (i : Nat) (name : String) (ty : Form) (p h : Raw) (xs is : List Raw) (method : Raw),
    let c := (objectKey (d.first+i),ty.dataRaw)
    let js := indicesAt c xs
    let subject := apps (.atom c.1) xs
    let branch := arm .simple d.family.id d.family.indices.length c
    let redex := fun ks => apps (.atom (objectKey d.caseSlot)) ([p] ++ ks ++ [subject,h])
    g.expand 256 g.root = some (redex is) ∧
    is.length = d.params.length ∧
    is.map indexKey = js.map indexKey ∧
    CaseReduction (installed s.data) (redex is) (redex js) rhs ∧
    (∀ earlier next later, s.data = earlier ++ next::later → d ∈ earlier →
      Ordered (prior earlier next) next.family.id ∧
      CaseReduction (prior earlier next) (redex is) (redex js) rhs) ∧
    (∃ con, g.code con = some (.global (d.first+i))) ∧
    d.ctors[i]? = some (name,ty) ∧ s.objects[d.first+i]? = some (name,ty) ∧
    xs.length = (telescope ty.dataRaw).1.length ∧
    Eliminators.project h i (d.family.ctors.map (arm .simple d.family.id d.family.indices.length))
      = some (method,branch) ∧
    rhs = apps method xs ∧
    instantiate xs.reverse 0 (telescope ty.dataRaw).2 =
      instantiate (js.reverse ++ [p]) 0 d.family.subject ∧
    Join (installed s.data) (instantiate (is.reverse ++ [p]) 0 d.family.subject)
      (instantiate xs.reverse 0 (telescope ty.dataRaw).2) ∧
    xs.length = (telescope branch).1.length ∧
    instantiate (xs.reverse ++ outer p is subject) 0 (telescope branch).2 =
      resultAt d.caseType.dataRaw p is subject h ∧
    ∀ flows algebra r rest, Usage.run (redexFlow .simple c flows algebra) r = some rest →
      Usage.run (reductFlow .simple d.family.id c flows algebra) r = some rest

theorem Graph.case_at {s : Header} {g : Graph} {d rhs} (mem : d ∈ s.data)
    (found : g.caseStep d = some rhs) : CaseAt s g d rhs := by
  obtain ⟨lhs,got,reduced⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨i,c,p,h,xs,method,is,slot,arity,rfl,same,canonical,chosen,out⟩ :=
    stepBy_shape reduced
  obtain ⟨subject,len,_⟩ :=
    principal d.valid_products (List.mem_of_getElem? slot) .simple (objectKey d.caseSlot) p h xs arity
  obtain ⟨name,ty,row,rfl⟩ := actual_slot slot
  let c := (objectKey (d.first+i),ty.dataRaw)
  have ok := d.checkedCase.2.2.1 c (List.mem_of_getElem? slot)
  obtain ⟨_,formed,sz,_⟩ := (direct_only ok).1
  have n : (indicesAt c xs).length = d.family.indices.length := by
    simp [indicesAt,formed,spine_apps,spine,sz]
  have m : is.length = d.family.indices.length := by
    have := congrArg List.length same
    simp only [List.length_map] at this
    exact this.trans n
  have reg := s.history.slots d mem
  simp only [simple_args] at out len
  refine ⟨?_,reg.caseAt,i,name,ty,p,h,xs,is,method,got,m.trans d.indexCount,same,
    reduction same (.data (case_present s.history.order mem) canonical),?_,?_,row,
    reg.ctorAt row,arity,chosen,out,subject,?_,len,?_,fun _ _ _ _ => preserve_usage _⟩
  · apply Graph.origin (d:=0) got
    exact in_apps.mpr (.inl (by simp [refs]))
  · intro earlier next later split old
    have prefixOK : History s.objects (earlier ++ next::later) := split ▸ s.history
    exact ⟨prefixOK.ordered,reduction same (.data (prefixOK.prior_case old) canonical)⟩
  · apply Graph.origin (d:=0) got
    refine in_apps.mpr (.inr ⟨apps (.atom (objectKey (d.first+i))) xs,by simp,?_⟩)
    exact in_apps.mpr (.inl (by simp [refs]))
  · rw [subject,subject_at _ _ m,subject_at _ _ n]
    exact join_args same _ _
  · exact simple_result_at d.exactCase ok arity m

-- A successful proof link supplies the very header used by expansion
-- and certifies that the selected block was included in its payload.
theorem linked_step {dag source tape record}
    (ok : EventProof.linkText dag source tape record = true) :
    ∃ s g j, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ manifest s g = some j.payload ∧
      TextRecord.decodePlan tape = some (j.tape dag) ∧ j.valid ∧
      ∀ d ∈ s.data, CaseRoot g d → d ∈ selected s g ∧ j.payload.isEmpty = false ∧
        ∃ rhs, g.caseStep d = some rhs ∧ CaseAt s g d rhs := by
  obtain ⟨s,g,j,src,read,built,bound,decoded,reachable,valid⟩ := EventProof.linked_manifest ok
  refine ⟨s,g,j,src,read,built,bound,decoded,valid,?_⟩
  intro d mem ready
  obtain ⟨rhs,found⟩ := ready.progress
  have spec := Graph.case_at mem found
  obtain ⟨op,hit⟩ := spec.1
  obtain ⟨sel,_,_,_,_,payload⟩ := reachable d mem op _ hit (by rw [spec.2.1]; rfl)
  exact ⟨sel,payload,rhs,found,spec⟩

-- The graph of b_case {a} u <x,y>. Both w and u have ordinal zero.
-- Even before typechecking, w must not select a branch of b_case.
private def pick (subject : String) : Option (Option Raw × Option Raw) := do
  let s ← header "%data a : type where w : a. x : a. y : a. %end.
%data b : type where u : b. v : b. %end.
%synth pick : a."
  let g ← readGraph s s!"NO-LF-1
type
const a 0
const b 0
var 1
with 3 3
var 2
arrow 1 4 5
pi 1 2 6
implicit 0 0 7
const b_case 8 eliminator 1
app 9 1
const {subject}
app 10 11
const x 1 constructor 1 3
const y 1 constructor 2 3
pair 13 14
app 12 15
bind pick 1 16
"
  return (g.caseStep (← s.data[0]?),g.caseStep (← s.data[1]?))

private def pickHandlers := Raw.pair (.atom (objectKey 1)) (.atom (objectKey 2))

#guard pick "u 2 constructor 0 2" == some (none,some (.proj true pickHandlers))
#guard pick "v 2 constructor 1 2" == some (none,some (.proj false pickHandlers))
#guard pick "w 1 constructor 0 3" == some (none,none)

-- The same registered constructor and handler with three spellings of
-- the erased index. Only the graph reader uses the closed arithmetic key.
private def indexCase (index : Raw) : Option (Option Raw × Option Raw) := do
  let s ← header "%data count : nat -> type where z : count (add 1 1). %end. %synth read : nat."
  let d ← s.data[0]?
  let op := objectKey d.caseSlot
  let lhs := apps (.atom op) [.nat,index,.atom (objectKey d.first),.num 7]
  return (step d.family .simple op lhs,stepBy (List.map indexKey) d.family .simple op lhs)

#guard indexCase (.app (.app .add (.num 1)) (.num 1)) == some (some (.num 7),some (.num 7))
#guard indexCase (.num 2) == some (none,some (.num 7))
#guard indexCase (.num 3) == some (none,none)
#guard indexCase (.app (.app .add (.var 0)) (.num 1)) == some (none,none)

#print axioms indexKey_iff
#print axioms indexKey_type
#print axioms indexKey_forward
#print axioms join_args
#print axioms Graph.origin
#print axioms CaseRoot.progress
#print axioms Graph.case_at
#print axioms linked_step
end No.EventText
