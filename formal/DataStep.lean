import EventProof
import CaseConversion

/- A principal simple case on the checked graph. Interpret each object
   constant by its slot in the same header that supplied its type.
   A saturated subject may have open indices with the same arithmetic
   normal forms as the ones supplied at the call site. -/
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

-- Only an actual lambda node can expand to a lambda. An index or a
-- type in the same graph cannot impersonate an enclosing binder.
theorem Graph.expand_lam {g : Graph} {n k b} (exp : g.expand (n+1) k = some (.lam b)) :
    ∃ i, g.code k = some (.lam i) ∧ g.expand n i = some b := by
  rw [Graph.expand] at exp
  cases src : g.code k with
  | none =>
    rw [src] at exp
    cases idx : g.index k with
    | some x =>
      rw [idx] at exp
      cases x <;> simp [indexRaw] at exp
    | none =>
      rw [idx] at exp
      obtain ⟨t,_,eq⟩ := Option.map_eq_some_iff.mp exp
      cases t with
      | atom j => cases j <;> simp [Form.dataRaw] at eq
      | motive =>
        have head := congrArg (fun t => (spine t).1) eq
        simp [Form.dataRaw,spine_apps,spine] at head
      | _ => simp [Form.dataRaw] at eq
  | some node =>
    cases node <;> simp [src,Option.bind_eq_some_iff] at exp
    exact ⟨_,rfl,exp⟩

-- Recover the mixed position of a natural from its ordinal among the
-- natural binders alone. Values beyond the telescope are never read.
private def mixedPosition : IndexEvents.Roles → Nat → Nat
  | [],j => j
  | .index::_,0 => 0
  | .index::ks,j+1 => mixedPosition ks j + 1
  | _::ks,j => mixedPosition ks j + 1

private theorem mixedPosition_at {ks : IndexEvents.Roles} {i}
    (slot : ks[i]? = some .index) : mixedPosition ks ((ks.take i).count .index) = i := by
  induction ks generalizing i with
  | nil => simp at slot
  | cons k ks ih =>
    cases i with
    | zero =>
      simp at slot
      rw [slot]
      rfl
    | succ i =>
      have eq := ih (i:=i) (by simpa using slot)
      cases k <;> simp [mixedPosition,eq]

private theorem read_ren {ks x a} (ok : IndexEvents.readIx ks x = some a) :
    Index.replace (fun i => .var ((ks.take i).count .index)) x = a ∧
    Index.replace (Index.Ix.var ∘ mixedPosition ks) a = x := by
  induction x generalizing a with
  | lit => cases ok; exact ⟨rfl,rfl⟩
  | var =>
    simp [IndexEvents.readIx,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨slot,rfl⟩ := ok
    simp [Index.replace,mixedPosition_at slot]
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [IndexEvents.readIx,Option.bind_eq_some_iff] at ok
    obtain ⟨_,l,_,r,rfl⟩ := ok
    exact ⟨by simp only [Index.replace,(ih l).1,(ik r).1],
      by simp only [Index.replace,(ih l).2,(ik r).2]⟩

-- The evaluator compares raw operands in the mixed telescope. The
-- checker instead renames into natural slots before normalization.
theorem indexKey_read {ks x y a b} (left : IndexEvents.readIx ks x = some a)
    (right : IndexEvents.readIx ks y = some b) :
    indexKey (indexRaw x) = indexKey (indexRaw y) ↔ a.normal = b.normal := by
  rw [indexKey_raw_iff]
  have ren {x y : Index.Ix} (same : x.normal = y.normal) (ν : Nat → Nat) :
      (Index.replace (Index.Ix.var ∘ ν) x).normal =
      (Index.replace (Index.Ix.var ∘ ν) y).normal := by
    rw [Index.Ix.normal_ren,Index.Ix.normal_ren,same]
  constructor
  · intro same
    rw [← (read_ren left).1,← (read_ren right).1]
    exact ren same (fun i => (ks.take i).count .index)
  · intro same
    rw [← (read_ren left).2,← (read_ren right).2]
    exact ren same (mixedPosition ks)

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

theorem actual_slot {d : DataBlock} {i c} (slot : d.family.ctors[i]? = some c) :
    ∃ name ty, d.ctors[i]? = some (name,ty) ∧ c = (objectKey (d.first+i),ty.dataRaw) := by
  simp only [DataBlock.family,dataFamily,List.getElem?_map,List.getElem?_zipIdx] at slot
  cases e : d.ctors[i]? with
  | none => simp [e] at slot
  | some x =>
    rcases x with ⟨name,ty⟩
    exact ⟨name,ty,rfl,by simpa [e,eq_comm] using slot⟩

private theorem simple_args (id op c p h xs) : arguments .simple id op c p h xs = xs := by
  simp [arguments,simple_children]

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

-- Constructor membership fixes the branch ordinal in all three
-- eliminators. This computes stepBy for its given comparison key.
-- Only exact indices give a directed data step without conversion.
theorem contractAt {s : Family} {key : List Raw → List Raw} {i c xs is}
    (distinct : (s.ctors.map Prod.fst).Nodup)
    (slot : s.ctors[i]? = some c)
    (arity : List.length xs = (telescope c.2).1.length)
    (same : key is = key (indicesAt c xs))
    (m : Rule) (op : Nat) (p h : Raw) :
    let branch := arm m s.id s.indices.length
    ∃ method, Eliminators.project h i (s.ctors.map branch) = some (method,branch c) ∧
      stepBy key s m op
        (.app (.app (apps (.atom op) ([p] ++ is)) (apps (.atom c.1) xs)) h) =
        some (apps method (arguments m s.id op c p h xs)) := by
  have position : s.ctors.findIdx (fun a => a.1 == c.1) = i := by
    obtain ⟨bound,atI⟩ := List.getElem?_eq_some_iff.mp slot
    apply (List.findIdx_eq bound).mpr
    refine ⟨by simp [atI],?_⟩
    intro j lt
    have different := List.pairwise_iff_getElem.mp distinct j i
      (by simp; omega) (by simpa using bound) lt
    simp [atI] at different
    exact beq_eq_false_iff_ne.mpr different
  let branch := arm m s.id s.indices.length
  have hit : (s.ctors.map branch)[i]? = some (branch c) := by
    rw [List.getElem?_map,slot]; rfl
  obtain ⟨method,projected⟩ := Eliminators.projected hit h
  refine ⟨method,projected,?_⟩
  simp [stepBy,spine_apps,spine,guard]
  rw [position,slot,projected]
  simp [arity,same]

theorem DataBlock.contract {d : DataBlock} {i c xs is}
    (slot : d.family.ctors[i]? = some c)
    (arity : List.length xs = (telescope c.2).1.length)
    (same : List.map indexKey is = (indicesAt c xs).map indexKey)
    (m : Rule) (op : Nat) (p h : Raw) :
    let branch := arm m d.family.id d.family.indices.length
    ∃ method, Eliminators.project h i (d.family.ctors.map branch) = some (method,branch c) ∧
      stepBy (List.map indexKey) d.family m op
        (.app (.app (apps (.atom op) ([p] ++ is)) (apps (.atom c.1) xs)) h) =
        some (apps method (arguments m d.family.id op c p h xs)) :=
  contractAt (key:=List.map indexKey) (List.nodup_cons.mp d.checkedCase.2.1).2
    slot arity same m op p h

theorem CaseRoot.progress {g : Graph} {d : DataBlock} (ready : CaseRoot g d) :
    ∃ rhs, g.caseStep d = some rhs := by
  obtain ⟨i,name,ty,xs,is,p,h,row,arity,same,root⟩ := ready
  let c := (objectKey (d.first+i),ty.dataRaw)
  have slot : d.family.ctors[i]? = some c := (d.constructorAt row).1
  obtain ⟨method,_,step⟩ := DataBlock.contract slot arity same .simple (objectKey d.caseSlot) p h
  rw [Graph.caseStep,root,Option.bind_some]
  refine ⟨apps method (arguments .simple d.family.id (objectKey d.caseSlot) c p h xs),?_⟩
  simp only [DataBlock.fire,apps,List.foldl_append,List.foldl_cons,List.foldl_nil] at step ⊢
  exact step

-- Keep the actual handler, constructor and projected method. The input
-- budget and operand flows remain parameters, as in checked_step.
def CaseAt (s : Header) (g : Graph) (d : DataBlock) (rhs : Raw)
    (fuel := 256) (k := g.root) : Prop :=
  (∃ op, g.code op = some (.global d.caseSlot)) ∧
  s.objects[d.caseSlot]? = some (d.name ++ "_case",d.caseType) ∧
  ∃ (i : Nat) (name : String) (ty : Form) (p h : Raw) (xs is : List Raw) (method : Raw),
    let c := (objectKey (d.first+i),ty.dataRaw)
    let js := indicesAt c xs
    let subject := apps (.atom c.1) xs
    let branch := arm .simple d.family.id d.family.indices.length c
    let redex := fun ks => apps (.atom (objectKey d.caseSlot)) ([p] ++ ks ++ [subject,h])
    g.expand fuel k = some (redex is) ∧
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

theorem Graph.case_at_node {s : Header} {g : Graph} {d rhs fuel k lhs} (mem : d ∈ s.data)
    (got : g.expand fuel k = some lhs) (reduced : d.fire lhs = some rhs) :
    CaseAt s g d rhs fuel k := by
  obtain ⟨i,c,p,h,xs,method,is,slot,arity,rfl,m,same,canonical,chosen,out,subject,len,
    result,converted,_,used⟩ := checked_conversion d.valid_products reduced
  obtain ⟨name,ty,row,rfl⟩ := actual_slot slot
  have reg := s.history.slots d mem
  simp only [simple_args] at out len result
  refine ⟨?_,reg.caseAt,i,name,ty,p,h,xs,is,method,got,m.trans d.indexCount,same,
    CaseReduction.of_step same (.data (case_present s.history.order mem) canonical),?_,?_,row,
    reg.ctorAt row,arity,chosen,out,subject,(converted _).1,len,?_,used⟩
  · apply Graph.origin (d:=0) got
    exact in_apps.mpr (.inl (by simp [refs]))
  · intro earlier next later split old
    have prefixOK : History s.objects (earlier ++ next::later) := split ▸ s.history
    exact ⟨prefixOK.ordered,CaseReduction.of_step same (.data (prefixOK.prior_case old) canonical)⟩
  · apply Graph.origin (d:=0) got
    refine in_apps.mpr (.inr ⟨apps (.atom (objectKey (d.first+i))) xs,by simp,?_⟩)
    exact in_apps.mpr (.inl (by simp [refs]))
  · have n := congrArg List.length same
    simp only [List.length_map,m] at n
    rw [result,d.exactCase,result_at (s:=d.family) (m:=.simple) rfl _ _ _ _ n.symm,
      result_at (s:=d.family) (m:=.simple) rfl _ _ _ _ m]
    rfl

theorem Graph.case_at {s : Header} {g : Graph} {d rhs} (mem : d ∈ s.data)
    (found : g.caseStep d = some rhs) : CaseAt s g d rhs := by
  obtain ⟨lhs,got,reduced⟩ := Option.bind_eq_some_iff.mp found
  exact g.case_at_node mem got reduced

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
-- the erased index. Only the graph reader uses the arithmetic key.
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

#print axioms indexKey_read
#print axioms Graph.expand_lam
#print axioms contractAt
#print axioms DataBlock.contract
#print axioms Graph.origin
#print axioms CaseRoot.progress
#print axioms Graph.case_at
#print axioms linked_step
end No.EventText
