import EventProof
import EliminatorUsage

/- A principal simple case on the checked graph. Interpret each object
   constant by its slot in the same header that supplied its type.
   Restrict this step to saturated, syntactically matching indices. -/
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
  have noCalls : children .simple id c = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro row mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  simp [arguments,noCalls]

def Graph.caseStep (g : Graph) (d : DataBlock) : Option Raw := do
  let lhs ← g.expand 256 g.root
  step d.family .simple (objectKey d.caseSlot) lhs

-- Recognition asks only for the source constructor, exact index spine
-- and field arity. It does not assume the branch projection succeeds.
def CaseRoot (g : Graph) (d : DataBlock) : Prop :=
  ∃ (i : Nat) (name : String) (ty : Form) (xs : List Raw) (p h : Raw),
    let c := (objectKey (d.first+i),ty.dataRaw)
    d.ctors[i]? = some (name,ty) ∧ xs.length = (telescope ty.dataRaw).1.length ∧
    g.expand 256 g.root = some (apps (.atom (objectKey d.caseSlot))
      ([p] ++ indicesAt c xs ++ [apps (.atom c.1) xs,h]))

theorem CaseRoot.progress {g : Graph} {d : DataBlock} (ready : CaseRoot g d) :
    ∃ rhs, g.caseStep d = some rhs := by
  obtain ⟨i,name,ty,xs,p,h,row,arity,root⟩ := ready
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
  simp [Graph.caseStep,root,step,spine_apps,spine,guard]
  rw [position,slot,projected]
  simp [c,arity]

-- Keep the actual handler, constructor and projected method. The input
-- budget and operand flows remain parameters, as in checked_step.
def CaseAt (s : Header) (g : Graph) (d : DataBlock) (rhs : Raw) : Prop :=
  (∃ op, g.code op = some (.global d.caseSlot)) ∧
  s.objects[d.caseSlot]? = some (d.name ++ "_case",d.caseType) ∧
  ∃ (lhs : Raw) (i : Nat) (name : String) (ty : Form) (p h : Raw) (xs : List Raw) (method : Raw),
    let c := (objectKey (d.first+i),ty.dataRaw)
    let is := indicesAt c xs
    let subject := apps (.atom c.1) xs
    let branch := arm .simple d.family.id d.family.indices.length c
    g.expand 256 g.root = some lhs ∧
    Forward (installed s.data) lhs rhs ∧
    (∀ earlier next later, s.data = earlier ++ next::later → d ∈ earlier →
      Ordered (prior earlier next) next.family.id ∧ Forward (prior earlier next) lhs rhs) ∧
    (∃ con, g.code con = some (.global (d.first+i))) ∧
    d.ctors[i]? = some (name,ty) ∧ s.objects[d.first+i]? = some (name,ty) ∧
    xs.length = (telescope ty.dataRaw).1.length ∧
    lhs = apps (.atom (objectKey d.caseSlot)) ([p] ++ is ++ [subject,h]) ∧
    Eliminators.project h i (d.family.ctors.map (arm .simple d.family.id d.family.indices.length))
      = some (method,branch) ∧
    rhs = apps method xs ∧
    instantiate xs.reverse 0 (telescope ty.dataRaw).2 =
      instantiate (is.reverse ++ [p]) 0 d.family.subject ∧
    xs.length = (telescope branch).1.length ∧
    instantiate (xs.reverse ++ outer p is subject) 0 (telescope branch).2 =
      resultAt d.caseType.dataRaw p is subject h ∧
    ∀ flows algebra r rest, Usage.run (redexFlow .simple c flows algebra) r = some rest →
      Usage.run (reductFlow .simple d.family.id c flows algebra) r = some rest

theorem Graph.case_at {s : Header} {g : Graph} {d rhs} (mem : d ∈ s.data)
    (found : g.caseStep d = some rhs) : CaseAt s g d rhs := by
  obtain ⟨lhs,got,reduced⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨i,c,p,h,xs,method,slot,arity,left,chosen,out,subject,len,result,usage⟩ :=
    checked_step d.valid_products reduced
  obtain ⟨name,ty,row,rfl⟩ := actual_slot slot
  have reg := s.history.slots d mem
  simp only [simple_args,← d.exactCase] at out len result
  refine ⟨?_,reg.caseAt,lhs,i,name,ty,p,h,xs,method,got,
    .data (case_present s.history.order mem) reduced,?_,?_,row,reg.ctorAt row,arity,
    left,chosen,out,subject,len,result,usage⟩
  · apply Graph.origin (d:=0) got
    rw [left,in_apps]
    exact .inl (by simp [refs])
  · intro earlier next later split old
    have prefixOK : History s.objects (earlier ++ next::later) := split ▸ s.history
    exact ⟨prefixOK.ordered,.data (prefixOK.prior_case old) reduced⟩
  · apply Graph.origin (d:=0) got
    rw [left,in_apps]
    refine .inr ⟨apps (.atom (objectKey (d.first+i))) xs,by simp,?_⟩
    exact in_apps.mpr (.inl (by simp [refs]))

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

#print axioms Graph.origin
#print axioms CaseRoot.progress
#print axioms Graph.case_at
#print axioms linked_step
end No.EventText
