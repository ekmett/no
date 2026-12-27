import EventAssignment

/- The V2 reader uses the registered natural-to-integer primitive
   after every ordinary and generated object. Its sole argument is
   linear. Source order and case-family ordinals do not change. -/
namespace No.EventText
set_option autoImplicit false

def widenForm := Form.arr false .one (.atom 0) (.atom 1)

def Header.widenKey (h : Header) := h.objects.length + h.projections.length

def reserved (h : Header) :=
  h.name ≠ "of_nat" ∧ h.atoms.take 2 = ["nat","int"] ∧ "of_nat" ∉ h.atoms ∧
    "of_nat" ∉ h.families.map Prod.fst ∧ "of_nat" ∉ h.objects.map Prod.fst ∧
    "of_nat" ∉ h.projections.map Prod.fst ∧ h.metadata["of_nat"]? = none

instance (h : Header) : Decidable (reserved h) := by unfold reserved; infer_instance

private def added (h : Header) := h.projections ++ [("of_nat",widenForm)]

private theorem retained {os ds} (ok : History os ds) (more : Objects) :
    History (os ++ more) ds := by
  refine ⟨?_,ok.order⟩
  intro d mem
  have installed := ok.slots d mem
  constructor
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp installed.caseAt).choose]
    exact installed.caseAt
  · intro i c hit
    have known := installed.ctorAt hit
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp known).choose]
    exact known

-- Computing projections can be expensive. A graph of source objects
-- never forces this table, and one scan shares the primitive lookup.
private def active (h : Header) (g : Graph) : Bool :=
  let count := h.objects.length
  (g.objects.any (fun i => decide (count ≤ i))) && g.objects.contains h.widenKey

@[simp] private theorem active_eq (h : Header) (g : Graph) :
    active h g = g.objects.contains h.widenKey := by
  by_cases use : h.widenKey ∈ g.objects
  · have someKey : g.objects.any (fun i => decide (h.objects.length ≤ i)) :=
      List.any_eq_true.mpr ⟨_,use,by simp [Header.widenKey]⟩
    simp [active,use,someKey]
  simp [active,use]

def Header.withExtras (h : Header) (g : Graph) : Header :=
  if active h g then
    {h with objects := h.objects ++ added h, history := retained h.history _}
  else h

-- The source alone enables the extra symbol. Once enabled, a bad
-- declaration is an error. The old decoder cannot reinterpret it.
private def eventCell (source : Header) : CellReader :=
  let key := Thunk.mk fun _ => if reserved source then some source.widenKey else none
  fun h metadata cells fields =>
    match fields with
    | "const" :: "of_nat" :: more =>
      match key.get with
      | none => cell h metadata cells fields
      | some k => do
        let [x] := more | failure
        let i ← number x
        let .ty t := (← cells[i]?).ordinary | failure
        guard (t = widenForm ∧ metadata["of_nat"]? = none)
        return ⟨.code (.global k),[i+1],1,1⟩
    | _ => cell h metadata cells fields

-- A declaration is shared by address, even if used several times.
-- Its indexed interpretation includes all preceding projection slots.
def eventGraph (h : Header) (dag : String) : Option Graph := do
  let (cells,t,indexed) ← readCells h dag (eventCell h)
  let g := EventText.project cells t indexed
  let used := active h g
  guard (used → reserved h ∧ g.objects.count h.widenKey = 1 ∧ g.objects.all (· ≤ h.widenKey))
  return {g with indexed := indexed || used}

theorem eventGraph_rows {h dag g} (ok : eventGraph h dag = some g) :
    ∃ lines, tableBody "NO-LF-1" dag 262144 = some lines := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,input,_⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨_,input⟩

theorem Header.withExtras_slots {h dag g} (ok : eventGraph h dag = some g) :
    (h.withExtras g).objects ++ (h.withExtras g).extra g =
      (h.objects ++ h.extra g) ++ (if g.objects.contains h.widenKey then [("of_nat",widenForm)] else []) := by
  by_cases hit : h.widenKey ∈ g.objects
  · have active : g.objects.any (fun i => decide (h.objects.length ≤ i)) :=
      List.any_eq_true.mpr ⟨_,hit,by simp [widenKey]⟩
    have last : ∀ i ∈ g.objects, i ≤ h.widenKey := by
      simp [eventGraph,guard,Option.bind_eq_some_iff] at ok
      rcases ok with ⟨_,_,⟨_,chk,rfl⟩|⟨_,chk,rfl⟩⟩ <;> exact (chk hit).2.2
    have none : (h.withExtras g).extra g = [] := by
      unfold extra
      rw [if_neg]
      simp only [List.any_eq_true,decide_eq_true_eq,not_exists,not_and]
      intro i mem
      have le := last i mem
      simp [withExtras,hit,added]
      unfold widenKey at le
      omega
    rw [none]
    simp [withExtras,hit,added,extra,active]
  · simp [withExtras,hit]

private theorem loop_transfer {α β : Type} {xs : List α} {s out : β}
    {f g : α → β → Option (ForInStep β)}
    (hit : forIn xs s f = some out)
    (step : ∀ x ∈ xs, ∀ b z, f x b = some z → g x b = some z) : forIn xs s g = some out := by
  induction xs generalizing s with
  | nil => exact hit
  | cons x xs ih =>
    rw [List.forIn_cons] at hit ⊢
    obtain ⟨u,tick,more⟩ := Option.bind_eq_some_iff.mp hit
    rw [step x List.mem_cons_self s u tick]
    cases u with
    | done => exact more
    | yield => exact ih more (fun y mem => step y (List.mem_cons_of_mem x mem))

private theorem cells_transfer {h dag result} {f g : CellReader}
    (read : readCells h dag f = some result)
    (step : ∀ ls, tableBody "NO-LF-1" dag 262144 = some ls → ∀ l ∈ ls,
      ∀ m a c, f h m a (l.splitOn " ") = some c → g h m a (l.splitOn " ") = some c) :
    readCells h dag g = some result := by
  unfold readCells at read ⊢
  obtain ⟨lines,input,read⟩ := Option.bind_eq_some_iff.mp read
  rw [input]
  simp only [Option.bind_eq_bind,Option.bind_some]
  split at read <;> try contradiction
  rename_i footer body shape
  split at read <;> try contradiction
  obtain ⟨u,ok,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨state,ran,done⟩ := Option.bind_eq_some_iff.mp read
  refine Option.bind_eq_some_iff.mpr ⟨u,ok,Option.bind_eq_some_iff.mpr ⟨state,loop_transfer ran ?_,done⟩⟩
  intro x mem b z tick
  have inside : x ∈ lines := by
    rw [← List.mem_reverse,shape]
    exact List.mem_cons_of_mem _ (List.mem_reverse.mp mem)
  dsimp only at tick ⊢
  obtain ⟨w,first,tick⟩ := Option.bind_eq_some_iff.mp tick
  obtain ⟨c,found,last⟩ := Option.bind_eq_some_iff.mp tick
  exact Option.bind_eq_some_iff.mpr ⟨w,first,
    Option.bind_eq_some_iff.mpr ⟨c,step lines input x inside _ _ _ found,last⟩⟩

private theorem same_cell {h m a l c}
    (ok : cell h m a l = some c) : eventCell h h m a l = some c := by
  unfold eventCell
  split
  · by_cases fresh : reserved h
    · rcases cell_const_source ok with bad|bad|bad|bad <;> simp_all [reserved]
    · simp [Thunk.get,fresh,ok]
  · exact ok

theorem eventGraph_legacy {h dag g} (ok : readGraph h dag = some g) :
    eventGraph h dag = some g ∧ h.withExtras g = h := by
  have unused : h.widenKey ∉ g.objects :=
    fun used => Nat.lt_irrefl _ (read_global_bound ok used)
  obtain ⟨⟨cs,t,flag⟩,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  have result := cells_transfer (g:=eventCell h) read (fun _ _ _ _ _ _ _ => same_cell)
  constructor
  · simp [eventGraph,result,unused,guard]
    rfl
  · simp [Header.withExtras,unused]

#print axioms eventGraph_legacy

private theorem widening_row {h metadata cells more out} (enabled : reserved h)
    (ok : eventCell h h metadata cells ("const" :: "of_nat" :: more) = some out) :
    ∃ i d, more = [toString i] ∧ cells[i]? = some d ∧ d.ordinary = .ty widenForm ∧
      metadata["of_nat"]? = none ∧ out = ⟨.code (.global h.widenKey),[i+1],1,1⟩ := by
  simp [eventCell,Thunk.get,enabled] at ok
  split at ok <;> try contradiction
  obtain ⟨i,digits,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,slot,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i t form
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨rfl,metaOk⟩,rfl⟩ := ok
  simp [number,guard,Option.bind_eq_some_iff] at digits
  exact ⟨i,d,by rw [digits.2.2],slot,form,by simpa using metaOk,rfl⟩

#print axioms widening_row

-- A widening row has no term children. Its declaration edge stays
-- in the postorder table, exactly as for ordinary globals.
theorem eventGraph_ranked {h dag g} (ok : eventGraph h dag = some g) : RankedGraph g := by
  obtain ⟨⟨cs,t,indexed⟩,read,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,endEq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj endEq
  apply ranked_globals read _ (indexed || active h (EventText.project cs t indexed))
  intro m a l c seen
  by_cases enabled : reserved h
  · unfold eventCell at seen
    split at seen
    · rename_i more
      have hit := widening_row (metadata:=m) (cells:=a) (more:=more) (out:=c) enabled seen
      obtain ⟨_,_,_,_,_,_,node⟩ := hit
      exact .inr ⟨_,_,node⟩
    · exact .inl seen
  · left
    unfold eventCell at seen
    split at seen
    · simpa [Thunk.get,enabled] using seen
    exact seen

#print axioms eventGraph_ranked

-- Widening must come from a canonical declaration in the actual graph.
-- If it were absent, the ordinary decoder could perform the same scan
-- and the fresh address would be unreachable.
theorem eventGraph_widen {h dag g} (ok : eventGraph h dag = some g)
    (used : h.widenKey ∈ g.objects) :
    reserved h ∧ g.objects.count h.widenKey = 1 ∧ g.indexed ∧
      ∃ lines, tableBody "NO-LF-1" dag 262144 = some lines ∧
        ∃ line ∈ lines, ∃ i : Nat, line.splitOn " " = ["const","of_nat",toString i] := by
  obtain ⟨⟨cs,t,indexed⟩,read,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,good,endEq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj endEq
  change h.widenKey ∈ (EventText.project cs t indexed).objects at used
  simp [guard,used] at good
  refine ⟨good.1,good.2.1,?_,?_⟩
  · change (indexed || active h (EventText.project cs t indexed)) = true
    simp [used]
  apply Classical.byContradiction
  intro absent
  have prior : readCells h dag = some (cs,t,indexed) := by
    apply cells_transfer read
    intro lines table line mem m a c seen
    unfold eventCell at seen
    split at seen
    · rename_i more same
      rw [same] at seen
      obtain ⟨i,_,valid,_⟩ :=
        widening_row (metadata:=m) (cells:=a) (more:=more) (out:=c) good.1 seen
      exact False.elim (absent ⟨lines,table,line,mem,i,by rw [same,valid]⟩)
    · exact seen
  have graph : readGraph h dag = some (EventText.project cs t indexed) := by
    simp [readGraph,prior]
  exact Nat.lt_irrefl h.widenKey (read_global_bound graph used)

#print axioms eventGraph_widen
end No.EventText

namespace No.EventV2
set_option autoImplicit false
open EventProof (Judgment fromRows)
open Record

def interpret (h : EventText.Header) (dag : String) : Option Judgment := do
  let g ← EventText.eventGraph h dag
  EventProof.onGraph (h.withExtras g) g

def statement (h : EventText.Header) (dag : String) : Option IndexEvents.Statement := do
  let g ← EventText.eventGraph h dag
  IndexEvents.model (h.withExtras g) g

def validate (rows dag source : String) : Bool :=
  (do
    let s ← statement (← EventText.header source) dag
    IndexEvents.consume s rows (fun _ _ _ => ()) ()).isSome

theorem validate_witness (rows dag source : String) :
    validate rows dag source =
      (do let s ← statement (← EventText.header source) dag
          IndexEvents.witness s rows).isSome := by
  cases h : EventText.header source with
  | none => simp [validate,h]
  | some h₁ => cases e : statement h₁ dag <;> simp [validate,h,e,IndexEvents.consume_erased]

abbrev obligation := EventProof.Build.obligation interpret
abbrev planText := EventProof.Build.planText interpret
abbrev stage := EventProof.Build.stage interpret
abbrev valuesText := EventProof.Build.valuesText interpret
abbrev linkText := EventProof.Build.linkText interpret

theorem interpreted {h dag j} (ok : interpret h dag = some j) :
    j.statement = statement h dag ∧ ∃ g, EventText.eventGraph h dag = some g ∧
      EventText.manifest (h.withExtras g) g = some j.payload := by
  obtain ⟨g,hg,read⟩ := Option.bind_eq_some_iff.mp ok
  have spec := EventProof.onGraph_ok read
  exact ⟨by simpa [statement,hg] using spec.1,g,hg,spec.2⟩

theorem emitted {dag source tape} (ok : planText dag source = some tape) :
    ∃ h j, EventText.header source = some h ∧ interpret h dag = some j ∧
      tape = Compare.render (j.tape dag) ∧ TextRecord.decodePlan tape = some (j.tape dag) :=
  EventProof.Build.emitted interpret ok

theorem stage_plan (dag source : String) :
    (stage dag source).map Prod.fst = planText dag source :=
  EventProof.Build.stage_plan interpret dag source

theorem stage_values (dag source rows : String) :
    (stage dag source).bind (fun prepared => prepared.2 rows) = valuesText rows dag source :=
  EventProof.Build.stage_values interpret dag source rows

theorem produced {rows dag source record} (ok : valuesText rows dag source = some record) :
    ∃ tape, planText dag source = some tape ∧ linkText dag source tape record = true :=
  EventProof.Build.produced interpret ok

theorem values_evidence {rows dag source record} (ok : valuesText rows dag source = some record) :
    ∃ h s j inputs, EventText.header source = some h ∧ statement h dag = some s ∧
      interpret h dag = some j ∧ IndexEvents.witness s rows = some inputs ∧
      Boundary.record (j.tape dag) record = some inputs ∧
      Record.check (j.tape dag) inputs = true ∧ j.valid :=
  EventProof.Build.values_evidence interpret statement (fun _ _ _ h => (interpreted h).1) ok

theorem linked_manifest {dag source tape record} (ok : linkText dag source tape record = true) :
    ∃ h g j, EventText.header source = some h ∧ EventText.eventGraph h dag = some g ∧
      interpret h dag = some j ∧ EventText.manifest (h.withExtras g) g = some j.payload ∧
      TextRecord.decodePlan tape = some (j.tape dag) ∧ j.valid := by
  obtain ⟨h,j,_,hs,hj,read,_,_,valid⟩ := EventProof.Build.text_evidence interpret ok
  obtain ⟨g,graph,bound⟩ := (interpreted hj).2
  exact ⟨h,g,j,hs,graph,hj,bound,read,valid⟩

theorem plan_unique {dag source text p xs ys}
    (built : planText dag source = some text) (decoded : TextRecord.decodePlan text = some p)
    (left : Record.check p xs) (right : Record.check p ys) : xs = ys := by
  obtain ⟨_,j,_,_,_,exactPlan⟩ := emitted built
  cases Option.some.inj (decoded.symm.trans exactPlan)
  exact (j.assignment_eq left).trans (j.assignment_eq right).symm

#print axioms linked_manifest
#print axioms values_evidence
#print axioms plan_unique
end No.EventV2
