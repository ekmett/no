import SubjectTagSource
import SubjectCertificate

/- Verify the exact computed motive, branch order and subject on the
   full graph. An open result retains the selector. A numeral in the
   source requires a constructor and a justified ordinary case step. -/
namespace No.EventText.Subject.Tag
open Eliminators
open Explicit (Raw)
open IndexPositive (Address World)
open IndexPositive.Subject (Fields)

theorem selected {d : DataBlock} {labels : List Nat} {j k : Nat} {h : Header} {c xs is}
    (declared : d ∈ h.data) (count : labels.length = d.ctors.length)
    (slot : d.family.ctors[j]? = some c) (label : labels[j]? = some k)
    (arity : List.length xs = (telescope c.2).1.length)
    (same : List.map indexKey is = (indicesAt c xs).map indexKey) :
    ∃ exact, CaseReduction (installed h.data)
      (select d labels is (apps (.atom c.1) xs)) exact (.num k) := by
  let arms := branches d labels
  let op := objectKey d.caseSlot
  obtain ⟨fn,pick,step⟩ := DataBlock.contract slot arity same .simple op .nat (bundle arms)
  obtain ⟨exact,join,reduced⟩ := converted_forward (case_present h.history.order declared) step
  have len : d.family.ctors.length = labels.length := by
    simp [DataBlock.family,dataFamily,count]
  have size : (d.family.ctors.map (arm .simple d.family.id d.family.indices.length)).length =
      arms.length := by simp [arms,branches,List.length_zip,len]
  have tag : arms[j]? = some (closeLams xs.length (.num k)) := by
    rw [arity]
    simp only [arms,branches,List.getElem?_map,paired slot label]
    rfl
  have method := bundle_projection size pick tag (Forward.refl (p:=installed h.data))
  refine ⟨exact,?_,.trans reduced ?_⟩
  · simpa only [select,selectorCall,apps,List.foldl_append,List.foldl_cons,List.foldl_nil] using join
  · rw [show arguments .simple d.family.id op c .nat (bundle arms) xs = xs by
      simp [arguments,simple_children]]
    exact .trans (applied method xs) ((CoreReduct.beta_parallel xs (.num k)).2 _)

#print axioms selected
private theorem contextual {env a b} (pred : Nat) (scope : Telescope) (h : Forward env a b) :
    Forward env (products scope (.app (.atom pred) a)) (products scope (.app (.atom pred) b)) := by
  induction scope with
  | nil => exact .app .refl h
  | cons _ _ ih => exact .pi .refl ih

variable {s : Source} {indices : List Raw} {x : Raw}

theorem Conclusion.reduces (ok : Conclusion s indices x) :
    ∃ exact, CaseReduction (installed s.h.data) (s.written indices x) exact s.goal := by
  cases ok with
  | openTerm eq => rw [eq]; exact ⟨_,⟨_,.refl,.refl⟩,.refl⟩
  | tag slot entry value arity same eq =>
    have mem : s.d ∈ s.h.data := by simp [s.only]
    obtain ⟨_,⟨_,before,after⟩,last⟩ := selected mem s.count slot entry arity same
    rw [value,eq]
    exact ⟨_,⟨_,contextual _ _ before,contextual _ _ after⟩,contextual _ _ last⟩

theorem Conclusion.value (ok : Conclusion s indices x) {j : Nat} {xs}
    (head : x = apps (.atom (objectKey (s.d.first+j))) xs)
    (i : Address) (fields : Fields) :
    s.goal = s.written indices x ∨
      s.goal = s.result (compute s.d s.labels i (.node s.d.family.id (s.d.first+j) fields)) := by
  cases ok with
  | openTerm eq => exact .inl eq
  | @tag k c n ys slot entry actual _ _ eq =>
    obtain ⟨_,_,_,rfl⟩ := actual_slot slot
    have same := congrArg (fun t => (spine t).1) (head.symm.trans actual)
    simp [spine_apps,spine,objectKey] at same
    have id : j = k := by omega
    subst j
    rw [compute_node entry]
    exact .inr eq

private theorem numeral (env : List Raw) (k n a : Nat) :
    instantiate env k (closeLams n (.num a)) = closeLams n (.num a) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [closeLams,instantiate,ih]

private theorem fixed_bundle (env : List Raw) (ys : List Raw)
    (all : ∀ y ∈ ys, instantiate env 0 y = y) :
    instantiate env 0 (bundle ys) = bundle ys := by
  induction ys with
  | nil => rfl
  | cons t ys ih =>
    have head := all t (by simp)
    have tail := ih (fun y h => all y (List.mem_cons_of_mem t h))
    cases ys with
    | nil => exact head
    | cons y ys => rw [bundle,instantiate,head,tail]

private theorem fixed_tags (d : DataBlock) (labels : List Nat) (env : List Raw) :
    instantiate env 0 (bundle (branches d labels)) = bundle (branches d labels) := by
  apply fixed_bundle
  intro y mem
  obtain ⟨⟨c,k⟩,_,rfl⟩ := List.mem_map.mp mem
  exact numeral ..

theorem result_at {h : Header} {d : DataBlock} {mode : Rule} (env : Prefix)
    (labels : List Nat) (xs : List Raw) (x methods : Raw)
    (dep : mode = .dependent ∨ mode = .induction) (arity : xs.length = d.params.length) :
    Forward env (resultAt (generated d.family mode) (motive h d labels) xs x methods)
      (.app (.atom (predicateKey h)) (select d labels xs x)) := by
  rw [Eliminators.result_at (s:=d.family) (m:=mode) rfl _ _ _ _ (arity.trans d.indexCount.symm),
    Eliminators.conclusion,if_neg (by rcases dep with rfl | rfl <;> decide)]
  let args := xs ++ [x]
  have len : args.length = d.params.length + 1 := by simp [args,arity]
  have beta := (CoreReduct.beta_parallel args
    (.app (.atom (predicateKey h)) (select d labels (variables d.params.length 1) (.var 0)))).2 env
  have vars := instantiate_variables xs [x] []
  simp only [List.append_nil,List.length_cons,List.length_nil,List.cons_append,List.nil_append] at vars
  rw [arity] at vars
  have lift : instantiate args.reverse 0 (.app (.atom (predicateKey h))
      (select d labels (variables d.params.length 1) (.var 0))) =
      .app (.atom (predicateKey h)) (select d labels xs x) := by
    simp [args,select,selectorCall,instantiate,instantiate_apps,vars,fixed_tags,Eliminators.read]
  rw [lift] at beta
  rw [motive,←len]
  simpa only [args,apps,List.foldl_append,List.foldl_cons,List.foldl_nil] using beta

private theorem through {env a b} (step : Forward env a b) (scope : Telescope) :
    Forward env (products scope a) (products scope b) := by
  induction scope with
  | nil => exact step
  | cons _ _ ih => exact .pi .refl ih

theorem Request.exact_result {g dag} (r : Request s g) (hit : read s.h s.extra dag = some g) :
    ∃ row ∈ g.declarations, row.name = s.d.operatorName s.mode ∧
      generatedSymbol s.d s.mode (operatorKey s.h s.extra s.d s.mode) = some row.symbol ∧
      ∃ exact, CaseReduction (installed s.h.data)
        (products s.scope (resultAt row.symbol.ty (motive s.h s.d s.labels) r.indices r.subject
          (bundle (s.rows.map fun g => .atom g.key)))) exact s.goal := by
  obtain ⟨_,_,_,row,_,mem,name,facts⟩ := read_registered hit r.aligned.2.2.2.2.2.1
  obtain ⟨table,env,found⟩ := facts.registered
  rw [name] at found
  have op := operator_exact env s.only s.dependent found
  obtain ⟨_,same,_⟩ := generated_exact op
  obtain ⟨exact,⟨mid,left,right⟩,last⟩ := r.result.reduces
  refine ⟨row,mem,name,op,exact,⟨mid,?_,right⟩,last⟩
  rw [same]
  exact .trans (through (result_at _ _ _ _ _ s.dependent r.arity) _) left

def MethodAt (s : Source) (g : Graph) (j : Nat) (f : Form) (k : Nat) (row : Declaration) :=
  row ∈ g.declarations ∧ s.labels[j]? = some k ∧
    ∃ e, s.extra[j+1]? = some e ∧ row.name = e.name ∧ row.symbol = e.symbol ∧
      e.key = methodKey s.h j ∧ e.ty = methodType s.h s.d s.mode s.labels (objectKey (s.d.first+j),f.dataRaw) k

def Premises (s : Source) (g : Graph) (W : World) (Q : Nat → Prop) :=
  ∀ (j : Nat) name f a k row, s.d.ctors[j]? = some (name,f) → IndexEvents.readTy [] f = some a →
    MethodAt s g j f k row → ∀ ρ δ μ,
      Method s.d W s.mode s.labels Q a k ρ δ μ

variable {g : Graph} {W : World} {Q : Nat → Prop}

theorem Request.methodAt (r : Request s g) {j name f}
    (hit : s.d.ctors[j]? = some (name,f)) : ∃ k row, MethodAt s g j f k row := by
  obtain ⟨e,k,entry,tag,key,ty⟩ := s.method_at hit
  obtain ⟨row,mem,decl,sym⟩ := r.aligned.2.2.2.2.2.2 e (List.mem_of_getElem? entry)
  exact ⟨k,row,mem,tag,e,entry,decl,sym,key,ty⟩

theorem Request.premises (r : Request s g) : Premises s g W Q ↔ MethodsAt s.d W s.mode s.labels Q := by
  refine ⟨?_,fun arms j name f a k _ hit ty row => arms j name f a k hit ty row.2.1⟩
  intro arms j name f a k hit ty entry
  obtain ⟨_,row,present⟩ := r.methodAt hit
  cases Option.some.inj (entry.symm.trans present.2.1)
  exact arms _ _ _ _ _ _ hit ty present

-- Charge a motive using the actual first binder of the generated
-- product. The tag selector may discard a linear field only here.
def withMotive (ty : Raw) (motiveFlow live : Usage.Flow) : Usage.Flow :=
  match ty with
  | .pi q _ _ => .seq (Quantitative.arg q motiveFlow) live
  | _ => .blocked

private theorem product_end (scope : Telescope) (p a : Raw) :
    telescope (products scope (.app p a)) = (scope,.app p a) := by
  induction scope with
  | nil => rfl
  | cons v _ ih => exact congrArg (fun t => (v :: t.1,t.2)) ih

theorem MethodAt.signature {j f k row} (atRow : MethodAt s g j f k row) :
    telescope row.symbol.ty =
      (domains s.h s.d s.mode s.labels (objectKey (s.d.first+j),f.dataRaw),
       .app (.atom (predicateKey s.h)) (.num k)) := by
  obtain ⟨_,_,e,_,_,sym,_,ty⟩ := atRow
  rw [sym]
  change telescope e.ty = _
  rw [ty,methodType,product_end]

-- The method retains the entire generated grade sequence. Applying
-- the constructor charges the original fields, while the branch
-- routes a recursive field's charge to its corresponding hypothesis.
theorem MethodAt.usage {j name f k row} (atRow : MethodAt s g j f k row)
    (hit : s.d.ctors[j]? = some (name,f)) :
    s.d.family.ctors[j]? = some (objectKey (s.d.first+j),f.dataRaw) ∧
    let c := (objectKey (s.d.first+j),f.dataRaw)
    (telescope row.symbol.ty).1 = domains s.h s.d s.mode s.labels c ∧
    (telescope row.symbol.ty).1.map Prod.fst =
      (telescope (arm s.mode s.d.family.id s.d.params.length c)).1.map Prod.fst ∧
    ∀ motiveFlow flows algebra,
      let fields := chain ((telescope c.2).1.zipIdx.map (original flows))
      let live := Usage.Flow.seq fields (Quantitative.arg (handlerGrade s.mode) algebra)
      let total := withMotive (generated s.d.family s.mode) motiveFlow live
      Usage.run total = Usage.run (redexFlow s.mode c flows algebra) ∧
      ∀ r rest, Usage.run total r = some rest →
        Usage.run (reductFlow s.mode s.d.family.id c flows algebra) r = some rest := by
  let c := (objectKey (s.d.first+j),f.dataRaw)
  have exact := congrArg Prod.fst atRow.signature
  obtain ⟨slot,accepted⟩ := s.d.constructorAt hit
  refine ⟨slot,exact,?_,fun _ _ _ => ⟨rfl,fun _ _ paid => preserve_usage _ paid⟩⟩
  have fields := (branch_target (c:=c) accepted s.mode).1
  change _ = (telescope (arm _ _ _ c)).1.map Prod.fst
  rw [exact,fields]
  simp only [domains,List.map_append,List.map_map]
  rfl

theorem MethodAt.grades {j name f k row} (atRow : MethodAt s g j f k row)
    (hit : s.d.ctors[j]? = some (name,f)) :
    ArmGrades s.d s.mode (objectKey (s.d.first+j),f.dataRaw) row.symbol.ty :=
  (atRow.usage hit).2.2.1

#print axioms MethodAt.grades
#print axioms MethodAt.usage

end No.EventText.Subject.Tag

namespace No.EventText.Subject
open Eliminators
open Explicit (Raw)

-- Both predicate forms use this same source slot and lexical scope.
theorem child_slot {d : DataBlock} {c m child}
    (valid : ctorOK d.family.id d.params.length c.2 = true)
    (mem : child ∈ children m d.family.id c) :
    child.indices.length = d.params.length ∧ (∀ x ∈ child.indices, Independent d.family.id child.level x) ∧
    ∃ a, (telescope c.2).1[child.level]? = some (child.grade,a) ∧
      direct d.family.id a = some child.indices := by
  obtain ⟨_,rm,chosen⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨⟨q,a⟩,i⟩,bi,rfl⟩ := List.mem_map.mp rm
  have ok : fieldOK d.family.id d.params.length i a = true := by
    simp only [ctorOK,Bool.and_eq_true,List.all_eq_true] at valid
    exact valid.2 _ bi
  cases m <;> cases e : direct d.family.id a <;> simp [splitField,e] at chosen
  subst child
  simp [fieldOK,e,indicesOK,List.all_eq_true,clean_iff] at ok
  have bound : i < (telescope c.2).1.length := by simpa using (List.mem_zipIdx bi).2.1
  have field : (telescope c.2).1[i]? = some (q,a) := by
    rw [List.getElem?_eq_getElem bound]
    simpa using (List.mem_zipIdx bi).2.2.symm
  exact ⟨ok.1,ok.2,a,field,e⟩

-- The index operands originally lived before their own child. Cross
-- all subsequent fields and the earlier hypotheses in the same
-- order in which the evaluator applies them.
theorem child_payload {d : DataBlock} {xs : List Raw} {child : Child} {x}
    (prior : List Raw) (field : xs[child.level]? = some x)
    (scope : ∀ y ∈ child.indices, Scoped child.level y) :
    let req := hypothesis d.params.length xs.length child prior.length
    (spine req.2).2.map (instantiate (prior.reverse ++ xs.reverse) 0) =
      childArgs xs child ++ [x] := by
  intro req
  let env := prior.reverse ++ xs.reverse
  let offset := xs.length + prior.length - child.level
  have bound := (List.getElem?_eq_some_iff.mp field).choose
  have under : (child.indices.map (lift offset 0)).map (instantiate env 0) =
      childArgs xs child := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t mem
    simpa only [env,offset,List.append_nil,List.length_reverse,Function.comp_apply] using
      field_prefix (xs:=xs) prior.reverse [] (Nat.le_of_lt bound) (scope t mem)
  have arg : instantiate env 0 (.var (offset-1)) = x := by
    have pos : offset - 1 - prior.reverse.length = xs.length - 1 - child.level := by
      simp only [offset,List.length_reverse]; omega
    have get : env[offset-1]? = some x := by
      unfold env
      rw [List.getElem?_append_right (by simp only [List.length_reverse,offset]; omega),pos]
      rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_reverse]
      simp only [show xs.length-1-(xs.length-1-child.level)=child.level by omega]
      simpa [List.getElem?_eq_getElem bound] using field
    simp [instantiate,Eliminators.read,get]
  have payload : (spine req.2).2 = (child.indices.map (lift offset 0) ++ [.var (offset-1)]) := by
    simp [req,hypothesis,spine,spine_apps,offset]
  rw [payload,List.map_append,List.map_singleton,under,arg]

#print axioms child_slot
#print axioms child_payload
end No.EventText.Subject

namespace No.EventText.Subject.Tag
open Eliminators
open Explicit (Raw)
open IndexPositive (Address World)
open IndexPositive.Subject (Fields)
variable {s : Source} {g : Graph} {W : World} {Q : Nat → Prop}

private theorem child_at {d : DataBlock} {m c i child}
    (located : (children m d.family.id c)[i]? = some child) (h labels) :
    (domains h d m labels c)[(telescope c.2).1.length+i]? =
      some (atChild h d labels (hypothesis d.params.length (telescope c.2).1.length child i)) := by
  unfold domains
  rw [List.getElem?_append_right (by simp)]
  simp [children] at located
  simp [List.getElem?_map,List.getElem?_zipIdx,located]

private theorem open_child {d : DataBlock} {xs : List Raw} {child : Child} {x}
    (h labels) (prior : List Raw) (field : xs[child.level]? = some x)
    (scope : ∀ y ∈ child.indices, Scoped child.level y) :
    let req := hypothesis d.params.length xs.length child prior.length
    instantiate (prior.reverse ++ xs.reverse) 0 (atChild h d labels req).2 =
      .app (.atom (predicateKey h)) (select d labels (childArgs xs child) x) := by
  intro req
  simp only [atChild,selectorCall,select,instantiate,instantiate_apps,List.map_append,
    List.map_cons,List.map_nil,fixed_tags]
  rw [show (spine req.2).2.map _ = _ from child_payload (d:=d) prior field scope]

-- The computed predicate in the actual hypothesis is the predicate
-- of the recursive call on precisely that child. The earlier
-- hypothesis arguments may be arbitrary open terms.
theorem MethodAt.hypothesis {j name f k row i child} (atRow : MethodAt s g j f k row)
    (hit : s.d.ctors[j]? = some (name,f)) {xs written : List Raw}
    (arity : xs.length = (telescope f.dataRaw).1.length)
    (len : written.length = s.d.params.length)
    (located : (children s.mode s.d.family.id (objectKey (s.d.first+j),f.dataRaw))[i]? = some child) :
    let c := (objectKey (s.d.first+j),f.dataRaw)
    let p := motive s.h s.d s.labels
    let op := operatorKey s.h s.extra s.d s.mode
    let algebra := bundle (s.rows.map fun g => Raw.atom g.key)
    let args := arguments s.mode s.d.family.id op c p algebra xs
    let bs := (telescope row.symbol.ty).1
    let js := childArgs xs child
    s.mode = .induction ∧ ∃ a x t,
      (telescope c.2).1[child.level]? = some (child.grade,a) ∧
      bs[child.level]? = some (.zero,a) ∧
      bs[xs.length+i]? = some (child.grade,t) ∧
      xs[child.level]? = some x ∧
      args[xs.length+i]? = some (apps (.atom op) ([p] ++ js ++ [x,algebra])) ∧
      ∀ prior : List Raw, prior.length = i →
        let requirement := instantiate (prior.reverse ++ xs.reverse) 0 t
        requirement = .app (.atom (predicateKey s.h)) (select s.d s.labels js x) ∧
        ∀ env, Forward env (resultAt (generated s.d.family s.mode) p js x algebra) requirement := by
  intro c p op algebra args bs js
  have mem : child ∈ children s.mode s.d.family.id c := List.mem_of_getElem? located
  obtain ⟨entry,equation,_⟩ := atRow.usage hit
  obtain ⟨width,scope,a,field,directAt⟩ := child_slot (s.d.constructorAt hit).2 mem
  obtain ⟨mode,x,_,value,_,_,call,_⟩ := calls_match s.d.valid_products
    (List.mem_of_getElem? entry) xs arity mem op p algebra written (len.trans s.d.indexCount.symm)
  have ghost : (domains s.h s.d s.mode s.labels c)[child.level]? = some (.zero,a) := by
    unfold domains
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp field).choose)]
    simp [List.getElem?_map,List.getElem?_zipIdx,field,splitField,directAt,mode]
  let ih := atChild s.h s.d s.labels
    (Eliminators.hypothesis s.d.params.length xs.length child i)
  refine ⟨mode,a,x,ih.2,field,?_,?_,value,?_,?_⟩
  · rwa [show bs = _ from equation]
  · rw [show bs = _ from equation]
    simpa only [ih,arity] using child_at (d:=s.d) located s.h s.labels
  · unfold args arguments
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map]
    rw [located,Option.map_some,call]
  · intro prior priorLen
    have exposed := open_child (d:=s.d) s.h s.labels prior value (fun y mem => (scope y mem).2)
    rw [priorLen] at exposed
    refine ⟨exposed,fun env => ?_⟩
    rw [show instantiate _ _ ih.2 = _ from exposed]
    exact result_at (h:=s.h) env s.labels js x algebra s.dependent (by simp [js,childArgs,width])

#print axioms MethodAt.hypothesis

-- Apply the generated branch to the constructor's actual fields and
-- its recursive calls. Its selector fires at this same constructor.
theorem MethodAt.principal {j name f k row} (atRow : MethodAt s g j f k row)
    (hit : s.d.ctors[j]? = some (name,f)) {xs written : List Raw}
    (arity : xs.length = (telescope f.dataRaw).1.length)
    (len : written.length = s.d.params.length) :
    let c := (objectKey (s.d.first+j),f.dataRaw)
    let p := motive s.h s.d s.labels
    let b := arm s.mode s.d.family.id s.d.family.indices.length c
    let op := operatorKey s.h s.extra s.d s.mode
    let handlers := bundle (s.rows.map fun g => Raw.atom g.key)
    let inputs := arguments s.mode s.d.family.id op c p handlers xs
    ∃ exact, CaseReduction (installed s.h.data)
      (instantiate (inputs.reverse ++ outer p written (apps (.atom c.1) xs)) 0 (telescope b).2)
      exact (instantiate inputs.reverse 0 (telescope row.symbol.ty).2) := by
  let c := (objectKey (s.d.first+j),f.dataRaw)
  let p := motive s.h s.d s.labels
  let kOp := operatorKey s.h s.extra s.d s.mode
  let handlers := bundle (s.rows.map fun g => Raw.atom g.key)
  have slot : s.d.family.ctors[j]? = some c := (s.d.constructorAt hit).1
  have tag := atRow.2.1
  have mem : s.d ∈ s.h.data := by simp [s.only]
  obtain ⟨_,_,count,eq⟩ := Eliminators.principal s.d.valid_products
    (List.mem_of_getElem? slot) s.mode kOp p handlers xs arity
  have applied := eq written (len.trans s.d.indexCount.symm)
  have beta := result_at (h:=s.h) (installed s.h.data) s.labels (indicesAt c xs)
      (apps (.atom c.1) xs) handlers s.dependent (count.trans s.d.indexCount)
  obtain ⟨exact,⟨mid,left,right⟩,last⟩ := selected mem s.count slot tag arity
      (is:=indicesAt c xs) rfl
  let inputs := arguments s.mode s.d.family.id kOp c p handlers xs
  change ∃ exact, CaseReduction _ (instantiate (inputs.reverse ++ outer p written
    (apps (.atom c.1) xs)) 0 (telescope (arm s.mode s.d.family.id s.d.family.indices.length c)).2)
    exact _
  rw [applied,atRow.signature]
  exact ⟨_,⟨_,.trans beta (.app .refl left),.app .refl right⟩,.app .refl last⟩

#print axioms MethodAt.principal

-- The installed case, the dependent operator, its actual supplied
-- method declarations, and the source result all share a single table.
theorem certified {text dag mode} (ok : accept text dag mode) :
    ∃ s g, source text mode = some s ∧ read s.h s.extra dag = some g ∧ s.mode = mode ∧
      Checked s.h s.extra dag g ∧ Roots s.h s.extra dag g ∧
      ∃ r : Request s g,
        (∃ row ∈ g.declarations, row.name = s.d.operatorName s.mode ∧
          generatedSymbol s.d s.mode (operatorKey s.h s.extra s.d s.mode) = some row.symbol ∧
          ∃ exact, CaseReduction (installed s.h.data)
            (products s.scope (resultAt row.symbol.ty (motive s.h s.d s.labels) r.indices r.subject
              (bundle (s.rows.map fun g => .atom g.key)))) exact s.goal) ∧
        (∀ j name f, s.d.ctors[j]? = some (name,f) → ∃ k row, MethodAt s g j f k row) ∧
        ∀ seed Q, let W := IndexPositive.model seed s.h.data
                  Premises s g W Q →
                  Denotes s.d W (predicate s.d s.labels Q) s.scope r.indices r.subject := by
  obtain ⟨s,g,src,parsed,mode,⟨r⟩⟩ := accepted ok
  have actual := r.exact_result parsed
  refine ⟨s,g,src,parsed,mode,checked parsed,read_roots parsed,r,actual,
    fun _ _ _ hit => r.methodAt hit,?_⟩
  obtain ⟨_,_,_,op,_⟩ := actual
  obtain ⟨_,_,_,_,projected,_⟩ := generated_exact op
  intro seed Q W prem
  exact r.valid.meaning s.readable projected ((methods s.count).mp (r.premises.mp prem))

#print axioms Request.methodAt
#print axioms Request.premises
#print axioms certified
#print axioms Conclusion.reduces
#print axioms Conclusion.value
#print axioms result_at
#print axioms Request.exact_result
end No.EventText.Subject.Tag

namespace No.EventText.Subject

-- Each line names the method at the original constructor slot.
theorem Aligned.report_at {s : Source} {g j name f} (h : Aligned s g)
    (slot : s.d.ctors[j]? = some (name,f)) :
    ∃ row, MethodAt s g j f row ∧
      (report s).requirements[j]? = some ⟨name,row.name,none⟩ := by
  obtain ⟨row,decl⟩ := h.methodAt slot
  refine ⟨row,decl,?_⟩
  obtain ⟨_,e,found,eq,_⟩ := decl
  change s.rows[j]? = some e at found
  simp [report,requirements,List.getElem?_map,List.getElem?_zipIdx,Tag.paired slot found,eq]

theorem Tag.Request.report_at {s : Tag.Source} {g j name f} (r : Tag.Request s g)
    (slot : s.d.ctors[j]? = some (name,f)) :
    ∃ k row, Tag.MethodAt s g j f k row ∧
      (tagReport s).requirements[j]? = some ⟨name,row.name,some k⟩ := by
  obtain ⟨k,row,decl⟩ := r.methodAt slot
  refine ⟨k,row,decl,?_⟩
  obtain ⟨_,tag,e,found,eq,_⟩ := decl
  change s.rows[j]? = some e at found
  simp [tagReport,requirements,List.getElem?_map,List.getElem?_zipIdx,Tag.paired slot found,eq,tag]

#print axioms Aligned.report_at
#print axioms Tag.Request.report_at
end No.EventText.Subject
