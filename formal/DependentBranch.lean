import ChildOperand
import SubjectChoice

/- A registered method takes the same field domains as its constructor.
   Induction changes the grades of recursive fields and appends its
   hypotheses. A one-layer case changes neither. -/
namespace No.EventText.Subject
open Eliminators Usage
open Explicit (Raw)

def FieldDomains (d : DataBlock) (m : Rule) (c : Nat × Raw) (method : Raw) :=
  ∀ (i : Nat) q a, (telescope c.2).1[i]? = some (q,a) →
    (telescope method).1[i]? = some (splitField m d.family.id ((q,a),i)).1

private theorem opened_field {t i a}
    (hit : (telescope t).1[i]? = some a) (k d : Nat) :
    (telescope (instantiate [.atom k] d t)).1[i]? = some (a.1,instantiate [.atom k] (d+i) a.2) := by
  induction t generalizing i d with
  | pi q x y _ ih =>
    cases i with
    | zero => cases hit; rfl
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using ih hit (d+1)
  | _ => simp [telescope] at hit

private theorem at_field {d : DataBlock} {c i q a} (m : Rule)
    (valid : ctorOK d.family.id d.params.length c.2)
    (slot : (telescope c.2).1[i]? = some (q,a)) :
    (telescope (arm m d.family.id d.params.length c)).1[i]? =
        some (splitField m d.family.id ((q,a),i)).1 ∧ Scoped i a := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  constructor
  · rw [(branch_target valid m).1,List.getElem?_append_left (by simpa)]
    simp [List.getElem?_zipIdx,slot]
  · have mem : ((q,a),i) ∈ (telescope c.2).1.zipIdx :=
      List.mem_of_getElem? (i:=i) (by simp [List.getElem?_zipIdx,slot])
    exact field_scoped (show fieldOK d.family.id d.params.length i a by
      simp only [ctorOK,Bool.and_eq_true,List.all_eq_true] at valid
      exact valid.2 _ mem)

theorem MethodAt.fields {s g j f row name} (actual : MethodAt s g j f row)
    (slot : s.d.ctors[j]? = some (name,f)) :
    FieldDomains s.d s.mode (objectKey (s.d.first+j),f.dataRaw) row.symbol.ty := by
  obtain ⟨_,_,_,_,sym,_,typed⟩ := actual
  rw [sym,Global.symbol]
  simp only [typed,methodType]
  intro i q a hit
  obtain ⟨present,free⟩ := at_field (d:=s.d) (c:=(objectKey (s.d.first+j),f.dataRaw))
    s.mode (s.d.constructorAt slot).2 hit
  rw [opened_field present]
  have same : (splitField s.mode s.d.family.id ((q,a),i)).1.2 = a := by
    unfold splitField; split <;> rfl
  rw [same,(free.mono (Nat.le_add_left _ _)).instantiate_fixed]
  exact congrArg some (Prod.ext rfl same.symm)

theorem Tag.MethodAt.fields {s g j f k row} (actual : Tag.MethodAt s g j f k row) :
    FieldDomains s.d s.mode (objectKey (s.d.first+j),f.dataRaw) row.symbol.ty := by
  intro i q a hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [actual.signature]
  simp only [Tag.domains]
  rw [List.getElem?_append_left (by simpa)]
  simp [List.getElem?_zipIdx,hit]

private theorem no_hypotheses (f c) : children .dependent f c = [] := by
  simp [children,List.filterMap_map,Function.comp_def,splitField]

theorem FieldDomains.one_layer {d : DataBlock} {c ty}
    (same : FieldDomains d .dependent c ty) (grades : ArmGrades d .dependent c ty)
    (valid : ctorOK d.family.id d.params.length c.2) :
    (telescope ty).1 = (telescope c.2).1 := by
  have len := congrArg List.length grades
  rw [(branch_target valid .dependent).1] at len
  have none := no_hypotheses d.family.id c
  have count : (telescope ty).1.length = (telescope c.2).1.length := by
    unfold children at none
    simpa [none] using len
  apply List.ext_getElem count
  intro i first bound
  have hit := List.getElem?_eq_getElem bound
  obtain ⟨q,a,found⟩ : ∃ q a, (telescope c.2).1[i]? = some (q,a) := ⟨_,_,hit⟩
  exact Option.some.inj ((List.getElem?_eq_getElem first).symm.trans
    (Eq.trans (same _ _ _ found) (found.symm.trans hit)))

#print axioms MethodAt.fields
#print axioms Tag.MethodAt.fields
#print axioms FieldDomains.one_layer

-- Each method hypothesis is indexed by the original child position.
-- Earlier hypotheses are arbitrary open terms, not type annotations.
def HypothesisDomains (d : DataBlock) (m : Rule) (c : Nat × Raw)
    (method p h : Raw) (xs : List Raw) :=
  ∀ i child, (children m d.family.id c)[i]? = some child →
    ∀ x, xs[child.level]? = some x → ∀ prior : List Raw, prior.length = i →
      ∃ a, (telescope method).1[xs.length+i]? = some (child.grade,a) ∧
        ∀ env, Forward env (resultAt (generated d.family m) p (childArgs xs child) x h)
          (instantiate (prior.reverse ++ xs.reverse) 0 a)

private theorem predicate_under {d : DataBlock} {child : Child} {xs : List Raw} {x}
    (p : Nat) (prior : List Raw) (field : xs[child.level]? = some x)
    (scope : ∀ t ∈ child.indices, Independent d.family.id child.level t) :
    let req := hypothesis d.params.length xs.length child prior.length
    let depth := d.params.length+1+(xs.length+prior.length)
    instantiate (prior.reverse ++ xs.reverse) 0 (instantiate [.atom p] depth req.2) =
      .app (apps (.atom p) (childArgs xs child)) x := by
  intro req depth
  have payload := child_payload (d:=d) prior field (fun y m => (scope y m).2)
  have pos := (List.getElem?_eq_some_iff.mp field).choose
  let offset := xs.length + prior.length - child.level
  have fixed : (spine req.2).2.map (instantiate [.atom p] depth) = (spine req.2).2 := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro t seen
    simp [req,hypothesis,spine_apps,spine] at seen
    rcases seen with ⟨u,mem,rfl⟩|rfl
    · exact (Scoped.mono (independent_lift (scope u mem) offset).2
        (by unfold offset depth;omega)).instantiate_fixed _
    · simp [instantiate,show offset-1 < depth by unfold offset depth;omega,offset]
  have motive : (spine req.2).1 = .var depth := by
    simp [req,hypothesis,spine_apps,spine,depth,Nat.add_assoc]
  rw [←spine_eq req.2,instantiate_apps_at,motive,fixed,instantiate_apps]
  rw [show (spine req.2).2.map _ = _ from payload]
  simp [instantiate,Eliminators.read,apps,lift]

theorem MethodAt.hypotheses {s g j f row name xs}
    (actual : MethodAt s g j f row)
    (slot : s.d.ctors[j]? = some (name,f))
    (count : List.length xs = (telescope f.dataRaw).1.length) :
    HypothesisDomains s.d s.mode (objectKey (s.d.first+j),f.dataRaw)
      row.symbol.ty s.motive s.algebra xs := by
  intro i child located x found prior len
  let c := (objectKey (s.d.first+j),f.dataRaw)
  have valid : ctorOK s.d.family.id s.d.params.length c.2 := (s.d.constructorAt slot).2
  obtain ⟨width,scope,_⟩ := child_slot valid (List.mem_of_getElem? located)
  have element : (telescope (arm s.mode s.d.family.id s.d.params.length c)).1[xs.length+i]? =
      some (hypothesis s.d.params.length xs.length child prior.length) := by
    rw [(branch_target valid s.mode).1,List.getElem?_append_right (by simp [count,c])]
    simp [children] at located
    simp [List.getElem?_zipIdx,List.getElem?_map,c,len,count,located]
  obtain ⟨_,_,_,_,sym,_,typed⟩ := actual
  rw [sym,Global.symbol]
  simp only [typed,methodType]
  rw [opened_field element]
  refine ⟨_,rfl,?_⟩
  intro env
  have arity : (childArgs xs child).length = s.d.params.length := by simp [childArgs,width]
  rw [←len,predicate_under _ _ found scope,result_at (s:=s.d.family) (m:=s.mode) rfl
    _ _ _ _ (arity.trans s.d.indexCount.symm)]
  rw [conclusion,if_neg (by rcases s.dependent with e|e <;> simp [e])]
  simpa only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil] using
    s.apply_motive env (args:=childArgs xs child ++ [x]) (by simp [arity])

theorem Tag.MethodAt.hypotheses {s g j f row k name xs}
    (actual : Tag.MethodAt s g j f k row)
    (slot : s.d.ctors[j]? = some (name,f))
    (count : List.length xs = (telescope f.dataRaw).1.length)
    (written : List Raw) (len : written.length = s.d.params.length) :
    HypothesisDomains s.d s.mode (objectKey (s.d.first+j),f.dataRaw)
      row.symbol.ty (Tag.motive s.h s.d s.labels) (bundle (s.rows.map fun g => Raw.atom g.key)) xs := by
  intro i child located x found prior size
  obtain ⟨_,_,_,t,_,_,atSlot,hit,_,openAt⟩ := actual.hypothesis slot count len located
  cases Option.some.inj (hit.symm.trans found)
  exact ⟨t,atSlot,(openAt prior size).2⟩

#print axioms MethodAt.hypotheses
#print axioms Tag.MethodAt.hypotheses
namespace Replay
open Kernel (Grade)

variable {σ : Eliminators.Signature} {d : DataBlock} {f : Form} {j : Nat} {name : String}
  {xs : List Raw} {us : List (Grade × Flow)} {method : Raw} {m : Rule}

private theorem supply_fields {c : Nat × Raw}
    (given : Supplied σ [] (telescope c.2).1 xs us)
    (fields : FieldDomains d m c method)
    (enough : xs.length ≤ (telescope method).1.length) :
    Supplied σ [] ((telescope method).1.take xs.length) xs (firstUses m d.family.id c (flowAt us)) := by
  refine ⟨by simp [enough],by simp [firstUses,enough,given.arity.symm],?_⟩
  intro i q a x used hit
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have lt : i < (telescope c.2).1.length := given.arity ▸ bound
  obtain ⟨r,b,slot⟩ : ∃ r b, (telescope c.2).1[i]? = some (r,b) := ⟨_,_,List.getElem?_eq_getElem lt⟩
  rw [List.getElem?_take_of_lt bound,fields _ _ _ slot] at used
  have eq := Option.some.inj used
  have dom : b = a := by
    have := congrArg Prod.snd eq
    unfold splitField at this
    split at this <;> exact this
  subst b
  exact ⟨_,by simp [firstUses,List.getElem?_zipIdx,slot,eq],given.at_field slot hit⟩

-- The constructor supplies the child and all its indices. Only the
-- method's registered domain determines the type of the new argument.
private theorem supply_child {p h op up w out ty written i child}
    (slot : d.ctors[j]? = some (name,f))
    (given : Supplied σ [] (telescope f.dataRaw).1 xs us)
    (projected : d.projected m = some out) (read : IndexEvents.readTy [] f = some ty)
    (hyp : HypothesisDomains d m (objectKey (d.first+j),f.dataRaw) method p h xs)
    (head : σ.globals op = some (generated d.family m))
    (pred : Has σ p (motive d.family m) up)
    (width : List.length written = d.params.length)
    (methods : Has σ h (instantiate (outer p written (apps (.atom (objectKey (d.first+j))) xs))
      0 (handlers d.family m)) w)
    (empty : run w = run .skip)
    (atChild : (children m d.family.id (objectKey (d.first+j),f.dataRaw))[i]? = some child)
    (prior : List Raw) (size : prior.length = i) :
    ∃ v a, (telescope method).1[xs.length+i]? = some (child.grade,a) ∧
      Has σ (recurse op p h xs child) (instantiate (prior.reverse ++ xs.reverse) 0 a) v ∧
      run v = run (flowAt us child.level) := by
  have mem := List.mem_of_getElem? atChild
  obtain ⟨mode,x,dom,actual,atField,same,call,again,_⟩ :=
    calls_match d.valid_products (List.mem_of_getElem? (d.constructorAt slot).1) xs
      given.arity mem op p h written (width.trans d.indexCount.symm)
  subst m
  obtain ⟨_,bound,eq⟩ := List.mem_zipIdx atField
  have sameField : (telescope f.dataRaw).1[child.level]? = some (child.grade,dom) := by
    rw [List.getElem?_eq_getElem (by simpa using bound)]
    simpa using eq.symm
  have argument := given.at_field sameField actual
  rw [List.append_nil,same] at argument
  rw [again] at methods
  obtain ⟨arity,indices⟩ := child_indices projected read slot given mem
  obtain ⟨v,typed,use⟩ := reapply (d.projected_shape projected).1 head pred arity indices
    argument methods empty
  obtain ⟨a,decl,forward⟩ := hyp i _ atChild x actual prior size
  rw [call]
  exact ⟨v,a,decl,.convert typed ⟨_,forward _,.refl⟩,use⟩

-- Assemble field and hypothesis arguments at the declaration's exact
-- addresses. The prefix at each recursive application is already open.
theorem assemble {p h op up w out ty written}
    (slot : d.ctors[j]? = some (name,f))
    (given : Supplied σ [] (telescope f.dataRaw).1 xs us)
    (projected : d.projected m = some out) (read : IndexEvents.readTy [] f = some ty)
    (fields : FieldDomains d m (objectKey (d.first+j),f.dataRaw) method)
    (grades : ArmGrades d m (objectKey (d.first+j),f.dataRaw) method)
    (hyp : HypothesisDomains d m (objectKey (d.first+j),f.dataRaw) method p h xs)
    (head : σ.globals op = some (generated d.family m))
    (pred : Has σ p (motive d.family m) up)
    (width : List.length written = d.params.length)
    (methods : Has σ h (instantiate (outer p written (apps (.atom (objectKey (d.first+j))) xs))
      0 (handlers d.family m)) w)
    (empty : run w = run .skip) :
    let c := (objectKey (d.first+j),f.dataRaw)
    ∃ vs, Supplied σ [] (telescope method).1
        (arguments m d.family.id op c p h xs) vs ∧ Routes m d.family.id c us vs := by
  intro c
  let cs := children m d.family.id c
  let bs := (telescope method).1
  let calls := cs.map (recurse op p h xs)
  have widthAt : bs.length = xs.length + cs.length := by
    have len := congrArg List.length grades
    rw [(branch_target (c:=c) (d.constructorAt slot).2 m).1] at len
    simpa [bs,cs,c,given.arity,children] using len
  have produce : ∀ i : Nat, ∃ v, ∀ child, cs[i]? = some child →
      (∃ a, bs[xs.length+i]? = some (child.grade,a) ∧ Has σ (recurse op p h xs child)
        (instantiate ((calls.take i).reverse ++ xs.reverse) 0 a) v) ∧
      run v = run (flowAt us child.level) := by
    intro i
    cases entry : cs[i]? with
    | none => exact ⟨.skip,by simp⟩
    | some child =>
      have hi := (List.getElem?_eq_some_iff.mp entry).choose
      obtain ⟨v,a,decl,typed,paid⟩ := supply_child slot given projected read hyp head pred
        width methods empty entry (calls.take i) (by simp [calls,Nat.min_eq_left (Nat.le_of_lt hi)])
      exact ⟨v,by rintro _ eq; cases eq; exact ⟨⟨a,decl,typed⟩,paid⟩⟩
  obtain ⟨chargeAt,each⟩ := Classical.axiomOfChoice produce
  have done : Supplied σ xs.reverse (bs.drop xs.length) calls (callUses cs chargeAt) := by
    refine ⟨by simp [calls,widthAt],by simp [callUses,widthAt],?_⟩
    intro i q a t field actual
    rw [List.getElem?_drop] at field
    obtain ⟨child,entry,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ actual)
    obtain ⟨b,decl,typed⟩ := (each i _ entry).1
    rw [field] at decl
    cases decl
    exact ⟨_,by simp [callUses,List.getElem?_zipIdx,entry],typed⟩
  have enough : xs.length ≤ bs.length := by omega
  have first := supply_fields given fields enough
  have supplied := first.append (by simpa only [List.append_nil] using done :
    Supplied σ (xs.reverse ++ []) (bs.drop xs.length) calls (callUses cs chargeAt))
  rw [List.take_append_drop] at supplied
  exact ⟨_,supplied,chargeAt,rfl,fun i child hit => (each i child hit).2⟩

#print axioms assemble
end Replay

namespace Replay
variable {dag : String} {s : Site} {g : Graph} {left : Flow} {out : Raw}

-- A dependent case uses the caller's list unchanged. Induction keeps
-- all fields, then transfers each child charge to its own hypothesis.
-- The two run equations hold on every input, even before closing scope.
def Site.Passed (s : Site) (g : Graph) (left : Flow) (out subject : Raw) (method : Nat → Form → Declaration → Prop) : Prop :=
  let sig := s.signature g
  let localSig := {sig with locals := s.scope.reverse ++ sig.locals}
  ∃ j name f xs row e fn goal caller result uses sent head motive indices,
    let c := (objectKey (s.d.first+j),Form.dataRaw f)
    let args := arguments s.mode s.d.family.id s.op c motive s.algebra xs
    let redex := apps (.atom s.op) ([motive] ++ indices ++ [subject,s.algebra])
    s.d.ctors[j]? = some (name,f) ∧
    xs.length = (telescope f.dataRaw).1.length ∧
    subject = apps (.atom (objectKey (s.d.first+j))) xs ∧
    method j f row ∧ row ∈ g.declarations ∧ s.extra[j+1]? = some e ∧
    row.symbol = e.symbol ∧ g.goal = products s.scope goal ∧
    out = closeLams s.scope.length (apps fn args) ∧
    s.selection out = some (closeLams s.scope.length (apps row.symbol.head args)) ∧
    g.term = closeLams s.scope.length redex ∧ left = wrap s.scope caller ∧
    test s.rules localSig goal redex = some caller ∧ Has localSig redex goal caller ∧
    Has localSig subject result (charge .skip uses) ∧
    Operands localSig f.dataRaw xs result uses ∧
    Routes s.mode s.d.family.id c uses sent ∧
    (s.mode = .dependent → args = xs ∧ sent = uses) ∧
    Operands localSig row.symbol.ty args
      (instantiate args.reverse 0 (telescope row.symbol.ty).2) sent ∧
    sent.map Prod.fst = (telescope row.symbol.ty).1.map Prod.fst ∧
    Has localSig fn row.symbol.ty head ∧
    run caller = run (charge head sent) ∧ run caller = run (charge .skip sent) ∧
    (∀ tail, run (charge .skip sent) (List.replicate (slots s.scope) true ++ tail) =
      some (List.replicate (slots s.scope) false ++ tail)) ∧
    InScope sig s.scope goal (apps fn args) (wrap s.scope (charge head sent)) ∧
    InScope sig s.scope goal (apps row.symbol.head args) (wrap s.scope (charge .skip sent)) ∧
    args.length = (telescope row.symbol.ty).1.length ∧
    ∃ mid, CaseReduction sig.env goal mid (instantiate args.reverse 0 (telescope row.symbol.ty).2)

theorem to_goal {σ : Eliminators.Signature} {a t u exact goal}
    (ok : Has σ t a u) (join : CaseReduction σ.env goal exact a) : Has σ t goal u := by
  obtain ⟨⟨_,left,right⟩,step⟩ := join
  exact .convert (.convert ok ⟨_,.refl,step⟩) ⟨_,right,left⟩

-- Dispatch provides the branch, projection and result conversion.
-- This implication needs neither an outgoing check nor a joint record.
theorem Site.pass {subject motive is j name f xs row e fn a b projection ty}
    (method : Nat → Form → Declaration → Prop)
    (incoming : s.check g g.term = some left)
    (paid : ∀ tail, run left tail = some tail)
    (operator : g.globals s.op = some (generated s.d.family s.mode))
    (globals : ∀ e ∈ s.extra, g.globals e.key = some e.ty)
    (sound : s.rules.Sound (installed s.h.data)) (recover : s.rules.Recover)
    (declared : s.d ∈ s.h.data)
    (projectionOK : s.d.projected s.mode = some projection) (readable : IndexEvents.readTy [] f = some ty)
    (graph : read s.h s.ledger dag = some g)
    (target : g.goal = products s.scope (.app a b))
    (before : g.term = closeLams s.scope.length
      (apps (.atom s.op) ([motive] ++ is ++ [subject,s.algebra])))
    (len : List.length is = s.d.params.length)
    (width : s.extra.tail.length = s.d.family.ctors.length)
    (slot : s.d.ctors[j]? = some (name,f))
    (count : List.length xs = (telescope f.dataRaw).1.length)
    (ctor : subject = apps (.atom (objectKey (s.d.first+j))) xs)
    (member : method j f row) (fromGraph : row ∈ g.declarations)
    (located : s.extra[j+1]? = some e) (address : row.symbol = e.symbol)
    (domains : FieldDomains s.d s.mode (objectKey (s.d.first+j),f.dataRaw) row.symbol.ty)
    (grades : ArmGrades s.d s.mode (objectKey (s.d.first+j),f.dataRaw) row.symbol.ty)
    (hypotheses : HypothesisDomains s.d s.mode (objectKey (s.d.first+j),f.dataRaw)
      row.symbol.ty motive s.algebra xs)
    (projected : let branch := arm s.mode s.d.family.id s.d.family.indices.length
      Eliminators.project s.algebra j (s.d.family.ctors.map branch) =
        some (fn,branch (objectKey (s.d.first+j),f.dataRaw)))
    (current : let c := (objectKey (s.d.first+j),f.dataRaw)
      out = closeLams s.scope.length (apps fn (arguments s.mode s.d.family.id s.op c motive s.algebra xs)))
    (compatible : let c := (objectKey (s.d.first+j),f.dataRaw)
      let terms := arguments s.mode s.d.family.id s.op c motive s.algebra xs
      ∃ mid, CaseReduction (installed s.h.data) (.app a b) mid
      (instantiate terms.reverse 0 (telescope row.symbol.ty).2)) :
    s.Passed g left out subject method := by
  let sig := s.signature g
  let localSig := {sig with locals := s.scope.reverse ++ sig.locals}
  unfold Site.check at incoming
  rw [target,before] at incoming
  obtain ⟨⟨_,_⟩,entered,rfl⟩ := Option.map_eq_some_iff.mp incoming
  obtain ⟨_,_,v,wrapped,body⟩ := enteredWith sound entered
  have op : localSig.globals s.op = some (generated s.d.family s.mode) := operator
  obtain ⟨u,pu,w,origin,same,pred,methods,empty⟩ :=
    caller_data sound op (len.trans s.d.indexCount.symm) body
  rw [ctor] at origin methods
  obtain ⟨result,us,subjectTyped,fields,rfl⟩ := caller_fields (σ:=localSig) sound recover
    ((s.h.history.slots _ declared).ctorAt slot) graph rfl origin
  let c := (objectKey (s.d.first+j),f.dataRaw)
  let terms := arguments s.mode s.d.family.id s.op c motive s.algebra xs
  have given := fields.supplied count
  obtain ⟨vs,supplied,routed⟩ := assemble slot given projectionOK readable domains grades
    hypotheses op pred len methods empty
  have args := supplied.apply
  have known : ∀ e ∈ s.extra.tail, localSig.globals e.key = some e.ty :=
    fun e mem => globals e (List.mem_of_mem_tail mem)
  have found : s.extra.tail[j]? = some e := by simpa using located
  obtain ⟨h,head,free⟩ := projection_type (σ:=localSig) known (by simp [width]) found projected
  have route := Site.route width located projected
  have choose : s.selection out = some (closeLams s.scope.length (apps row.symbol.head terms)) := by
    unfold Site.selection
    rw [current,strip_lams,address]
    exact congrArg (fun t => some (closeLams s.scope.length t)) (at_method route terms)
  obtain ⟨_,join⟩ := compatible
  rw [wrapped] at paid
  have live := unbind (paid [])
  rw [same] at live
  have sent := same.trans (routed.paid given live).symm
  have transfer := sent.trans (charge_same free vs).symm
  refine ⟨j,name,f,xs,row,e,fn,_,v,result,us,vs,h,motive,is,slot,count,ctor,member,fromGraph,located,
    address,target,current,choose,before,wrapped,body,tested sound body,
    by rw [ctor]; exact subjectTyped,fields,routed,?_,args,args.grades_at supplied.arity,
    ?_,transfer,sent,fun tail => by rw [←sent]; exact unbind (paid tail),?_,?_,supplied.arity,_,join⟩
  · intro layer
    obtain ⟨calls,shape,_⟩ := routed
    rw [layer] at shape
    have one : vs = us := by
      refine shape.trans (Eq.trans ?_ given.charge_eq.symm)
      simp [callUses,no_hypotheses,firstUses,charges,splitField]
    exact ⟨by simp [layer,arguments,no_hypotheses],one⟩
  · rw [address]; exact head
  · apply carry _ paid transfer
    apply to_goal _ join
    apply args.apply
    rw [address]; exact head
  · apply carry _ paid sent
    apply to_goal _ join
    apply args.apply
    rw [address]
    exact of_global e.key (known _ (List.mem_of_getElem? found))

#print axioms Site.pass

-- The public programs still carry both receipt checks and one record.
-- Extract only the left budget for the transport proof.
abbrev Receipt.Passed {src after : String} (p : Receipt src dag after s g) :=
  s.Passed g p.left p.r.term
end Replay

variable {src dag after : String} {mode : Rule}

theorem Replay.Program.passed {count} (p : Replay.Program src dag after mode count) {inputs}
    (ok : Record.check p.plan inputs) :
    p.step.Passed p.s.subject (MethodAt p.s p.g) := by
  obtain ⟨_,cert,delivered⟩ := p.origin
  obtain ⟨j,name,f,xs,row,fn,slot,count,subject,_,atRow,picked,result,_,_,_,join,_⟩ := delivered
  have actual := atRow
  obtain ⟨fromGraph,e,located,_,symbol,_⟩ := atRow
  have width : p.s.rows.length = p.s.d.family.ctors.length := by
    simpa [Source.methods,DataBlock.family,dataFamily] using p.s.method_count
  obtain ⟨_,_,_,_,_,_,_,projection,_⟩ := cert.operator
  obtain ⟨_,read⟩ := p.s.readable slot
  exact Replay.Site.pass (s:=Replay.site p.s) (MethodAt p.s p.g) p.step.incoming
    (congrFun ((p.step.charges ok).1.run_eq .skip)) p.step.op p.step.actual
    (plain _) plain_recover p.s.declared projection read
    p.initial cert.aligned.2.1 (motive:=p.s.motive) (is:=p.s.indices) cert.aligned.2.2.2.1
    p.s.arity width slot count subject actual fromGraph located symbol (actual.fields slot)
    actual.grades (actual.hypotheses slot count) picked result ⟨_,join _,.refl⟩

#print axioms Replay.Program.passed

-- For a computed predicate, a symbolic target takes the selector step.
-- If the caller already wrote a numeral, recover its label from this
-- constructor occurrence, even when two labels coincide.
private theorem Tag.Request.compatible {s : Tag.Source} {g j xs k} (req : Tag.Request s g)
    (head : req.subject = apps (.atom (objectKey (s.d.first+j))) xs)
    (label : s.labels[j]? = some k)
    (reduces : ∃ exact, CaseReduction (installed s.h.data)
      (Tag.select s.d s.labels req.indices req.subject) exact (.num k)) :
    ∃ x, g.goal = products s.scope (.app (.atom (predicateKey s.h)) x) ∧
      ∃ mid, CaseReduction (installed s.h.data)
        (.app (.atom (predicateKey s.h)) x) mid (.app (.atom (predicateKey s.h)) (.num k)) := by
  rw [req.aligned.2.1]
  cases req.result with
  | openTerm eq =>
    obtain ⟨_,⟨_,left,right⟩,step⟩ := reduces
    exact ⟨_,eq,_,⟨_,.app .refl left,.app .refl right⟩,.app .refl step⟩
  | @tag i c n ys slot tag actual _ _ eq =>
    obtain ⟨_,_,_,rfl⟩ := actual_slot slot
    have same := congrArg (fun t => (spine t).1) (head.symm.trans actual)
    simp [spine_apps,spine,objectKey] at same
    have id : j = i := by omega
    subst i
    obtain rfl := Option.some.inj (tag.symm.trans label)
    exact ⟨_,eq,_,⟨_,.refl,.refl⟩,.refl⟩

theorem Tag.Program.passed (p : Tag.Program src dag after mode) {inputs}
    (ok : Record.check p.step.plan inputs) :
    p.step.Passed p.req.subject (fun j f row => ∃ k, Tag.MethodAt p.s p.g j f k row) := by
  obtain ⟨_,result,active⟩ := p.req.active p.step.active
  obtain ⟨j,name,f,k,row,xs,fn,slot,count,subject,_,atRow,picked,rfl,_,reduced,_⟩ := active
  obtain ⟨_,_,_,op,_⟩ := p.req.exact_result p.initial
  obtain ⟨_,_,_,_,projection,_⟩ := generated_exact op
  obtain ⟨_,read⟩ := p.s.readable slot
  have actual := atRow
  obtain ⟨fromGraph,label,e,located,_,symbol,_⟩ := atRow
  obtain ⟨_,goal,join⟩ := p.req.compatible subject label reduced
  refine Replay.Site.pass (s:=Tag.site p.s p.g) (fun j f row => ∃ k, Tag.MethodAt p.s p.g j f k row)
    p.step.incoming (congrFun ((p.step.charges ok).1.run_eq .skip)) p.step.op p.step.actual
    (Tag.sound _) (Tag.recover _) (by simp [Tag.site,p.s.only]) projection read p.initial
    goal (motive:=p.s.p) (is:=p.req.indices) p.req.aligned.2.2.2.1
    p.req.arity p.s.width slot count subject ⟨k,actual⟩ fromGraph located symbol
    actual.fields (actual.grades slot) (actual.hypotheses slot count _ p.req.arity) picked result ?_
  rw [actual.signature]
  exact join

#print axioms Tag.Program.passed
end No.EventText.Subject
