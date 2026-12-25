import CallerSpine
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

namespace Replay
variable {dag : String} {s : Site} {g : Graph} {left : Flow} {out : Raw}

-- The very same uses that arose in the caller's constructor application
-- type both the projected arm and its selection at the caller's goal.
-- The two run equations hold on every input, even before closing scope.
def Site.Passed (s : Site) (g : Graph) (left : Flow) (out subject : Raw) (method : Nat → Form → Declaration → Prop) : Prop :=
  let sig := s.signature g
  let localSig := {sig with locals := s.scope.reverse ++ sig.locals}
  ∃ j name f xs row e fn goal caller result uses head motive indices,
    let redex := apps (.atom s.op) ([motive] ++ indices ++ [subject,s.algebra])
    s.d.ctors[j]? = some (name,f) ∧
    subject = apps (.atom (objectKey (s.d.first+j))) xs ∧
    method j f row ∧ row ∈ g.declarations ∧ s.extra[j+1]? = some e ∧
    row.symbol = e.symbol ∧ g.goal = products s.scope goal ∧
    out = closeLams s.scope.length (apps fn xs) ∧
    s.selection out = some (closeLams s.scope.length (apps row.symbol.head xs)) ∧
    g.term = closeLams s.scope.length redex ∧ left = wrap s.scope caller ∧
    test s.rules localSig goal redex = some caller ∧ Has localSig redex goal caller ∧
    Has localSig subject result (charge .skip uses) ∧
    Operands localSig f.dataRaw xs result uses ∧
    Operands localSig row.symbol.ty xs
      (instantiate xs.reverse 0 (telescope row.symbol.ty).2) uses ∧
    uses.map Prod.fst = (telescope row.symbol.ty).1.map Prod.fst ∧
    Has localSig fn row.symbol.ty head ∧
    run caller = run (charge head uses) ∧ run caller = run (charge .skip uses) ∧
    (∀ tail, run (charge .skip uses) (List.replicate (slots s.scope) true ++ tail) =
      some (List.replicate (slots s.scope) false ++ tail)) ∧
    InScope sig s.scope goal (apps fn xs) (wrap s.scope (charge head uses)) ∧
    InScope sig s.scope goal (apps row.symbol.head xs) (wrap s.scope (charge .skip uses))

private theorem to_goal {σ : Eliminators.Signature} {a t u exact goal}
    (ok : Has σ t a u) (join : CaseReduction σ.env goal exact a) : Has σ t goal u := by
  obtain ⟨⟨_,left,right⟩,step⟩ := join
  exact .convert (.convert ok ⟨_,.refl,step⟩) ⟨_,right,left⟩

-- Dispatch provides the branch, projection and result conversion.
-- This implication needs neither an outgoing check nor a joint record.
theorem Site.pass {subject motive is j name f xs row e fn a b}
    (method : Nat → Form → Declaration → Prop)
    (incoming : s.check g g.term = some left)
    (paid : ∀ tail, run left tail = some tail)
    (operator : g.globals s.op = some (generated s.d.family s.mode))
    (globals : ∀ e ∈ s.extra, g.globals e.key = some e.ty)
    (sound : s.rules.Sound (installed s.h.data)) (recover : s.rules.Recover)
    (mode : s.mode = .dependent) (declared : s.d ∈ s.h.data)
    (graph : read s.h s.extra dag = some g)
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
    (projected : let branch := arm s.mode s.d.family.id s.d.family.indices.length
      Eliminators.project s.algebra j (s.d.family.ctors.map branch) =
        some (fn,branch (objectKey (s.d.first+j),f.dataRaw)))
    (current : out = closeLams s.scope.length (apps fn xs))
    (compatible : ∃ mid, CaseReduction (installed s.h.data) (.app a b) mid
      (instantiate xs.reverse 0 (telescope row.symbol.ty).2)) :
    s.Passed g left out subject method := by
  let sig := s.signature g
  let localSig := {sig with locals := s.scope.reverse ++ sig.locals}
  unfold Site.check at incoming
  rw [target,before] at incoming
  obtain ⟨⟨_,_⟩,entered,rfl⟩ := Option.map_eq_some_iff.mp incoming
  obtain ⟨_,_,v,wrapped,body⟩ := enteredWith sound entered
  have op : localSig.globals s.op = some (generated s.d.family .dependent) := by
    rw [←mode]; exact operator
  obtain ⟨u,origin,same⟩ := caller sound op (len.trans s.d.indexCount.symm) body
  rw [ctor] at origin
  obtain ⟨result,us,subjectTyped,fields,rfl⟩ := caller_fields (σ:=localSig) sound recover
    ((s.h.history.slots _ declared).ctorAt slot) graph rfl origin
  rw [mode] at domains grades
  have matchFields := domains.one_layer grades (s.d.constructorAt slot).2
  have args := fields.change_target count matchFields
  have known : ∀ e ∈ s.extra.tail, localSig.globals e.key = some e.ty :=
    fun e mem => globals e (List.mem_of_mem_tail mem)
  have found : s.extra.tail[j]? = some e := by simpa using located
  obtain ⟨h,head,free⟩ := projection_type (σ:=localSig) known (by simp [width]) found projected
  have route := Site.route width located projected
  have choose : s.selection out = some (closeLams s.scope.length (apps row.symbol.head xs)) := by
    unfold Site.selection
    rw [current,strip_lams,address]
    exact congrArg (fun t => some (closeLams s.scope.length t)) (at_method route xs)
  obtain ⟨_,join⟩ := compatible
  rw [wrapped] at paid
  have transfer := same.trans (charge_same free us).symm
  refine ⟨j,name,f,xs,row,e,fn,_,v,result,us,h,motive,is,slot,ctor,member,fromGraph,located,address,
    target,current,choose,before,wrapped,body,tested sound body,
    by rw [ctor]; exact subjectTyped,fields,args,args.grades_at (by rwa [matchFields]),
    ?_,transfer,same,fun tail => by rw [←same]; exact unbind (paid tail),?_,?_⟩
  · rw [address]; exact head
  · apply carry _ paid transfer
    apply to_goal _ join
    apply args.apply
    rw [address]; exact head
  · apply carry _ paid same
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

private theorem fields_only (f op c p h xs) : arguments .dependent f op c p h xs = xs := by
  simp [arguments,no_hypotheses]

variable {src dag after : String}

theorem Replay.Program.passed (p : Replay.Program src dag after .dependent) {inputs}
    (ok : Record.check p.plan inputs) :
    p.step.Passed p.s.subject (MethodAt p.s p.g) := by
  obtain ⟨mode,cert,delivered⟩ := p.origin
  obtain ⟨j,name,f,xs,row,fn,slot,count,subject,_,atRow,picked,result,_,_,_,join,_⟩ := delivered
  have actual := atRow
  obtain ⟨fromGraph,e,located,_,symbol,_⟩ := atRow
  have width : p.s.rows.length = p.s.d.family.ctors.length := by
    simpa [Source.methods,DataBlock.family,dataFamily] using p.s.method_count
  rw [mode,fields_only] at result join
  exact Replay.Site.pass (s:=Replay.site p.s) (MethodAt p.s p.g) p.step.incoming
    (congrFun ((p.step.charges ok).1.run_eq .skip)) p.step.op p.step.actual
    (plain _) plain_recover mode p.s.declared
    p.initial cert.aligned.2.1 (motive:=p.s.motive) (is:=p.s.indices) cert.aligned.2.2.2.1
    p.s.arity width slot count subject actual fromGraph located symbol (actual.fields slot)
    actual.grades picked result ⟨_,join _,.refl⟩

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

theorem Tag.Program.passed (p : Tag.Program src dag after .dependent) {inputs}
    (ok : Record.check p.step.plan inputs) :
    p.step.Passed p.req.subject (fun j f row => ∃ k, Tag.MethodAt p.s p.g j f k row) := by
  obtain ⟨_,result,active⟩ := p.req.active p.step.active
  obtain ⟨j,name,f,k,row,xs,fn,slot,count,subject,_,atRow,picked,rfl,_,reduced,_⟩ := active
  have mode := (Tag.source_prefix p.parsed).1
  have actual := atRow
  obtain ⟨fromGraph,label,e,located,_,symbol,_⟩ := atRow
  obtain ⟨_,goal,join⟩ := p.req.compatible subject label reduced
  rw [mode,fields_only] at result
  refine Replay.Site.pass (s:=Tag.site p.s p.g) (fun j f row => ∃ k, Tag.MethodAt p.s p.g j f k row)
    p.step.incoming (congrFun ((p.step.charges ok).1.run_eq .skip)) p.step.op p.step.actual
    (Tag.sound _) (Tag.recover _) mode (by simp [Tag.site,p.s.only]) p.initial
    goal (motive:=p.s.p) (is:=p.req.indices) p.req.aligned.2.2.2.1
    p.req.arity p.s.width slot count subject ⟨k,actual⟩ fromGraph located symbol
    actual.fields (actual.grades slot) picked result ?_
  rw [actual.signature]
  exact join

#print axioms Tag.Program.passed
end No.EventText.Subject
