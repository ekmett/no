import SelectorFlow

/- The predicate can identify distinct children. Dispatch still
   uses the constructor's actual position in the method bundle. -/
namespace No.EventText.Subject.Tag
open Eliminators Usage Replay
open Explicit (Raw)

def site (s : Source) (g : Graph) : Site :=
  ⟨s.h,s.d,s.mode,s.extra,[],s.scope,s.goal,g.term,rules s⟩

def Source.op (s : Source) := operatorKey s.h s.extra s.d s.mode
def Source.algebra (s : Source) := bundle (s.rows.map fun g => Raw.atom g.key)
def Source.p (s : Source) := motive s.h s.d s.labels

variable {s : Source} {g : Graph}

def Request.input (req : Request s g) :=
  apps (.atom s.op) ([s.p] ++ req.indices ++ [req.subject,s.algebra])

-- An exact method application, before any projection is taken.
-- Keep the actual field list for MethodAt.hypothesis and the precise
-- argument order even when two labels are equal.
def Active (req : Request s g) (body : Raw) :=
  ∃ j name f k row xs fn,
    let c := (objectKey (s.d.first+j),Form.dataRaw f)
    let branch := arm s.mode s.d.family.id s.d.family.indices.length
    let args := arguments s.mode s.d.family.id s.op c s.p s.algebra xs
    s.d.ctors[j]? = some (name,f) ∧
    xs.length = (telescope c.2).1.length ∧
    req.subject = apps (.atom c.1) xs ∧
    req.indices.map indexKey = (indicesAt c xs).map indexKey ∧
    MethodAt s g j f k row ∧
    Eliminators.project s.algebra j (s.d.family.ctors.map branch) = some (fn,branch c) ∧
    body = apps fn args ∧
    (∀ env, Forward env body (apps row.symbol.head args)) ∧
    (∃ exact, CaseReduction (installed s.h.data)
      (select s.d s.labels req.indices req.subject) exact (.num k)) ∧
    Converted s.d.family (generated s.d.family) s.mode s.op req.input body

theorem Source.width (s : Source) : s.rows.length = s.d.family.ctors.length := by
  have key := congrArg List.length s.methodsAt
  simpa [signatures,DataBlock.family,dataFamily,s.count] using key

private theorem projection {j f k row fn a} (atRow : MethodAt s g j f k row)
    (pick : Eliminators.project s.algebra j
      (s.d.family.ctors.map (arm s.mode s.d.family.id s.d.family.indices.length)) =
        some (fn,a)) (env : Prefix) :
    Forward env fn row.symbol.head := by
  have len : (s.d.family.ctors.map (arm s.mode s.d.family.id s.d.family.indices.length)).length =
      (s.rows.map fun e => Raw.atom e.key).length := by simp [s.width]
  obtain ⟨_,_,e,located,_,symbol,_⟩ := atRow
  have member : (s.rows.map fun e => Raw.atom e.key)[j]? = some row.symbol.head := by
    change s.rows[j]? = some e at located
    simp [located,symbol,Global.symbol]
  exact bundle_projection len pick member (Forward.refl (p:=env))

theorem Request.active (req : Request s g) {out}
    (ok : (site s g).dispatch = some out) :
    ∃ body, out = closeLams s.scope.length body ∧ Active req body := by
  have head : g.term = closeLams s.scope.length req.input := req.aligned.2.2.2.1
  let fire := stepBy (List.map indexKey) s.d.family s.mode s.op
  change underLams fire g.term = _ at ok
  rw [head,Request.input,under_call fire _ s.op s.p req.indices req.subject s.algebra] at ok
  obtain ⟨body,step,rfl⟩ := Option.map_eq_some_iff.mp ok
  refine ⟨_,rfl,?_⟩
  have converted := checked_conversion s.d.valid_products step
  obtain ⟨j,c,p,h,xs,fn,is,slot,count,shape,same,_,pick,result⟩ := stepBy_shape step
  obtain ⟨name,f,hit,rfl⟩ := actual_slot slot
  obtain ⟨k,row,atRow⟩ := req.methodAt hit
  have relate := congrArg (fun t => (spine t).2) shape
  simp only [spine_apps,spine,List.nil_append,List.cons_append,
    List.cons.injEq] at relate
  obtain ⟨rfl,tail⟩ := relate
  have eq := congrArg List.reverse tail
  simp at eq
  obtain ⟨rfl,subject,rfl⟩ := eq
  have declared : s.d ∈ s.h.data := by simp [s.only]
  refine ⟨j,name,f,k,row,xs,fn,hit,count,subject,same,atRow,pick,result,?_,?_,converted⟩
  · intro env
    rw [result]
    exact applied (projection atRow pick _) _
  · rw [subject]
    exact selected declared s.count slot atRow.2.1 count same

#print axioms Request.active


structure Program (src dag after : String) (mode : Rule) where
  s : Source
  g : Graph
  parsed : source src mode = some s
  initial : read s.h s.extra dag = some g
  req : Request s g
  requested : request s g = some req
  selector : g.globals s.selector.key = some s.selector.ty
  step : Receipt src dag after (site s g) g

def program (src dag after : String) (mode : Rule) : Option (Program src dag after mode) := do
  let ⟨s,parsed⟩ ← (source src mode).attach
  let ⟨g,initial⟩ ← (read s.h s.extra dag).attach
  let ⟨req,requested⟩ ← (request s g).attach
  if found : g.globals s.selector.key = some s.selector.ty then
    return ⟨s,g,parsed,initial,req,requested,found,← receipt src dag after (site s g) g⟩
  failure

variable {src dag after : String} {mode : Rule}

-- A different graph layout can name the result. Neither a different
-- projection nor another argument list with the same tag can replace it.
theorem Program.unique {other} (p : Program src dag after mode)
    (q : Program src dag other mode) : p.step.r.term = q.step.r.term := by
  have same : p.s = q.s := Option.some.inj (p.parsed.symm.trans q.parsed)
  have first := p.initial
  rw [same] at first
  have graph := Option.some.inj (first.symm.trans q.initial)
  have a := p.step.active
  have b := q.step.active
  exact Option.some.inj (a.symm.trans (by rw [same,graph]; exact b))

theorem Request.target (req : Request s g) :
    ∃ v, g.goal = products s.scope (.app (.atom (predicateKey s.h)) v) := by
  rw [req.aligned.2.1]
  cases req.result with
  | openTerm t => exact ⟨_,t⟩
  | tag _ _ _ _ _ t => exact ⟨_,t⟩

structure Valid (p : Program src dag after mode) : Prop where
  mode_ok : p.s.mode = mode
  recognized : accept src dag mode
  original : Checked p.s.h p.s.extra dag p.g ∧ Roots p.s.h p.s.extra dag p.g
  result : Checked p.s.h p.s.extra after p.step.r ∧ Roots p.s.h p.s.extra after p.step.r
  methods : ∀ j name f, p.s.d.ctors[j]? = some (name,f) →
    ∃ k row, MethodAt p.s p.g j f k row
  meaning : ∀ seed Q, let W := IndexPositive.model seed p.s.h.data
    Premises p.s p.g W Q →
      Denotes p.s.d W (predicate p.s.d p.s.labels Q) p.s.scope p.req.indices p.req.subject
  same : run p.step.left = run p.step.right
  dispatch : ∃ target body,
    p.g.goal = products p.s.scope target ∧ p.step.r.term = closeLams p.s.scope.length body ∧
    Active p.req body ∧
    InScope ((site p.s p.g).signature p.g) p.s.scope target p.req.input p.step.left ∧
    InScope ((site p.s p.g).signature p.g) p.s.scope target body p.step.right

theorem Program.valid (p : Program src dag after mode) {inputs}
    (ok : Record.check p.step.plan inputs = true) : Valid p := by
  obtain ⟨body,equal,dispatch⟩ := p.req.active p.step.active
  obtain ⟨v,goal⟩ := p.req.target
  have first : p.g.term = closeLams p.s.scope.length p.req.input := p.req.aligned.2.2.2.1
  obtain ⟨i,o,same⟩ := p.step.scopedRuns (sound _) goal first equal ok
  have recognized : accept src dag mode := by simp [accept,p.parsed,p.initial,p.requested]
  refine ⟨(source_prefix p.parsed).1,recognized,⟨Subject.checked p.initial,read_roots p.initial⟩,
    ⟨Subject.checked p.step.next,read_roots p.step.next⟩,fun _ _ _ hit => p.req.methodAt hit,
    ?_,same,_,body,goal,equal,dispatch,i,o⟩
  obtain ⟨_,_,_,op,_⟩ := p.req.exact_result p.initial
  obtain ⟨_,_,_,_,proj,_⟩ := generated_exact op
  intro seed Q W premises
  exact p.req.valid.meaning p.s.readable proj ((methods p.s.count).mp (p.req.premises.mp premises))

theorem Valid.shared {p : Program src dag after mode} (ok : Valid p) :
    ∃ l r, p.step.flow = wrap p.s.scope (.alt l r) ∧
      ∀ tail, run (.alt l r) (List.replicate (slots p.s.scope) true ++ tail) =
        some (List.replicate (slots p.s.scope) false ++ tail) := by
  obtain ⟨_,_,_,_,_,i,o⟩ := ok.dispatch
  exact p.step.shared i o

def opens (src dag after : String) (mode : Rule) (tape record : String) : Bool :=
  (program src dag after mode).any fun p => p.step.opens tape record

theorem opened {tape record}
    (ok : opens src dag after mode tape record) :
    ∃ p inputs, program src dag after mode = some p ∧
      tape = Compare.render p.step.plan ∧ TextRecord.decodePlan tape = some p.step.plan ∧
      Boundary.record p.step.plan record = some inputs ∧ Record.check p.step.plan inputs = true ∧
      Valid p := by
  simp only [opens,Option.any_eq_true] at ok
  obtain ⟨p,built,pass⟩ := ok
  obtain ⟨render,decode,inputs,bound,valid⟩ := p.step.opened pass
  exact ⟨p,inputs,built,render,decode,bound,valid,p.valid valid⟩

-- The other proof may pass LF replay and even use the same resource
-- assignment. No record can certify it as this particular first step.
theorem Program.reject (p : Program src dag after mode) {other r}
    (seen : read p.s.h p.s.extra other = some r) (changed : r.term ≠ p.step.r.term)
    (tape record : String) : opens src dag other mode tape record = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨q,_,_,_⟩ := opened ok
  have same : q.s = p.s := Option.some.inj (q.parsed.symm.trans p.parsed)
  have next : read q.s.h q.s.extra other = some q.step.r := q.step.next
  rw [←same] at seen
  exact changed ((congrArg Graph.term (Option.some.inj (seen.symm.trans next))).trans
    (q.unique p))

#print axioms Program.reject
#print axioms Program.unique
#print axioms Valid.shared
#print axioms opened
end No.EventText.Subject.Tag
