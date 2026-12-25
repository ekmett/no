import SelectedSpine
import SelectorReplay

/- The input, immediate output and resource record determine the
   selected method. The optional final graph only observes that term. -/
namespace No.EventText.Subject
open Eliminators Usage
open Explicit (Raw)
open Replay

namespace Replay
variable {src dag after : String} {s : Site} {g : Graph} (p : Receipt src dag after s g)

def Site.selection (s : Site) (result : Raw) : Option Raw := do
  let method ← strip s.scope.length result
  return closeLams s.scope.length (selectMethod method)

def Receipt.selected : Option Raw := s.selection p.r.term

def observedHead (s : Site) (out : Graph) :=
  (strip s.scope.length out.term).map fun t => (spine t).1

def Receipt.matchesSelection (text : String) : Bool :=
  (read s.h s.ledger text).any fun out =>
    let head := observedHead s out
    decide (out.name = p.r.name ∧ out.goal = p.r.goal ∧ out.binders = p.r.binders ∧
      out.termBinders = [] ∧ p.selected = some out.term) &&
    s.extra.all fun e => decide (head = some e.symbol.head →
      out.declarations.any (fun row => row.name == e.name && row.symbol == e.symbol))

private theorem Receipt.observation {text} (ok : p.matchesSelection text) :
    ∃ out, read s.h s.ledger text = some out ∧ Checked s.h s.ledger text out ∧
      Roots s.h s.ledger text out ∧ out.name = s.h.name ∧ out.goal = s.goal ∧
      out.binders = List.replicate s.scope.length "pi" ∧ out.termBinders = [] ∧
      p.selected = some out.term ∧ ∀ e ∈ s.extra, observedHead s out = some e.symbol.head →
        ∃ row ∈ out.declarations, row.name = e.name ∧ row.symbol = e.symbol := by
  simp [matchesSelection,Option.any_eq_true,List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨out,hit,⟨name,goal,bs,terms,exact⟩,visible⟩ := ok
  exact ⟨_,hit,Subject.checked hit,read_roots hit,name.trans p.result.1,
    goal.trans p.result.2.1,bs.trans p.result.2.2.1,terms,exact,
    fun e mem eq => (visible e mem).resolve_left (not_not_intro eq)⟩

def Site.algebra (s : Site) := bundle (s.extra.tail.map fun e => Raw.atom e.key)

theorem Site.route {s : Site} {j : Nat} {e : Global} {fn a}
    (width : s.extra.tail.length = s.d.family.ctors.length)
    (located : s.extra[j+1]? = some e)
    (projected : Eliminators.project s.algebra j
      (s.d.family.ctors.map (arm s.mode s.d.family.id s.d.family.indices.length)) =
        some (fn,a)) : Selection fn (.atom e.key) := by
  have known : s.extra.tail[j]? = some e := by simpa using located
  apply bundle_route (rel:=Selection) (fun step => .left step .same)
    (fun step => .right step .same) _ projected _ (Selection.same (t:=s.algebra))
  · simp only [List.length_map,width]
  · simp only [List.getElem?_map,known,Option.map_some]

-- Both predicate forms use the very same occurrence in the original
-- graph. The selected application contains the original method's
-- operands in order, with its recursive calls still suspended.
def Receipt.Chosen (subject motive : Raw)
    (method : Nat → Form → Declaration → Prop) : Prop :=
  ∃ j name f xs row e fn target,
    let c := (objectKey (s.d.first+j),Form.dataRaw f)
    let args := arguments s.mode s.d.family.id s.op c motive s.algebra xs
    s.d.ctors[j]? = some (name,f) ∧
    subject = apps (.atom c.1) xs ∧
    method j f row ∧ row ∈ g.declarations ∧ s.extra[j+1]? = some e ∧ row.name = e.name ∧
    row.symbol = e.symbol ∧
    ArmGrades s.d s.mode c e.ty ∧
    g.goal = products s.scope target ∧
    p.r.term = closeLams s.scope.length (apps fn args) ∧
    p.selected = some (closeLams s.scope.length (apps row.symbol.head args)) ∧
    Picked s.rules (s.signature g) s.scope target fn args e p.right

theorem strip_lams (n : Nat) (t : Raw) : strip n (closeLams n t) = some t := by
  induction n <;> simp_all [closeLams,strip]

theorem Receipt.choose {tape record subject motive j name f xs row e fn a b}
    (method : Nat → Form → Declaration → Prop)
    (opened : p.opens tape record)
    (sound : s.rules.Sound (installed s.h.data))
    (target : g.goal = products s.scope (.app a b))
    (width : s.extra.tail.length = s.d.family.ctors.length)
    (slot : s.d.ctors[j]? = some (name,f))
    (count : List.length xs = (telescope f.dataRaw).1.length)
    (head : subject = apps (.atom (objectKey (s.d.first+j))) xs)
    (member : method j f row) (fromGraph : row ∈ g.declarations)
    (located : s.extra[j+1]? = some e) (same : row.name = e.name)
    (address : row.symbol = e.symbol)
    (grades : ArmGrades s.d s.mode (objectKey (s.d.first+j),f.dataRaw) row.symbol.ty)
    (projected : let branch := arm s.mode s.d.family.id s.d.family.indices.length
      Eliminators.project s.algebra j (s.d.family.ctors.map branch) =
        some (fn,branch (objectKey (s.d.first+j),f.dataRaw)))
    (current : let c := (objectKey (s.d.first+j),f.dataRaw)
      p.r.term = closeLams s.scope.length
        (apps fn (arguments s.mode s.d.family.id s.op c motive s.algebra xs))) :
    p.Chosen subject motive method := by
  let c := (objectKey (s.d.first+j),f.dataRaw)
  let args := arguments s.mode s.d.family.id s.op c motive s.algebra xs
  obtain ⟨_,_,_,_,ok⟩ := p.opened opened
  have paid := (p.charges ok).2.run_eq .skip
  have decl := p.actual e (List.mem_of_getElem? located)
  have route := Site.route width located projected
  have profile : ArmGrades s.d s.mode c e.ty := by rw [address] at grades; exact grades
  have saturated : args.length = (telescope e.ty).1.length := by
    have size := (Eliminators.principal s.d.valid_products
      (List.mem_of_getElem? (s.d.constructorAt slot).1) s.mode s.op motive s.algebra xs count).2.1
    unfold ArmGrades at profile
    rw [s.d.indexCount] at size
    simpa only [List.length_map] using size.trans
      (show (telescope (arm s.mode s.d.family.id s.d.params.length c)).1.length =
        (telescope e.ty).1.length by simpa using congrArg List.length profile.symm)
  have before := p.outgoing
  unfold Site.check at before
  rw [target,current] at before
  have picked := pick (σ:=s.signature g) (e:=e) sound before (congrFun paid) route decl saturated
  refine ⟨j,name,f,xs,row,e,fn,_,slot,head,member,fromGraph,located,same,address,profile,target,current,?_,picked⟩
  unfold selected Site.selection
  rw [current,strip_lams,address]
  exact congrArg (fun t => some (closeLams s.scope.length t)) picked.2.1

-- The method keeps its name, type and binder visibility in the
-- smaller result graph. No equality of node addresses is assumed.
theorem Receipt.at_graph {subject motive method text}
    (typed : p.Chosen subject motive method) (seen : p.matchesSelection text) :
    ∃ out, read s.h s.ledger text = some out ∧ Checked s.h s.ledger text out ∧
      Roots s.h s.ledger text out ∧ ∃ j f prior next v,
        method j f prior ∧ prior ∈ g.declarations ∧ next ∈ out.declarations ∧
        next.name = prior.name ∧ next.symbol = prior.symbol ∧
        observedHead s out = some next.symbol.head ∧
        Has (s.signature g) out.term g.goal v ∧ run p.right = run v := by
  obtain ⟨out,trace,valid,roots,_,_,_,_,found,present⟩ := p.observation seen
  obtain ⟨j,_,f,_,row,e,_,_,_,_,actual,fromGraph,slot,name,sym,_,goal,_,expected,choice⟩ := typed
  obtain ⟨_,_,_,_,_,_,_,_,_,scope,same⟩ := choice
  have term := Option.some.inj (found.symm.trans expected)
  have head : observedHead s out = some e.symbol.head := by
    simp only [observedHead,term,sym,strip_lams,Option.map_some,spine_apps,Global.symbol,spine]
  obtain ⟨next,hit,label,address⟩ := present e (List.mem_of_getElem? slot) head
  refine ⟨out,trace,valid,roots,j,f,row,next,_,actual,fromGraph,hit,label.trans name.symm,
    address.trans sym.symm,by rw [address]; exact head,?_,same⟩
  rw [term,sym,goal]
  exact scope.full

#print axioms Receipt.at_graph
#print axioms Receipt.choose
end Replay

variable {src dag after tape record : String} {mode : Rule}

theorem Replay.Program.chosen (p : Replay.Program src dag after mode)
    (opened : p.step.opens tape record) :
    p.step.Chosen p.s.subject p.s.motive (MethodAt p.s p.g) := by
  obtain ⟨_,cert,delivered⟩ := p.origin
  obtain ⟨j,name,f,xs,row,fn,slot,count,subject,_,atRow,picked,result,_⟩ := delivered
  have actual := atRow
  obtain ⟨fromGraph,e,located,same,symbol,_⟩ := atRow
  have width : p.s.rows.length = p.s.d.family.ctors.length := by
    simpa [Source.methods,DataBlock.family,dataFamily] using p.s.method_count
  exact p.step.choose (MethodAt p.s p.g) opened (plain _) cert.aligned.2.1
    width slot count subject actual fromGraph located same symbol
      actual.grades picked result

theorem Tag.Program.chosen (p : Tag.Program src dag after mode)
    (opened : p.step.opens tape record) :
    p.step.Chosen p.req.subject p.s.p (fun j f row => ∃ k, Tag.MethodAt p.s p.g j f k row) := by
  obtain ⟨_,body,active⟩ := p.req.active p.step.active
  obtain ⟨j,name,f,k,row,xs,fn,slot,count,subject,_,atRow,picked,rfl,_⟩ := active
  obtain ⟨_,goal⟩ := p.req.target
  have tag := atRow
  obtain ⟨fromGraph,_,e,located,same,symbol,_⟩ := atRow
  exact p.step.choose (fun j f row => ∃ k, Tag.MethodAt p.s p.g j f k row)
    opened (Tag.sound _) goal p.s.width slot count subject ⟨k,tag⟩ fromGraph located same symbol
      (tag.grades slot) picked body

#print axioms Replay.Program.chosen
#print axioms Tag.Program.chosen
end No.EventText.Subject
