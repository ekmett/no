import SubjectTag

/- Infer a constructor tag from the result of its declared method.
   Read each hypothesis at its own lexical depth, then compare
   every selector with the complete table in constructor order. -/
namespace No.EventText.Subject.Tag
open Eliminators
open Explicit (Raw)

structure Source where
  h : SubjectHeader
  d : DataBlock
  mode : Rule
  family : Global
  rows : List Global
  scope : Telescope
  goal : Raw
  labels : List Nat
  only : h.data = [d]
  natural : d.params = List.replicate d.params.length .nat
  dependent : mode = .dependent ∨ mode = .induction
  predKey : family.key = predicateKey h
  predKind : family.ty = .pi .many .nat .universe
  count : labels.length = d.ctors.length
  readable : ∀ {j : Nat} {name : String} {f : Form}, d.ctors[j]? = some (name,f) →
    ∃ a, IndexEvents.readTy [] f = some a
  methodsAt : rows.map (fun g => (g.key,g.ty)) = signatures h d mode labels

def Source.extra (s : Source) := s.family::s.rows
def Source.binders (s : Source) := List.replicate s.scope.length "pi"

private def tags (h : Header) (rows : List Global) : Option (List Nat) :=
  rows.mapM fun g => do
    let .app (.atom k) (.num n) := (telescope g.ty).2 | failure
    guard (k = predicateKey h)
    return n

-- The full LF grammar also delimits additive bundles. Only this
-- reader opts in to their punctuation.
def tokens (text : String) :=
  LFSyntax.tokensWith (LFSyntax.Lexer.marks ++ "<>") text

private def branch (leaf : String → Option Raw) (arity : Nat)
    (xs : List String) : Option (Nat × List String) := do
  let xs ← LFSyntax.lambdaBody xs
  let names := xs.take arity
  guard (names.length = arity ∧ names.all LFSyntax.identifier)
  let rest := xs.drop arity
  let body ← if arity = 0 then some rest else do
    let "=>" :: tail := rest | failure
    pure tail
  let n :: tail := body | failure
  let .num label ← leaf n | failure
  return (label,tail)

-- A single lambda in argument position needs parentheses. In a
-- bundle each branch is already delimited by its enclosing pair.
private def arms (leaf : String → Option Raw) (single : Bool) :
    List Nat → List String → Option (List Nat × List String)
  | [],_ => failure
  | [arity],xs => do
    if single && arity != 0 then
      let "(" :: rest := xs | failure
      let (tag,")"::tail) ← branch leaf arity rest | failure
      return ([tag],tail)
    let (tag,tail) ← branch leaf arity xs
    return ([tag],tail)
  | a::b::bs,"<"::xs => do
    let (tag,","::next) ← branch leaf a xs | failure
    let (tags,">"::tail) ← arms leaf false (b::bs) next | failure
    return (tag::tags,tail)
  | _,_ => failure

-- A child may precede other fields and hypotheses. Resolve its name
-- and every index in the full current scope, including anonymous arrows.
-- Preserve the written selector even when later methods supply its tags.
private def selector (h : Header) (d : DataBlock) : Operand := fun leaf hidden xs => do
  let p :: "(" :: op :: "{" :: ty :: "}" :: args := xs | failure
  guard (leaf p = some (.atom (predicateKey h)) ∧
    leaf op = some (.atom (objectKey d.caseSlot)) ∧ leaf ty = some .nat)
  let mut tail := args
  let mut indices := #[]
  for _ in [:d.params.length] do
    let "{" :: more := tail | failure
    let (x,_,"}"::rest) ← SourceOverlay.readApplication leaf hidden ["}"] more | failure
    indices := indices.push x
    tail := rest
  let x :: body := tail | failure
  let .var i ← leaf x | failure
  let arities := d.family.ctors.map fun c => (telescope c.2).1.length
  let (labels,")"::rest) ← arms leaf true arities body | failure
  return (.app (.atom (predicateKey h)) (select d labels indices.toList (.var i)),rest)

private def suffix (h : SubjectHeader) (m : Rule) (tokens : List String) :
    Option {s : Source // s.h = h ∧ s.mode = m} := do
  match declared : h.data with
  | [d] =>
    if data : (m = .dependent ∨ m = .induction) ∧
        d.params = List.replicate d.params.length .nat then
      let (pred,tail) ← declaration h (← dictionary h []) [] tokens
      let family := pred.atKey (predicateKey h)
      let (rows,goal) ← Subject.methods h d (← dictionary h [family]) pred.binders tail (selector h d)
      let table ← dictionary h (family::rows)
      guard (table.size ≤ 4096 && !table.contains h.name)
      let labels ← tags h rows
      let (scope,.app (.atom k) value) := telescope goal.ty | failure
      guard (k = predicateKey h ∧ goal.binders = List.replicate scope.length "pi")
      match value with
      | .num _ => pure ()
      | _ => guard (scope = d.family.erased ++ [(.one,d.family.subject)] ∧
          value = select d labels (variables d.params.length 1) (.var 0))
      if typed : pred.ty = .pi .many .nat .universe ∧ pred.binders = ["arrow"] ∧
          rows.map (fun g => (g.key,g.ty)) = signatures h d m labels ∧
          labels.length = d.ctors.length ∧
          d.ctors.all (fun c => (IndexEvents.readTy [] c.2).isSome) then
        let s : Source := ⟨h,d,m,family,rows,scope,goal.ty,labels,declared,
          data.2,data.1,rfl,typed.1,typed.2.2.2.1,
          fun hit => Option.isSome_iff_exists.mp
            (List.all_eq_true.mp typed.2.2.2.2 _ (List.mem_of_getElem? hit)),
          typed.2.2.1⟩
        return ⟨s,rfl,rfl⟩
    failure
  | _ => failure

def source (text : String) (m : Rule) : Option Source := do
  let w ← context text tokens
  return (← suffix w.h m w.suffix).val

theorem source_prefix {text m s} (ok : source text m = some s) :
    s.mode = m ∧ ∃ w : Window text tokens, s.h = w.h := by
  obtain ⟨w,_,part⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,same,mode⟩,_,done⟩ := Option.bind_eq_some_iff.mp part
  cases done
  exact ⟨mode,w,same⟩

-- Read the application from the graph because a computed goal
-- can name just the result tag, omitting the original subject.
def Source.call (s : Source) (indices : List Raw) (x : Raw) :=
  let head := Raw.atom (operatorKey s.h s.extra s.d s.mode)
  let handlers := bundle (s.rows.map fun g => Raw.atom g.key)
  closeLams s.scope.length (apps head ([motive s.h s.d s.labels] ++ indices ++ [x,handlers]))

def Source.written (s : Source) (indices : List Raw) (x : Raw) :=
  products s.scope (.app (.atom (predicateKey s.h)) (select s.d s.labels indices x))

def Source.result (s : Source) (k : Nat) :=
  products s.scope (.app (.atom (predicateKey s.h)) (.num k))

theorem Source.method_at (s : Source) {i name ty}
    (hit : s.d.ctors[i]? = some (name,ty)) :
    ∃ g k, s.extra[i+1]? = some g ∧ s.labels[i]? = some k ∧ g.key = methodKey s.h i ∧
      g.ty = methodType s.h s.d s.mode s.labels (objectKey (s.d.first+i),ty.dataRaw) k := by
  have lt : i < s.labels.length := by rw [s.count]; exact (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨k,entry⟩ : ∃ k, s.labels[i]? = some k := ⟨_,List.getElem?_eq_getElem lt⟩
  have relation := congrArg (fun xs => xs[i]?) s.methodsAt
  simp [signatures,List.getElem?_map,List.getElem?_zipIdx,paired (s.d.constructorAt hit).1 entry] at relation
  obtain ⟨g,actual,key,body⟩ := relation
  exact ⟨g,k,actual,entry,key,body⟩

inductive Conclusion (s : Source) (indices : List Raw) (x : Raw) : Prop
  | openTerm : s.goal = s.written indices x → Conclusion s indices x
  | tag {j : Nat} {c : Nat × Raw} {k : Nat} {xs : List Raw} : s.d.family.ctors[j]? = some c → s.labels[j]? = some k →
      x = apps (.atom c.1) xs → xs.length = (telescope c.2).1.length →
      indices.map indexKey = (indicesAt c xs).map indexKey → s.goal = s.result k →
      Conclusion s indices x

private def conclusion (s : Source) (indices : List Raw) (x : Raw) :
    Option (PLift (Conclusion s indices x)) := do
  if openTerm : s.goal = s.written indices x then return ⟨.openTerm openTerm⟩
  match head : spine x with
  | (.atom key,xs) =>
    let j := key/3 - s.d.first
    let ⟨c,slot⟩ ← s.d.family.ctors[j]?.attach
    let ⟨k,entry⟩ ← s.labels[j]?.attach
    if ok : c.1 = key ∧ xs.length = (telescope c.2).1.length ∧
        indices.map indexKey = (indicesAt c xs).map indexKey ∧ s.goal = s.result k then
      return ⟨.tag slot entry (by rw [ok.1,← spine_eq x,head]) ok.2.1 ok.2.2.1 ok.2.2.2⟩
    failure
  | _ => failure

def Source.selector (s : Source) : Global :=
  ⟨s.d.operatorName .simple,objectKey s.d.caseSlot,s.d.caseType.dataRaw,visibility s.d.caseType⟩

structure Request (s : Source) (g : Graph) where
  indices : List Raw
  subject : Raw
  arity : indices.length = s.d.params.length
  valid : Goal s.d s.scope indices subject
  result : Conclusion s indices subject
  ordinary : ∃ row ∈ g.declarations, row.name = s.selector.name ∧ row.symbol = s.selector.symbol
  aligned : Matches s.h s.d s.mode s.extra s.goal s.binders (s.call indices subject) g

def request (s : Source) (g : Graph) : Option (Request s g) := do
  let t ← strip s.scope.length g.term
  let _ :: x :: rest := (spine t).2.reverse | failure
  let _ :: indices := rest.reverse | failure
  let ⟨valid⟩ ← goalProof s.d s.scope indices x
  let ⟨result⟩ ← conclusion s indices x
  if ok : indices.length = s.d.params.length ∧
      g.declarations.any (fun row => row.name == s.selector.name && row.symbol == s.selector.symbol) ∧
      matchesOutput s.h s.d s.mode s.extra s.goal s.binders (s.call indices x) g then
    return ⟨indices,x,ok.1,valid,result,by simpa [List.any_eq_true] using ok.2.1,
      (matchesOutput_iff ..).mp ok.2.2⟩
  failure

def accept (text dag : String) (m : Rule) : Bool :=
  (source text m).any fun s => (read s.h s.extra dag).any fun g => (request s g).isSome

theorem accepted {text dag m} (ok : accept text dag m) :
    ∃ s g, source text m = some s ∧ read s.h s.extra dag = some g ∧ s.mode = m ∧
      Nonempty (Request s g) := by
  simp only [accept,Option.any_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨s,src,g,graph,r,_⟩ := ok
  exact ⟨s,g,src,graph,(source_prefix src).1,⟨r⟩⟩

#print axioms Source.method_at
#print axioms accepted
#print axioms source_prefix
end No.EventText.Subject.Tag

-- A conditional report on the two existing LF readers. It never
-- accepts event evidence or discharges the named methods.
namespace No.EventText.Subject
open Eliminators (Rule)

structure Requirement where
  ctor : String
  method : String
  tag : Option Nat

structure Report where
  goal : String
  operator : String
  predicate : String
  selector : Option String
  requirements : List Requirement

def requirements (d : DataBlock) (rows : List Global) (tags : List Nat) :=
  (d.ctors.zip rows).zipIdx.map fun ((c,e),j) => Requirement.mk c.1 e.name tags[j]?

def report (s : Source) : Report :=
  ⟨s.h.name,s.d.operatorName s.mode,s.family.name,none,requirements s.d s.rows []⟩

def tagReport (s : Tag.Source) : Report :=
  ⟨s.h.name,s.d.operatorName s.mode,s.family.name,some s.selector.name,
     requirements s.d s.rows s.labels⟩

private def inspectMode (text dag : String) (mode : Rule) : Option Report :=
    ((source text mode).filter fun s => (read s.h s.ledger dag).any (aligns s)).map report <|>
    ((Tag.source text mode).filter fun s =>
      (read s.h s.extra dag).any fun g => (Tag.request s g).isSome).map tagReport

def inspect (text dag : String) : Option Report :=
  indexedModes.findSome? (inspectMode text dag)

-- Dropping the report recovers exactly the existing checks.
theorem inspect_erases (text dag : String) :
    (inspect text dag).isSome =
      indexedModes.any (fun m => accept text dag m || Tag.accept text dag m) := by
  have step (mode : Rule) :
      (inspectMode text dag mode).isSome = (accept text dag mode || Tag.accept text dag mode) := by
    simp [inspectMode,accept,Tag.accept]
  unfold inspect
  generalize indexedModes = modes
  induction modes with
  | nil => rfl
  | cons mode modes ih =>
    rw [List.findSome?_cons,List.any_cons,← step]
    cases inspectMode text dag mode <;> simp [ih]

theorem inspect_origin {text dag result} (ok : inspect text dag = some result) :
    (∃ mode s, source text mode = some s ∧ accept text dag mode ∧ result = report s) ∨
    (∃ mode s, Tag.source text mode = some s ∧ Tag.accept text dag mode ∧ result = tagReport s) := by
  obtain ⟨m,_,picked⟩ := List.exists_of_findSome?_eq_some ok
  simp only [inspectMode,Option.orElse_eq_orElse,Option.orElse_eq_or,Option.or_eq_some_iff,Option.map_eq_some_iff,Option.filter_eq_some_iff] at picked
  rcases picked with ⟨s,⟨src,graph⟩,rfl⟩ | ⟨_,s,⟨src,graph⟩,rfl⟩
  · exact .inl ⟨m,s,src,by simpa [accept,src] using graph,rfl⟩
  · exact .inr ⟨m,s,src,by simpa [Tag.accept,src] using graph,rfl⟩

def Report.render (r : Report) : String :=
  let predicate := match r.selector with
    | some op => s!"predicate {r.predicate} via {op}"
    | none => s!"predicate {r.predicate}"
  let branches := r.requirements.map fun b =>
    let tag := match b.tag with
      | none => ""
      | some k => s!" (tag {k})"
    s!"requires {b.method} for {b.ctor}{tag}"
  String.intercalate "\n" ([s!"matched {r.goal} via {r.operator}",predicate] ++ branches ++
    ["LF replay unchecked. Run no-check --verify-proof DAG SOURCE separately."])

#print axioms inspect_erases
#print axioms inspect_origin
end No.EventText.Subject
