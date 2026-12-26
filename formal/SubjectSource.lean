import SubjectGraph
import DefinitionSource
import RawBounds
import SubjectRead

/- An opaque method per constructor at the generated motive, now
   retaining the erased subject in both conclusions and hypotheses. -/
namespace No.EventText.Subject
open Eliminators
open Explicit (Raw)
open Kernel (Grade)

-- The operator's indices and subject lie strictly inside the motive
-- binder. Substitute only that binder. In particular no anonymous
-- natural value stands in for any field or recursive child.
def methodType (h : Header) (d : DataBlock) (m : Rule) (c : Nat × Raw) :=
  instantiate [.atom (predicateKey h)] (d.params.length+1)
    (arm m d.family.id d.params.length c)

private def signatures (h : Header) (d : DataBlock) (m : Rule) (offset : Nat) :=
  d.family.ctors.zipIdx.map fun (c,i) => (methodKey h (offset+i),methodType h d m c)

def Goal (d : DataBlock) (scope : Telescope) (indices : List Raw) (subject : Raw) : Prop :=
  (scope = d.family.erased ++ [(.one,d.family.subject)] ∧
    indices = variables d.params.length 1 ∧ subject = .var 0) ∨
  (scope ≠ [] ∧ ∃ c ∈ d.family.ctors, telescope c.2 = (scope,apps (.atom d.family.id) indices) ∧
    subject = apps (.atom c.1) (variables scope.length 0)) ∨
  (scope = [] ∧ ∃ ns, (IndexPositive.Subject.read d subject).map Prod.fst = some ns ∧
    indices.mapM IndexPositive.Subject.natural = some ns)

def goalProof (d : DataBlock) (scope : Telescope) (indices : List Raw) (subject : Raw) :
    Option (PLift (Goal d scope indices subject)) := do
  if h : scope = d.family.erased ++ [(.one,d.family.subject)] ∧
      indices = variables d.params.length 1 ∧ subject = .var 0 then return ⟨.inl h⟩
  if h : scope ≠ [] ∧ d.family.ctors.any (fun c => decide
      (telescope c.2 = (scope,apps (.atom d.family.id) indices) ∧
        subject = apps (.atom c.1) (variables scope.length 0))) then
    return ⟨.inr (.inl (by simpa [List.any_eq_true] using h))⟩
  if closed : scope = [] then
    let ⟨ns,hit⟩ ← ((IndexPositive.Subject.read d subject).map Prod.fst).attach
    if ok : indices.mapM IndexPositive.Subject.natural = some ns then
      return ⟨.inr (.inr ⟨closed,ns,hit,ok⟩)⟩
  failure

structure Source where
  h : SubjectHeader
  d : DataBlock
  mode : Rule
  family : Global
  premises : List Global
  rows : List Global
  scope : Telescope
  indices : List Raw
  subject : Raw
  only : h.data = [d]
  natural : d.params = List.replicate d.params.length .nat
  dependent : mode = .dependent ∨ mode = .induction
  predKey : family.key = predicateKey h
  predKind : ∃ q, family.ty = products (d.family.erased ++ [(q,d.family.subject)]) .universe
  premiseKey : ∀ {i : Nat} {e : Global}, premises[i]? = some e → e.key = methodKey h i
  methodsAt : rows.map (fun g => (g.key,g.ty)) = signatures h d mode premises.length
  arity : indices.length = d.params.length
  goal_ok : Goal d scope indices subject
  readable : ∀ {j : Nat} {name : String} {f : Form}, d.ctors[j]? = some (name,f) →
    ∃ a, IndexEvents.readTy [] f = some a

theorem Source.declared (s : Source) : s.d ∈ s.h.data := by simp [s.only]

def Source.predicate (s : Source) := s.family.name
def Source.methods (s : Source) := s.rows.map Global.name
-- The algebra contains exactly one method per constructor. Additional
-- hypotheses, when requested, occupy real signature slots before it.
def Source.extra (s : Source) := s.family::s.rows
def Source.ledger (s : Source) := s.family::(s.premises ++ s.rows)

def Source.goal (s : Source) :=
  products s.scope (.app (apps (.atom (predicateKey s.h)) s.indices) s.subject)

def Source.binders (s : Source) := List.replicate s.scope.length "pi"

def bundle : List Raw → Raw
  | [] => .universe
  | [x] => x
  | x::y::xs => .pair x (bundle (y::xs))

-- Projection through a right-associated handler tuple. The same route
-- gives both forward reduction and the evaluator's choice of head.
theorem bundle_route {rel : Raw → Raw → Prop}
    (left : ∀ {h a b}, rel h (.pair a b) → rel (.proj true h) a)
    (right : ∀ {h a b}, rel h (.pair a b) → rel (.proj false h) b)
    {i : Nat} {ts xs : List Raw} {h g a t}
    (same : ts.length = xs.length)
    (branch : Eliminators.project h i ts = some (g,a))
    (slot : xs[i]? = some t) (start : rel h (bundle xs)) :
    rel g t := by
  induction i generalizing h ts xs with
  | zero =>
    cases ts with
    | nil => contradiction
    | cons y ts =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        cases slot
        cases ts <;> cases xs <;> simp at same
        · cases branch
          exact start
        · cases branch
          exact left start
  | succ i ih =>
    cases ts with
    | nil => contradiction
    | cons y ts =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have next : rel (.proj false h) (bundle xs) := by
          cases xs with
          | nil => simp at slot
          | cons => exact right start
        exact ih (Nat.succ.inj same) branch slot next

theorem bundle_projection {env : Prefix} {i : Nat} {ts xs : List Raw} {h g a t}
    (same : ts.length = xs.length)
    (branch : Eliminators.project h i ts = some (g,a))
    (slot : xs[i]? = some t) (start : Forward env h (bundle xs)) :
    Forward env g t :=
  bundle_route (rel:=Forward env) (fun step => .trans (.proj step) .left)
    (fun step => .trans (.proj step) .right) same branch slot start

theorem applied {env : Prefix} {a b} (step : Forward env a b) (xs) :
    Forward env (apps a xs) (apps b xs) := by
  induction xs generalizing a b with
  | nil => exact step
  | cons y ys ih => exact ih (.app step .refl)

def Source.motive (s : Source) :=
  let k := s.d.params.length+1
  closeLams k (apps (.atom (predicateKey s.h)) (variables k 0))

def Source.term (s : Source) :=
  let head := Raw.atom (operatorKey s.h s.ledger s.d s.mode)
  let methods := bundle (s.rows.map fun g => Raw.atom g.key)
  closeLams s.scope.length (apps head ([s.motive] ++ s.indices ++ [s.subject,methods]))

theorem Source.method_count (s : Source) : s.methods.length = s.d.ctors.length := by
  have size := congrArg List.length s.methodsAt
  simpa [signatures,Source.methods,DataBlock.family,dataFamily] using size

theorem Source.method_at (s : Source) {i name ty}
    (hit : s.d.ctors[i]? = some (name,ty)) :
    ∃ g, s.extra[i+1]? = some g ∧ g.key = methodKey s.h (s.premises.length+i) ∧
      g.ty = methodType s.h s.d s.mode (objectKey (s.d.first+i),ty.dataRaw) := by
  have result := congrArg (fun xs => xs[i]?) s.methodsAt
  simp [signatures,List.getElem?_map,List.getElem?_zipIdx,(s.d.constructorAt hit).1] at result
  obtain ⟨g,entry,key,body⟩ := result
  exact ⟨g,entry,key,body⟩

-- The ordinary declaration reader owns everything through the constructor dedent.
-- Its temporary goal supplies a fresh name for the context window.
-- The suffix reader below checks the real target independently.
structure Window (text : String) (lex : String → List String := LFSyntax.tokens) where
  h : SubjectHeader
  data : List String
  suffix : List String
  original : lex text = data ++ suffix
  context : String
  visible : LFSyntax.tokens context = data ++ ["%synth",h.name,":","nat",";"]
  parsed : subjectHeader context = some h

-- Reconstruct the context with real declaration and constructor lines.
-- The second tokenization below checks that rendering preserved it.
private def renderWindow (front : List String) : String := Id.run do
  let mut out := ""
  let mut block := false
  let mut typed := false
  let mut header := false
  let mut newline := true
  for t in front do
    if t == ";" then
      newline := true
    else if t == "<dedent>" then
      block := false
    else
      if newline then
        if !out.isEmpty then out := out.push '\n'
        if block then out := out ++ "  "
      else out := out.push ' '
      out := out ++ t
      if t == "%data" then header := true
      if header && t == ":" then typed := true
      newline := header && typed && t == "where"
      if newline then
        block := true
        typed := false
        header := false
  return out

def context (text : String) (lex : String → List String := LFSyntax.tokens) :
    Option (Window text lex) := do
  guard (text.utf8ByteSize ≤ 262144)
  let words := lex text
  let pre := words.takeWhile (· != "<dedent>")
  let "<dedent>" :: ";" :: suffix := words.drop pre.length | failure
  let "%synth" :: name :: ":" :: _ := suffix.dropWhile (· != "%synth") | failure
  let data := pre ++ ["<dedent>",";"]
  let front := data ++ ["%synth",name,":","nat",";"]
  let window := renderWindow front
  let ⟨h,parsed⟩ ← (subjectHeader window).attach
  if ok : words = data ++ suffix ∧ h.name = name ∧ LFSyntax.tokens window = front then
    return ⟨h,data,suffix,ok.1,window,by rw [ok.2.1]; exact ok.2.2,parsed⟩
  else failure

abbrev Symbols := Std.HashMap String Symbol

private def resolve (syms : Symbols) (vars : List String) (name : String) : Option Raw := do
  if let some i := vars.idxOf? name then return .var i
  if name = "type" then return .universe
  if name.front.isDigit then
    guard (name.length ≤ 78)
    let n ← name.toNat?
    guard (n < 2^256 ∧ name = toString n)
    return .num n
  return (← syms[name]?).head

-- Source syntax has braces exactly at the hidden operands of a
-- constructor or predicate. Earlier pi and arrow binders both count.
private def hidden (h : SubjectHeader) (pred : List String) (fn : Raw) : Bool := Id.run do
  let (.atom k,args) := spine fn | return false
  if k = predicateKey h then return pred[args.length]? == some "implicit"
  if k % 3 != 2 then return false
  let some (_,form) := h.objects[k/3]? | return false
  return (objectFields h (k/3) form)[args.length]?.any (·.1 == "implicit")

private def binder (xs : List String) : Option (Grade × List String) := do
  let first :: rest := xs | failure
  let (q,names) := match first with
    | "0" => (Grade.zero,rest)
    | "1" => (.one,rest)
    | "w" => (.many,rest)
    | _ => (.many,xs)
  guard (!names.isEmpty && names.all fun x => LFSyntax.identifier x && x != "_")
  return (q,names)

structure Heading where
  name : String
  ty : Raw
  binders : List String

def Heading.atKey (x : Heading) (key : Nat) : Global := ⟨x.name,key,x.ty,x.binders⟩

-- A computed family application can occur in a binder domain as
-- well as the conclusion. Both use the same nearest-variable and
-- visibility checks and return control at the next delimiter.
abbrev Operand := (String → Option Raw) → (Raw → Bool) → List String → Option (Raw × List String)

private def expression (h : SubjectHeader) (syms : Symbols) (pred vars : List String)
    (operand : Operand) (stops xs : List String) : Option (Raw × List String) := do
  let leaf := resolve syms vars
  let implicitArg := hidden h pred
  if let some (t,rest) := operand leaf implicitArg xs then
    guard (CoreReduct.fitsFields t [])
    return (t,rest)
  let (t,_,rest) ← SourceOverlay.readApplication leaf implicitArg stops xs
  return (t,rest)

-- The suffix has first-order domains, named pi groups, hidden natural
-- parameters and ordinary arrows. Anonymous domains still occupy a slot.
def declaration (h : SubjectHeader) (syms : Symbols) (pred : List String)
    (tokens : List String) (operand : Operand := fun _ _ _ => none) :
    Option (Heading × List String) := do
  let name :: ":" :: body := tokens | failure
  guard (LFSyntax.constantName name)
  let mut rest := body
  let mut vars : List String := []
  let mut fields : Telescope := []
  let mut tags : List String := []
  let mut group := false
  let mut used := 0
  for _ in [:256] do
    if !group && rest.head? == some "pi" then
      group := true
      rest := rest.tail
    let implicitArg := rest.head? == some "{"
    if group || implicitArg then
      let openTag :: next := rest | failure
      guard (openTag = if group then "(" else "{")
      let names := next.takeWhile (· != ":")
      let ":" :: src := next.drop names.length | failure
      let (grade,slots) ← binder names
      guard (vars.length + slots.length < 256)
      let (dom,more) ← expression h syms pred vars operand [")","}"] src
      used := used + ((CoreReduct.dimensions dom).1+1) * slots.length
      guard (used < 32768)
      if group then
        let ")" :: tail := more | failure
        if tail.head? == some "." then
          group := false
          rest := tail.tail
        else rest := tail
      else
        let "}" :: "->" :: tail := more | failure
        guard (grade = .zero ∧ dom = .nat)
        rest := tail
      for (x,i) in slots.zipIdx do
        vars := x :: vars
        fields := (grade,lift i 0 dom) :: fields
        tags := (if implicitArg then "implicit" else "pi") :: tags
    else
      let (t,next) ← expression h syms pred vars operand ["->","-o",";"] rest
      let sep :: tail := next | failure
      if sep == ";" then
        let result := products fields.reverse t
        guard (CoreReduct.fitsFields result [])
        return (⟨name,result,tags.reverse⟩,tail)
      guard (sep == "->" || sep == "-o")
      used := used + (CoreReduct.dimensions t).1 + 1
      guard (used < 32768)
      vars := "" :: vars
      fields := (if sep == "-o" then Grade.one else Grade.many,t) :: fields
      tags := "arrow" :: tags
      rest := tail
  failure

def methods (h : SubjectHeader) (d : DataBlock) (syms : Symbols) (pred : List String)
    (tokens : List String) (operand : Operand := fun _ _ _ => none) (offset : Nat := 0) :
    Option (List Global × Heading) := do
  let mut rows := #[]
  let mut rest := tokens
  let mut size := 0
  for i in [:d.ctors.length] do
    let (x,tail) ← declaration h syms pred rest operand
    guard (!x.binders.contains "implicit")
    size := size + (CoreReduct.dimensions x.ty).1
    guard (size ≤ 32768)
    rows := rows.push (x.atKey (methodKey h (offset+i)))
    rest := tail
  let "%synth" :: target := rest | failure
  let (goal,[]) ← declaration h syms pred target operand | failure
  guard (goal.name = h.name ∧ size + (CoreReduct.dimensions goal.ty).1 ≤ 32768)
  return (rows.toList,goal)

-- The parsed method signatures retain their original product tags.
-- Their raw domains, grades, induction premises and conclusions must
-- agree with the corresponding full generated arm.
private def suffix (count : Nat) (h : SubjectHeader) (m : Rule) (tokens : List String) :
    Option {s : Source // s.h = h ∧ s.mode = m} := do
  match declared : h.data with
  | [d] =>
    if data : (m = .dependent ∨ m = .induction) ∧
        d.params = List.replicate d.params.length .nat then
      let (pred,tail) ← declaration h (← dictionary h []) [] tokens
      let family := pred.atKey (predicateKey h)
      let some (q,_) := (telescope pred.ty).1.getLast? | failure
      guard (count ≤ 4096)
      let syms ← dictionary h [family]
      let mut rest := tail
      let mut prior := #[]
      for _ in [:count] do
        let (x,more) ← declaration h syms pred.binders rest
        guard (!x.binders.contains "implicit")
        prior := prior.push x
        rest := more
      let premises := prior.toList.zipIdx.map fun (x,i) => x.atKey (methodKey h i)
      have registered : ∀ {i : Nat} {e : Global}, premises[i]? = some e → e.key = methodKey h i := by
        intro i e hit
        simp [premises,List.getElem?_zipIdx] at hit
        obtain ⟨_,_,rfl⟩ := hit
        rfl
      let (rows,goal) ← methods h d syms pred.binders rest (offset:=premises.length)
      let table ← dictionary h (family::(premises ++ rows))
      guard (table.size ≤ 4096 && !table.contains h.name)
      let (scope, .app fn subject) := telescope goal.ty | failure
      let (head,indices) := spine fn
      guard (head = .atom (predicateKey h) ∧ goal.binders = List.replicate scope.length "pi")
      if typed : pred.ty = products (d.family.erased ++ [(q,d.family.subject)]) .universe ∧
          rows.map (fun g => (g.key,g.ty)) = signatures h d m premises.length ∧
          indices.length = d.params.length ∧
          d.ctors.all (fun c => (IndexEvents.readTy [] c.2).isSome) then
        let ⟨shape⟩ ← goalProof d scope indices subject
        let s : Source := ⟨h,d,m,family,premises,rows,scope,indices,subject,declared,
          data.2,data.1,rfl,⟨q,typed.1⟩,registered,typed.2.1,typed.2.2.1,shape,
          fun hit => Option.isSome_iff_exists.mp
            (List.all_eq_true.mp typed.2.2.2 _ (List.mem_of_getElem? hit))⟩
        guard (CoreReduct.fitsFields s.term [])
        return ⟨s,rfl,rfl⟩
    failure
  | _ => failure

-- Extra opaque assumptions are opt-in. The ordinary parser still
-- expects the method sequence immediately after the predicate.
def sourceWith (count : Nat) (text : String) (m : Rule) : Option Source := do
  let window ← context text
  return (← suffix count window.h m window.suffix).val

def source := sourceWith 0

theorem source_prefix {text m s count} (ok : sourceWith count text m = some s) :
    s.mode = m ∧ ∃ w : Window text, s.h = w.h ∧
      LFSyntax.tokens text = w.data ++ w.suffix ∧
      LFSyntax.tokens w.context = w.data ++ ["%synth",s.h.name,":","nat",";"] ∧
      subjectHeader w.context = some s.h := by
  obtain ⟨w,_,part⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨a,same,mode⟩,_,done⟩ := Option.bind_eq_some_iff.mp part
  cases done
  exact ⟨mode,w,same,w.original,by rw [same]; exact w.visible,by rw [same]; exact w.parsed⟩

theorem mode_ok {text m s} (ok : source text m = some s) :
    m = .dependent ∨ m = .induction := (source_prefix ok).1 ▸ s.dependent

def Matches (h : Header) (d : DataBlock) (m : Rule) (extra : List Global)
    (goal : Raw) (binders : List String) (term : Raw) (g : Graph) : Prop :=
  g.name = h.name ∧ g.goal = goal ∧ g.binders = binders ∧ g.term = term ∧
  g.termBinders = [] ∧ d.operatorName m ∈ g.uses ∧
  ∀ e ∈ extra, ∃ row ∈ g.declarations, row.name = e.name ∧ row.symbol = e.symbol

def matchesOutput (h : Header) (d : DataBlock) (m : Rule) (extra : List Global)
    (goal : Raw) (binders : List String) (term : Raw) (g : Graph) : Bool :=
  decide (g.name = h.name ∧ g.goal = goal ∧ g.binders = binders ∧ g.term = term ∧
    g.termBinders = [] ∧ d.operatorName m ∈ g.uses) &&
  extra.all fun e => g.declarations.any fun row => row.name == e.name && row.symbol == e.symbol

theorem matchesOutput_iff (h d m extra goal binders term g) :
    matchesOutput h d m extra goal binders term g = true ↔
      Matches h d m extra goal binders term g := by
  simp [Matches,matchesOutput,List.all_eq_true,List.any_eq_true,and_assoc]

abbrev Aligned (s : Source) := Matches s.h s.d s.mode s.extra s.goal s.binders s.term

def aligns (s : Source) := matchesOutput s.h s.d s.mode s.extra s.goal s.binders s.term

def accept (text dag : String) (m : Rule) : Bool :=
  (source text m).any fun s => (read s.h s.ledger dag).any (aligns s)

theorem accepted {text dag m} (ok : accept text dag m) :
    ∃ s g, source text m = some s ∧ read s.h s.ledger dag = some g ∧ s.mode = m ∧ Aligned s g := by
  simp only [accept,Option.any_eq_true] at ok
  obtain ⟨s,src,g,graph,same⟩ := ok
  refine ⟨s,g,src,graph,(source_prefix src).1,?_⟩
  exact (matchesOutput_iff ..).mp same

theorem Aligned.operator {s g dag} (same : Aligned s g) (graph : read s.h s.ledger dag = some g) :
    ∃ row ∈ g.declarations, row.name = s.d.operatorName s.mode ∧
      generatedSymbol s.d s.mode (operatorKey s.h s.ledger s.d s.mode) = some row.symbol := by
  obtain ⟨_,_,_,row,_,mem,name,facts⟩ := read_registered graph same.2.2.2.2.2.1
  obtain ⟨table,env,found⟩ := facts.registered
  rw [name] at found
  exact ⟨row,mem,name,operator_exact env s.only s.dependent found⟩

#print axioms Source.method_at
#print axioms source_prefix
#print axioms accepted
#print axioms Aligned.operator
end No.EventText.Subject
