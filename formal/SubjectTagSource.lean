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
  LFSyntax.Lexer.scan text.toList "" [] false (LFSyntax.Lexer.marks ++ "<>,")

private def branch (leaf : String → Option Raw) (arity : Nat)
    (xs : List String) : Option (Nat × List String) := do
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

#print axioms source_prefix
end No.EventText.Subject.Tag
