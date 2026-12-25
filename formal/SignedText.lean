import SignedPlan
import CompareText

/- Decode one scalar LF family and a query. The same source determines
   both the plan and the integer predicates used to check an answer.
   Compiler temporaries never occur in the source semantics. -/
namespace No.SignedText
open FindText Record

inductive Op where
  | add | mul | sub
  deriving BEq, Hashable

def Op.eval : Op → Int → Int → Int
  | .add => (· + ·)
  | .mul => (· * ·)
  | .sub => (· - ·)

inductive Expr where
  | arg (i : Nat)
  | lit (z : Int)
  | bin (op : Op) (l r : Expr)

def Expr.eval (a : Array Int) : Expr → Int
  | .arg i => a[i]?.getD 0
  | .lit z => z
  | .bin op l r => op.eval (l.eval a) (r.eval a)

structure Atom where
  left : Expr
  right : Expr
  less : Bool
  negated : Bool

def Atom.holds (a : Array Int) (t : Atom) : Prop :=
  let x := t.left.eval a
  let y := t.right.eval a
  (if t.less then x < y else x ≠ y) ↔ t.negated = false

instance (a : Array Int) (t : Atom) : Decidable (t.holds a) := by
  unfold Atom.holds
  dsimp
  split <;> infer_instance

structure Arg where
  natural : Bool
  value : Option Int
  -- First occurrence in the query. Each underscore has its own index.
  origin : Nat

structure Query where
  name : String
  args : Array Arg
  atoms : Array Atom

-- The statement is independent of addresses, bias and storage width.
-- Repeated variables identify values, and fixed arguments pin them.
def Statement (q : Query) (a : Array Int) :=
  q.args.size = a.size ∧
    (∀ pair ∈ q.args.zip a,
      (pair.1.natural = true → 0 ≤ pair.2) ∧ a[pair.1.origin]? = some pair.2 ∧
      (pair.1.value = none ∨ pair.1.value = some pair.2)) ∧
    ∀ t ∈ q.atoms, t.holds a

instance (q : Query) (a : Array Int) : Decidable (Statement q a) := by
  unfold Statement
  infer_instance

private def integer (s : String) : Option Int := do
  guard (s.length ≤ 160)
  let z ← s.toInt?
  guard (toString z == s)
  return z

-- A syntactic widening is legal only on a natural operand. Its runtime
-- value is unchanged. Other mixed operations widen natural operands.
private def expr (vars : List String) (nat : Array Bool) :
    Nat → List String → Option (Expr × Bool × List String)
  | 0, _ | _, [] => none
  | fuel+1, "(" :: op :: tail => do
    let (x,nx,rest) ← expr vars nat fuel tail
    if op == "of_nat" then
      let ")" :: more := rest | failure
      guard nx
      return (x,false,more)
    let (y,ny,")" :: more) ← expr vars nat fuel rest | failure
    let kind ← match op with
      | "add" | "int_add" => some Op.add
      | "mul" | "int_mul" => some Op.mul
      | "sub" => some Op.sub
      | _ => none
    return (.bin kind x y,nx && ny && (op == "add" || op == "mul"),more)
  | _+1, s :: tail => do
    let i := vars.idxOf s
    if let some n := nat[i]? then return (.arg i,n,tail)
    let z ← integer s
    return (.lit z, decide (0 ≤ z), tail)

private def atom (vars : List String) (nat : Array Bool) (xs : List String) :
    Option (Atom × List String) := do
  let (negated,words) := match xs with
    | "not" :: "(" :: rest => (true,rest)
    | _ => (false,xs)
  let op :: more := words | failure
  guard (op ∈ ["lt", "ne", "int_lt", "int_ne"])
  let (x,_,rest) ← expr vars nat 256 more
  let (y,_,tail) ← expr vars nat 256 rest
  let t : Atom := ⟨x,y,op == "lt" || op == "int_lt",negated⟩
  if negated then
    let ")" :: after := tail | failure
    return (t,after)
  return (t,tail)

private def args (nat : Array Bool) (xs : List String) : Option (Array Arg) := do
  let mut result := #[]
  let mut names : Std.HashMap String Nat := {}
  let mut tail := xs
  for n in nat do
    let s :: more := tail | failure
    tail := more
    let i := result.size
    if s == "_" then result := result.push ⟨n,none,i⟩
    else if s.front.isUpper && identifier s then
      let j := names[s]?.getD i
      guard (nat[j]? == some n)
      result := result.push ⟨n,none,j⟩
      names := names.insert s j
    else
      let mut raw := s
      if s == "(" then
        let literal :: ")" :: rest := more | failure
        raw := literal
        tail := rest
      let x ← integer raw
      guard (x ≥ 0 ∨ (s == "(" && !n))
      result := result.push ⟨n,some x,i⟩
  guard (tail == ["."])
  return result

-- Only an enumerator can discharge a request for all answers.
def parse (source : String) (allowAll : Bool := false) : Option Query := do
  guard (source.utf8ByteSize ≤ 262144)
  let name :: ":" :: ty := tokens source | failure
  guard (constantName name)
  let mut nat := #[]
  let mut rest := ty
  for _ in [:4096] do
    let sort :: "->" :: tail := rest | break
    guard (sort == "int" || sort == "nat")
    nat := nat.push (sort == "nat")
    rest := tail
  let "type" :: "=" :: binder := rest | failure
  let vars := binder.take nat.size
  guard (!nat.isEmpty && vars.length == nat.size && vars.all identifier && vars.Nodup)
  let "=" :: ">" :: body := binder.drop nat.size | failure
  let mut atoms := #[]
  rest := body
  for _ in [:16384] do
    let (t,tail) ← atom vars nat rest
    atoms := atoms.push t
    rest := tail
    let "&" :: more := tail | break
    rest := more
  let "." :: "%query" :: goal := rest | failure
  let rel :: tail := if allowAll && goal.head? == some "all" then goal.drop 1 else goal | failure
  guard (name == rel)
  return ⟨name,← args nat tail,atoms⟩

-- Graph identity uses canonical query coordinates, not the values supplied
-- by a producer. Hash-cons only pure expressions and public literals.
private inductive Wire where
  | arg (i : Nat)
  | lit (value : Int)
  | bin (op : Op) (x y : Nat)
  deriving BEq, Hashable

private structure Builder where
  nodes : Array Wire := #[]
  gates : Array Gate := #[]
  memo : Std.HashMap Wire Nat := {}

private def put (w : Wire) : StateM Builder Nat := do
  let s ← get
  if let some j := s.memo[w]? then return j
  let j := s.nodes.size
  let gates := match w with
    | .bin .add x y => s.gates.push (.add x y j)
    | .bin .mul x y => s.gates.push (.mul x y j)
    | .bin .sub x y => s.gates.push (SignedPlan.sub x y j)
    | _ => s.gates
  set (⟨s.nodes.push w,gates,s.memo.insert w j⟩ : Builder)
  return j

private def lower (refs : Array Nat) : Expr → StateM Builder Nat
  | .arg i => pure (refs[i]?.getD 0)
  | .lit z => put (.lit z)
  | .bin op x y => do put (.bin op (← lower refs x) (← lower refs y))

private def allocate (q : Query) : StateM Builder (Array Nat) := do
  let mut refs := #[]
  for a in q.args do
    let i ← put (match a.value with
      | some z => .lit z
      | none => .arg a.origin)
    refs := refs.push i
    if a.natural then
      let bias ← put (.lit 0)
      modify fun s => { s with gates := s.gates.push (.le bias i) }
  for t in q.atoms do
    let x ← lower refs t.left
    let y ← lower refs t.right
    let g := if t.less then
        if t.negated then Gate.le y x else Gate.lt x y
      else if t.negated then Gate.eq x y else Gate.ne x y
    modify fun s => { s with gates := s.gates.push g }
  return refs

structure Problem where
  query : Query
  plan : SignedPlan.Plan
  wellFormed : plan.WellFormed
  private nodes : Array Wire
  private refs : Array Nat

private def encode (k : Nat) (x : Int) : Option Nat := do
  guard (-(Signed.bias k : Int) ≤ x ∧ x < (Signed.bias k : Int))
  return Signed.encode k x

def problem (width source : String) : Option Problem := do
  let bits ← TextRecord.number width
  guard (8 ≤ bits ∧ bits ≤ 256 ∧ bits % 8 = 0)
  let q ← parse source
  let (refs,s) := (allocate q).run {}
  let slots ← s.nodes.toList.mapM fun node => do
    match node with
    | .lit x => return some (← encode (bits-1) x)
    | _ => return none
  let p : SignedPlan.Plan := ⟨bits,slots,s.gates.toList⟩
  if h : p.WellFormed then
    guard (Compare.supported (SignedPlan.compile p))
    return ⟨q,p,h,s.nodes,refs⟩
  else failure

def Problem.ring (d : Problem) := Compare.compile (SignedPlan.compile d.plan)

-- Plan construction does not take a witness. Pin the width as well as
-- the query, and ensure the wire file is understood by the record reader.
theorem problem_ok {width source d} (ok : problem width source = some d) :
    parse source = some d.query ∧ TextRecord.number width = some d.plan.width ∧
    TextRecord.decodePlan (Compare.render d.ring) = some d.ring := by
  simp [problem,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨bits,size,_,q,parsed,h⟩ := ok
  split at h
  obtain ⟨slots,_,done⟩ := Option.bind_eq_some_iff.mp h
  split at done
  · simp [Option.bind_eq_some_iff,Compare.supported] at done
    obtain ⟨⟨_,_,decoded⟩,rfl⟩ := done
    exact ⟨parsed,size,decoded⟩
  · contradiction

private def inputs (d : Problem) (answer : Array Int) : Option (List Nat) := do
  let mut values : Array Int := #[]
  let mut words := #[]
  for node in d.nodes do
    let x ← match node with
      | .arg i => answer[i]?
      | .lit x => some x
      | .bin op i j => do pure (op.eval (← values[i]?) (← values[j]?))
    values := values.push x
    if let .lit _ := node then continue
    words := words.push (← encode d.plan.k x)
  return words.toList

def recover (d : Problem) (full : List Nat) : Option (Array Int) := do
  let cells ← fill d.plan.slots (full.take (d.plan.slots.count none))
  let a := cells.toArray
  d.refs.mapM fun i => do pure (Signed.decode d.plan.k (← a[i]?))

def build (d : Problem) (answer : Array Int) : Option (List Nat) := do
  let initial ← inputs d answer
  guard (Statement d.query answer)
  let extended ← SignedPlan.expand d.plan initial
  let full ← Compare.expand (SignedPlan.compile d.plan) extended
  guard (recover d full = some answer)
  return full

def planText (width source : String) : Option String := do
  return Compare.render (← problem width source).ring

def valuesText (width source answer : String) : Option String := do
  let d ← problem width source
  let [line] := TextRecord.lines answer | failure
  let "$values" :: args := line.splitOn " " | failure
  let full ← build d (← args.mapM integer).toArray
  return Compare.words full ++ "\n"

def link (width source ring record : String) : Option (Problem × Array Int) := do
  let d ← problem width source
  guard (TextRecord.decodePlan ring = some d.ring)
  let full ← Boundary.record d.ring record
  guard (check d.ring full)
  let a ← recover d full
  guard (Statement d.query a)
  return (d,a)

def certificate (q : Query) (a : Array Int) :=
  "%check decide : (" ++ String.intercalate " " (q.name :: a.toList.map toString) ++ ")."

def validate (width source ring record : String) : Option String := do
  let (d,a) ← link width source ring record
  return certificate d.query a

def Accepted (d : Problem) (a : Array Int) (full : List Nat) : Prop :=
  Statement d.query a ∧ recover d full = some a ∧ check d.ring full = true

theorem build_ok {d a full} (ok : build d a = some full) : Accepted d a full := by
  simp [build,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,_,holds,middle,_,h,recovered⟩ := ok
  obtain ⟨_,ready,positive,valid,eq⟩ := Compare.expand_iff.mp h
  refine ⟨holds,recovered,?_⟩
  rw [eq]
  exact (Compare.compile_iff ready positive _).mpr ⟨valid,rfl⟩

theorem signed_valid {d a full} (ok : Accepted d a full) :
    SignedPlan.valid d.plan (full.take (d.plan.slots.count none)) := by
  obtain ⟨_,h,_⟩ := (SignedPlan.ring_iff d.wellFormed).mp ok.2.2
  obtain ⟨xs,binding,fit,gates,_⟩ := (SignedPlan.expand_iff d.wellFormed).mp h
  exact ⟨xs,binding,fit,gates⟩

theorem link_iff {width source ring record d a} :
    link width source ring record = some (d,a) ↔
    problem width source = some d ∧ TextRecord.decodePlan ring = some d.ring ∧
      ∃ full, Boundary.record d.ring record = some full ∧ Accepted d a full := by
  simp [link,Option.bind_eq_some_iff,guard,Accepted]
  grind

theorem text_evidence {width source ring record out}
    (ok : validate width source ring record = some out) :
    ∃ d a full, problem width source = some d ∧
      parse source = some d.query ∧ TextRecord.number width = some d.plan.width ∧
      TextRecord.decodePlan ring = some d.ring ∧ Boundary.record d.ring record = some full ∧
      check d.ring full = true ∧ SignedPlan.valid d.plan (full.take (d.plan.slots.count none)) ∧
      recover d full = some a ∧ Statement d.query a ∧ out = certificate d.query a := by
  simp [validate,Option.bind_eq_some_iff] at ok
  obtain ⟨d,a,pass,rfl⟩ := ok
  obtain ⟨src,wire,full,input,h⟩ := link_iff.mp pass
  obtain ⟨parsed,size,_⟩ := problem_ok src
  exact ⟨d,a,full,src,parsed,size,wire,input,h.2.2,signed_valid h,h.2.1,h.1,rfl⟩

#print axioms problem_ok
#print axioms build_ok
#print axioms signed_valid
#print axioms link_iff
#print axioms text_evidence

end No.SignedText
