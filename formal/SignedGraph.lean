import SignedText
import CoreText
import GraphRows

/- A signed proof can also carry the LF checker's explicit declaration,
   application and query. Read the same de Bruijn syntax as CoreText,
   assigning each global and signed literal its actual graph address. -/
namespace No.SignedGraph
open SignedText
open Explicit (Raw Entry)
open EventText (Visit number postorder tableBody)

inductive Symbol where
  | scalar (natural : Bool)
  | int (value : Int)
  | widen
  | binary (op : SignedText.Op) (natural : Bool)
  | test (less natural : Bool)
  deriving DecidableEq

abbrev Symbols := Std.HashMap Nat Symbol

def symbol (σ : Symbols) : Raw → Option Symbol
  | .atom i => σ[i]?
  | _ => none

private def primitive : String → Option Symbol
  | "nat" => some (.scalar true)
  | "int" => some (.scalar false)
  | "of_nat" => some .widen
  | "add" => some (.binary .add true)
  | "mul" => some (.binary .mul true)
  | "int_add" => some (.binary .add false)
  | "int_mul" => some (.binary .mul false)
  | "sub" => some (.binary .sub false)
  | "lt" => some (.test true true)
  | "ne" => some (.test false true)
  | "int_lt" => some (.test true false)
  | "int_ne" => some (.test false false)
  | _ => none

-- Constants denote the checked operations only at their installed types.
private def accepts (σ : Symbols) : Symbol → Raw → Bool
  | .scalar _, .universe => true
  | .widen, .pi .one x y =>
    symbol σ x == some (.scalar true) && symbol σ y == some (.scalar false)
  | .binary _ n, .pi .one x (.pi .one y z) =>
    symbol σ x == some (.scalar n) && y == x && z == x
  | .test _ n, .pi .zero x (.pi .zero y .universe) =>
    symbol σ x == some (.scalar n) && y == x
  | _, _ => false

-- Variables in an LF term count back from the last argument.
def operand (σ : Symbols) (sorts : Array Bool) : Raw → Option Operand
  | .var k => do
    guard (k < sorts.size)
    let i := sorts.size - 1 - k
    return .arg i (← sorts[i]?)
  | .num n => some (.lit n true)
  | .atom i => do
    let .int z ← σ[i]? | failure
    return .lit z false
  | .app (.app op a) b => do
    let .binary kind n ← symbol σ op | failure
    let x ← operand σ sorts a
    let y ← operand σ sorts b
    guard (x.natural = n ∧ y.natural = n)
    return .bin kind n x y
  | .app op a => do
    guard (symbol σ op = some .widen)
    let x ← operand σ sorts a
    guard x.natural
    return .widen x
  | _ => failure

private def comparison (σ : Symbols) (sorts : Array Bool) (neg : Bool) :
    Raw → Option SignedText.Atom
  | .app (.app op a) b => do
    let .test lt n ← symbol σ op | failure
    let x ← operand σ sorts a
    let y ← operand σ sorts b
    guard (x.natural = n ∧ y.natural = n)
    return ⟨x,y,n,lt,neg⟩
  | _ => failure

private def atom (σ : Symbols) (sorts : Array Bool) : Raw → Option SignedText.Atom
  | .neg t => comparison σ sorts true t
  | t => comparison σ sorts false t

-- The LF operator & associates to the left. A conjunction on the right
-- or a second negation would require a different source derivation.
def formula (σ : Symbols) (sorts : Array Bool) : Raw → Option (Array SignedText.Atom)
  | .both a b => return (← formula σ sorts a).push (← atom σ sorts b)
  | t => return #[← atom σ sorts t]

private def body (σ : Symbols) : List Bool → Raw → Raw → Option Raw
  | [], .universe, t => some t
  | n::ns, .pi .many a b, .lam t => do
    guard (symbol σ a = some (.scalar n))
    body σ ns b t
  | _,_,_ => none

-- The ground goal can use a closed arithmetic term or a numeral.
-- No open variables or new definitions are available here.
def tuple (σ : Symbols) (family : Nat) : List Bool → Raw → Option (Array Int)
  | [], .atom i => if i == family then some #[] else none
  | n::ns, .app f x => do
    let a ← tuple σ family ns f
    let t ← operand σ #[] x
    guard (t.natural = n)
    return a.push (t.erase.eval #[])
  | _,_ => none

-- An outer of_nat belongs to the caller's pattern and must be visible
-- in the proof. Interior arithmetic is checked by the input equations.
private def supplied (σ : Symbols) : List Bool → Raw → Bool
  | [],_ => true
  | cast::more,.app f x =>
    (!cast || match x with
       | .app coerce _ => symbol σ coerce == some .widen
       | _ => false) && supplied σ more f
  | _,_ => false

structure Graph where
  symbols : Symbols
  term : Raw
  family : Nat
  goal : Raw
  inputs : Array Int

-- Share the ordinary node grammar and canonical first-visit check with
-- the existing graph readers. One declaration supplies the entire body.
def decode (q : Application) (text : String) : Option Graph := do
  let back := (← tableBody "NO-LF-1" text 262144).reverse
  let count := q.args.size - q.arity
  let inputIds ← ((back.take count).reverse.mapM fun row => do
    let ["input",i] := row.splitOn " " | failure
    number i)
  let footer :: rest := back.drop count | failure
  let ["check",goal,proof] := footer.splitOn " " | failure
  guard ((rest.take q.rows.length).reverse = q.rows)
  let rows := rest.drop q.rows.length
  let mut seen : Std.HashSet String := ∅
  let mut nodes : Array Entry := #[]
  let mut order : Array Visit := #[]
  let mut σ : Symbols := ∅
  let mut decl : Option (Nat × Raw) := none
  let sorts := q.family.sorts
  for row in rows.reverse do
    guard (nodes.size < 16384 && !seen.contains row)
    seen := seen.insert row
    let i := nodes.size
    let fields := row.splitOn " "
    let get := fun x => do pure (← nodes[← number x]?).raw
    let ordinary := fun fs => Explicit.node nodes [] (fun _ _ => none) fs
    let named : Entry := ⟨.atom i,1,1⟩
    let (entry,refs) ← match fields with
      | ["const",name,a] => do
        let c ← primitive name
        guard (accepts σ c (← get a))
        σ := σ.insert i c
        pure (named,[a])
      | ["int",value] => do
        σ := σ.insert i (.int (← integer value))
        pure (named,[])
      | ["def",name,a,t] => do
        guard (name = q.family.name ∧ decl.isNone)
        decl := some (i,← body σ sorts.toList (← get a) (← get t))
        pure (named,[a,t])
      | ["type"] | ["decide"] => do pure (← ordinary fields,[])
      | ["num",value] => do
        guard ((← integer value) ≥ 0)
        pure (← ordinary fields,[])
      | ["var",k] => do
        let _ ← number k
        pure (← ordinary fields,[])
      | ["lam",x] | ["not",x] => do pure (← ordinary fields,[x])
      | ["app",x,y] | ["with",x,y] => do pure (← ordinary fields,[x,y])
      | ["arrow",g,x,y] => do pure (← ordinary ["pi",g,x,y],[x,y])
      | _ => failure
    guard (entry.size ≤ 32768 ∧ entry.depth ≤ 256)
    nodes := nodes.push entry
    order := order.push ⟨(← refs.mapM number).map (·+1),true⟩
  let a ← number goal
  let t ← number proof
  guard (postorder order ([a+1,t+1] ++ inputIds.map (·+1)))
  let .decide := (← nodes[t]?).raw | failure
  let (head,term) ← decl
  let goal := (← nodes[a]?).raw
  guard (supplied σ q.casts.toList.reverse goal)
  let inputs ← inputIds.mapM fun i => do
    let .int z ← σ[i]? | failure
    pure z
  return ⟨σ,term,head,goal,inputs.toArray⟩

-- The graph comparison does not depend on the ring encoding.
def readGraph (q : Application) (text : String) : Option (Graph × Array Int) := do
  let g ← decode q text
  let sorts := q.family.sorts
  guard (formula g.symbols sorts g.term = some q.family.atoms)
  let shown ← tuple g.symbols g.family sorts.toList.reverse g.goal
  return (g,shown)

def matchGraph (q : Application) (a : Array Int) (text : String) : Option Graph := do
  let (g,shown) ← readGraph q text
  guard (shown = q.shown a ∧ g.inputs = q.hidden a)
  return g

def validate (width source ring record text : String) : Option String := do
  let (d,a) ← link width source ring record
  let _ ← matchGraph d.call a text
  return certificate d a

-- The interpretation below has no source names, origin map or plan
-- inputs. It looks up the graph variable at its actual lexical depth.
abbrev Env := List (Bool × Int)
def binders (sorts : Array Bool) (a : Array Int) : Env :=
  (sorts.zip a).toList.reverse

inductive Value (σ : Symbols) (ρ : Env) : Raw → Bool → Int → Prop where
  | localVar : ρ[k]? = some (n,x) → Value σ ρ (.var k) n x
  | nat (k : Nat) : Value σ ρ (.num k) true k
  | int : σ[i]? = some (.int z) → Value σ ρ (.atom i) false z
  | widen : symbol σ f = some .widen → Value σ ρ a true x →
      Value σ ρ (.app f a) false x
  | binary : symbol σ f = some (.binary op n) → Value σ ρ a n x → Value σ ρ b n y →
      Value σ ρ (.app (.app f a) b) n (op.eval x y)

inductive States (σ : Symbols) (ρ : Env) : Raw → Prop → Prop where
  | test : symbol σ f = some (.test lt n) → Value σ ρ a n x → Value σ ρ b n y →
      States σ ρ (.app (.app f a) b) (if lt then x < y else x ≠ y)
  | neg : States σ ρ t p → States σ ρ (.neg t) (¬ p)
  | both : States σ ρ t p → States σ ρ u q → States σ ρ (.both t u) (p ∧ q)

inductive Applied (σ : Symbols) (family : Nat) : List Bool → Raw → Array Int → Prop where
  | head : Applied σ family [] (.atom family) #[]
  | arg : Applied σ family ns f a → Value σ [] t n x →
      Applied σ family (n::ns) (.app f t) (a.push x)

variable {sorts : Array Bool} {a : Array Int} {σ : Symbols}

theorem value {t x} (size : sorts.size = a.size) (hit : operand σ sorts t = some x) :
    Value σ (binders sorts a) t x.natural (x.erase.eval a) := by
  induction t using operand.induct generalizing x with
  | case1 k =>
    rw [operand] at hit
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp hit
    have lt : k < sorts.size := by simpa [guard] using ok
    obtain ⟨n,slot,pair⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : Operand.arg (sorts.size-1-k) n = x := Option.some.inj pair
    apply Value.localVar
    have len : (sorts.zip a).toList.length = sorts.size := by simp [size]
    rw [binders,List.getElem?_reverse (by omega),len,Array.getElem?_toList,
        Array.getElem?_eq_getElem (by simp [size] <;> omega),Array.getElem_zip]
    simp [Operand.natural,Operand.erase,Expr.eval,
      Array.getElem?_eq_getElem (xs:=a) (i:=sorts.size-1-k) (by omega),
      ← (Array.getElem?_eq_some_iff.mp slot).choose_spec]
  | case2 j =>
    simp [operand] at hit
    subst x
    exact .nat _
  | case3 i =>
    simp [operand,Option.bind_eq_some_iff] at hit
    obtain ⟨c,lookup,h⟩ := hit
    split at h <;> try contradiction
    cases h
    exact .int lookup
  | case4 op u w i j =>
    rw [operand] at hit
    obtain ⟨_,head,ok⟩ := Option.bind_eq_some_iff.mp hit
    split at ok <;> try contradiction
    simp [Option.bind_eq_some_iff,guard] at ok
    obtain ⟨l,hl,r,hr,⟨el,er⟩,rfl⟩ := ok
    have left := i hl
    have right := j hr
    rw [el] at left
    rw [er] at right
    exact .binary head left right
  | case5 op u no ih =>
    rw [operand.eq_def] at hit
    split at hit <;> try contradiction
    · grind
    simp [Option.bind_eq_some_iff,guard] at hit
    obtain ⟨head,l,hl,n,rfl⟩ := hit
    rename_i _ _ _ _ eq
    cases eq
    have h := ih hl
    rw [n] at h
    exact .widen head h
  | case6 =>
    rw [operand.eq_def] at hit
    split at hit <;> try contradiction
    all_goals grind

private theorem comparison_ok {r t neg}
    (size : sorts.size = a.size) (hit : comparison σ sorts neg r = some t) :
    States σ (binders sorts a) (if neg then .neg r else r) (t.holds a) := by
  unfold comparison at hit
  split at hit <;> try contradiction
  obtain ⟨_,head,ok⟩ := Option.bind_eq_some_iff.mp hit
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff,guard] at ok
  obtain ⟨l,hl,u,hu,⟨el,er⟩,rfl⟩ := ok
  have left := value size hl
  have right := value size hu
  rw [el] at left
  rw [er] at right
  have valid := States.test head left right
  cases neg
  · simpa [Atom.holds,Atom.left,Atom.right] using valid
  · simpa [Atom.holds,Atom.left,Atom.right] using valid.neg

private theorem atom_ok {r t}
    (size : sorts.size = a.size) (hit : atom σ sorts r = some t) :
    States σ (binders sorts a) r (t.holds a) := by
  unfold atom at hit
  split at hit <;> exact comparison_ok size hit

theorem pointwise {r ts}
    (size : sorts.size = a.size) (read : formula σ sorts r = some ts) :
    States σ (binders sorts a) r (∀ t ∈ ts, t.holds a) := by
  induction r using formula.induct generalizing ts with
  | case1 x y ih =>
    simp [formula,Option.bind_eq_some_iff] at read
    obtain ⟨prev,h,t,ht,rfl⟩ := read
    simpa [Array.mem_push,or_imp,forall_and] using (ih h).both (atom_ok size ht)
  | case2 r no =>
    rw [formula.eq_def] at read
    split at read
    · grind
    simp [Option.bind_eq_some_iff] at read
    obtain ⟨t,ht,rfl⟩ := read
    simpa using atom_ok size ht

theorem applied {head ns goal} (ok : tuple σ head ns goal = some a) :
    Applied σ head ns goal a := by
  induction ns,goal using tuple.induct head generalizing a with
  | case1 i eq =>
    obtain rfl := beq_iff_eq.mp eq
    simp [tuple] at ok
    subst a
    exact .head
  | case2 i ne => simp [tuple,ne] at ok
  | case3 n ns f t ih =>
    simp [tuple,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨xs,prev,x,hit,rfl,rfl⟩ := ok
    exact .arg (ih prev) (value (a:=#[]) rfl hit)
  | case4 => rw [tuple.eq_def] at ok; split at ok <;> grind

-- A scoped expression has at most one sort and value. A widening and
-- a binary application cannot overlap at the same graph address.
theorem Value.unique {ρ r i j x y} (left : Value σ ρ r i x) (right : Value σ ρ r j y) :
    i = j ∧ x = y := by
  induction left generalizing j y with
  | localVar a => cases right; grind
  | nat => cases right; exact ⟨rfl,rfl⟩
  | int => cases right; grind
  | widen f arg ih =>
    cases right with
    | widen _ t => exact ⟨rfl,(ih t).2⟩
    | binary => contradiction
  | binary f _ _ l r =>
    cases right with
    | widen => contradiction
    | binary g a b =>
      obtain ⟨rfl,rfl⟩ := Symbol.binary.inj (Option.some.inj (f.symm.trans g))
      rw [(l a).2,(r b).2]
      trivial

theorem States.unique {ρ r p q} (a : States σ ρ r p) (b : States σ ρ r q) : p = q := by
  induction a generalizing q with
  | test f l r =>
    cases b with
    | test g a b =>
      obtain ⟨rfl,rfl⟩ := Symbol.test.inj (Option.some.inj (f.symm.trans g))
      rw [(l.unique a).2,(r.unique b).2]
  | neg _ ih => cases b; congr 1; solve_by_elim
  | both _ _ l r => cases b; congr 1 <;> solve_by_elim

-- The signed relation and the LF body agree independently of the chosen
-- witness. The ring record still supplies the pins, aliases and bounds.
def Graph.means (g : Graph) (q : Application) (xs : Array Int) :=
  States g.symbols (binders q.family.sorts xs) g.term True

theorem matchGraph_ok {q : Application} {a g text} (realized : q.Realizes a)
    (ok : matchGraph q a text = some g) :
    decode q text = some g ∧
      Applied g.symbols g.family q.family.sorts.toList.reverse g.goal (q.shown a) ∧
      g.inputs = q.hidden a ∧
      (∀ xs : Array Int, q.arity = xs.size →
        (g.means q xs ↔ ∀ t ∈ q.family.atoms, t.holds xs)) ∧
      g.means q (q.shown a) := by
  simp [matchGraph,readGraph,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨g,read,same,args,rfl⟩,⟨rfl,inputs⟩,rfl⟩ := ok
  have valid := realized.2.2.1
  have law (xs : Array Int) (size : q.arity = xs.size) :
      g.means q xs ↔ ∀ t ∈ q.family.atoms, t.holds xs := by
    have eq := pointwise (a:=xs) size same
    constructor
    · intro h
      exact Eq.mpr (eq.unique h) trivial
    · intro h
      unfold Graph.means
      rw [← eq_true h]
      exact eq
  exact ⟨read,applied args,inputs,law,(law _ valid.1).mpr valid.2⟩

-- A checked graph already supplies every coordinate needed by the
-- signed builder. Its width checks include the intermediate results.
def graphValues (width source text : String) : Option (List Nat) := do
  let d ← problem width source
  let (g,shown) ← readGraph d.call text
  build d (shown ++ g.inputs)

theorem Applied.size {head ns goal} (ok : Applied σ head ns goal a) :
    ns.length = a.size := by
  induction ok <;> simp_all

private theorem read_arity {q : Application} {text g shown}
    (read : readGraph q text = some (g,shown)) : q.arity = shown.size := by
  simp [readGraph,Option.bind_eq_some_iff,guard] at read
  obtain ⟨_,_,_,args,_⟩ := read
  simpa [Application.arity] using (applied args).size

-- A graph alone supplies both halves of the row. Check the source
-- bindings and computed arguments too, before grouping by the goal.
def coordinates (q : Application) (text : String) : Option (Array Int × Array Int) := do
  let (g,shown) ← readGraph q text
  guard (Statement q.query (shown ++ g.inputs))
  return (shown,g.inputs)

theorem coordinates_ok {source all q text shown hidden}
    (parsed : Application.parse source all = some q)
    (ok : coordinates q text = some (shown,hidden)) :
    q.Realizes (shown ++ hidden) ∧ ∃ g, decode q text = some g ∧
      Applied g.symbols g.family q.family.sorts.toList.reverse g.goal shown ∧
      g.inputs = hidden ∧ g.means q shown := by
  simp [coordinates,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨g,shown,read,stmt,rfl,rfl⟩ := ok
  have real := (Application.realizes_iff parsed).mp stmt
  have arity := read_arity read
  have matched : matchGraph q (shown ++ g.inputs) text = some g := by
    simp [matchGraph,read,guard,Application.shown,Application.hidden,arity]
  obtain ⟨decoded,args,_,_,truth⟩ := matchGraph_ok real matched
  exact ⟨real,g,decoded,by simpa [Application.shown,arity] using args,rfl,
    by simpa [Application.shown,arity] using truth⟩

theorem graphValues_ok {width source text full}
    (ok : graphValues width source text = some full) :
    ∃ d g shown, problem width source = some d ∧ readGraph d.call text = some (g,shown) ∧
      Accepted d (shown ++ g.inputs) full ∧
      ∀ ring record, TextRecord.decodePlan ring = some d.ring →
        Boundary.record d.ring record = some full →
        validate width source ring record text = some (certificate d (shown ++ g.inputs)) := by
  simp [graphValues,Option.bind_eq_some_iff] at ok
  obtain ⟨d,src,g,shown,read,h⟩ := ok
  refine ⟨d,g,shown,src,read,build_ok h,?_⟩
  intro ring record plan opened
  have link := (link_build_iff (a := shown ++ g.inputs)).mpr
    ⟨src,plan,full,opened,h⟩
  have arity := read_arity read
  simp [validate,link,matchGraph,read,guard,Application.shown,Application.hidden,arity]

theorem linked {width source ring record text out}
    (ok : validate width source ring record text = some out) :
    ∃ d a g, link width source ring record = some (d,a) ∧
      decode d.call text = some g ∧ Statement d.query a ∧ d.call.Realizes a ∧
      Applied g.symbols g.family d.call.family.sorts.toList.reverse g.goal (d.call.shown a) ∧
      g.inputs = d.call.hidden a ∧
      (∀ xs : Array Int, d.call.arity = xs.size →
        (g.means d.call xs ↔ ∀ t ∈ d.call.family.atoms, t.holds xs)) ∧
      g.means d.call (d.call.shown a) ∧ out = certificate d a := by
  simp [validate,Option.bind_eq_some_iff] at ok
  obtain ⟨d,a,built,⟨g,matched⟩,rfl⟩ := ok
  obtain ⟨src,_,_,_,original⟩ := link_build_iff.mp built
  have stmt := (build_ok original).1
  have realized := (Application.realizes_iff (problem_ok src).1).mp
    (d.source ▸ stmt : Statement d.call.query a)
  obtain ⟨read,args,inputs,law,truth⟩ := matchGraph_ok realized matched
  exact ⟨d,a,g,built,read,stmt,realized,args,inputs,law,truth,rfl⟩

#print axioms graphValues_ok
#print axioms coordinates_ok
#print axioms matchGraph_ok
#print axioms value
#print axioms pointwise
#print axioms applied
#print axioms Value.unique
#print axioms States.unique
#print axioms linked

end No.SignedGraph
