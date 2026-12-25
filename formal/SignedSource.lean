import ScalarNames
import DecimalText

/- Decode one scalar LF family and a query. The same source determines
   both the plan and the integer predicates used to check an answer.
   Compiler temporaries never occur in the source semantics. -/
namespace No.SignedText
open LFSyntax

inductive Op where
  | add | mul | sub
  deriving DecidableEq, Hashable

def Op.eval : Op → Int → Int → Int
  | .add => (· + ·)
  | .mul => (· * ·)
  | .sub => (· - ·)

inductive Expr where
  | arg (i : Nat)
  | lit (z : Int)
  | bin (op : Op) (l r : Expr)
  deriving DecidableEq

def Expr.eval (a : Array Int) : Expr → Int
  | .arg i => a[i]?.getD 0
  | .lit z => z
  | .bin op l r => op.eval (l.eval a) (r.eval a)

-- The integer plan forgets the distinction between a natural operation
-- and a widened one. Keep that distinction for comparison with LF terms.
inductive Operand where
  | arg (i : Nat) (natural : Bool)
  | lit (z : Int) (natural : Bool)
  | widen (x : Operand)
  | bin (op : Op) (natural : Bool) (x y : Operand)
  deriving DecidableEq

def Operand.natural : Operand → Bool
  | .arg _ n | .lit _ n | .bin _ n .. => n
  | .widen _ => false

def Operand.promote (x : Operand) (natural : Bool) :=
  if x.natural && !natural then widen x else x

def Operand.erase : Operand → Expr
  | .arg i _ => .arg i
  | .lit z _ => .lit z
  | .widen x => x.erase
  | .bin op _ x y => .bin op x.erase y.erase

@[simp] theorem Operand.erase_promote (x : Operand) (n : Bool) :
    (x.promote n).erase = x.erase := by
  unfold promote
  split <;> rfl

structure Atom where
  lhs : Operand
  rhs : Operand
  natural : Bool
  less : Bool
  negated : Bool
  deriving DecidableEq

def Atom.left (t : Atom) := t.lhs.erase
def Atom.right (t : Atom) := t.rhs.erase

def Atom.holds (a : Array Int) (t : Atom) : Prop :=
  let x := t.left.eval a
  let y := t.right.eval a
  (if t.less then x < y else x ≠ y) ↔ t.negated = false

-- Membership may evaluate the same body for many candidate tuples.
-- Evaluate directly so the erased tree is never rebuilt per candidate.
def Operand.run (a : Array Int) : Operand → Int
  | .arg i _ => a[i]?.getD 0
  | .lit z _ => z
  | .widen x => x.run a
  | .bin op _ x y => op.eval (x.run a) (y.run a)

theorem Operand.run_eq (a : Array Int) (x : Operand) : x.run a = x.erase.eval a := by
  induction x <;> simp_all [run,erase,Expr.eval]

instance (a : Array Int) (t : Atom) : Decidable (t.holds a) := by
  unfold Atom.holds Atom.left Atom.right
  rw [← Operand.run_eq,← Operand.run_eq]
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

-- Repeated variables identify values, and fixed arguments pin them.
def Bindings (args : Array Arg) (a : Array Int) :=
  ∀ pair ∈ args.zip a,
    (pair.1.natural = true → 0 ≤ pair.2) ∧ a[pair.1.origin]? = some pair.2 ∧
    (pair.1.value = none ∨ pair.1.value = some pair.2)

-- The statement is independent of addresses, bias and storage width.
def Statement (q : Query) (a : Array Int) :=
  q.args.size = a.size ∧ Bindings q.args a ∧ ∀ t ∈ q.atoms, t.holds a

instance (q : Query) (a : Array Int) : Decidable (Statement q a) := by
  unfold Statement Bindings
  infer_instance

def integerDigits : Nat := 160

def integer (s : String) : Option Int := do
  guard (s.length ≤ integerDigits)
  let z ← s.toInt?
  guard (DecimalText.signed z == s)
  return z

-- The limit counts every character, including a minus sign.
-- Source syntax tokenizes a unary minus separately, so the signed
-- zero literal distinguished there is independent of bare words.
theorem integer_iff (s : String) (z : Int) :
    integer s = some z ↔ s = DecimalText.signed z ∧ s.length ≤ integerDigits := by
  constructor
  · intro h
    simp [integer,guard,Option.bind_eq_some_iff] at h
    grind
  · rintro ⟨rfl,fit⟩
    simp [integer,guard,fit,DecimalText.read_signed]

theorem read_limit (z : Int) :
    integer (DecimalText.signed z) = some z ↔
      z.natAbs < 10^(integerDigits - if z < 0 then 1 else 0) := by
  rw [integer_iff,DecimalText.signed_iff]
  have enough : (if z < 0 then 1 else 0) < integerDigits := by split <;> decide
  simp [enough]

#guard Id.run do
  let n := (10 : Int)^(integerDigits-1)
  return integer (DecimalText.signed n) == some n &&
    integer (DecimalText.signed (1-n)) == some (1-n) &&
    (integer (DecimalText.signed (-n))).isNone &&
    (integer (DecimalText.signed (10*n))).isNone &&
    (["-0","00","+1","-01","-", "１２"]).all (integer · |>.isNone)

#print axioms integer_iff
#print axioms read_limit

-- A syntactic widening is legal only on a natural operand. Its runtime
-- value is unchanged. Other mixed operations widen natural operands.
private def expr (vars : Slots) (nat : Array Bool) :
    Nat → List String → Option (Operand × List String)
  | 0, _ | _, [] => none
  | fuel+1, "(" :: op :: tail => do
    if op == "(" || op == "-" || vars.contains op || tail.head? == some ")" then
      let (x,")" :: more) ← expr vars nat fuel (op :: tail) | failure
      return (x,more)
    let (x,rest) ← expr vars nat fuel tail
    if op == "of_nat" then
      let ")" :: more := rest | failure
      guard x.natural
      return (.widen x,more)
    let (y,")" :: more) ← expr vars nat fuel rest | failure
    let kind ← match op with
      | "add" | "int_add" => some Op.add
      | "mul" | "int_mul" => some Op.mul
      | "sub" => some Op.sub
      | _ => none
    let n := x.natural && y.natural && (op == "add" || op == "mul")
    return (.bin kind n (x.promote n) (y.promote n),more)
  | _+1, "-" :: digits :: tail => return (.lit (- (← integer digits)) false,tail)
  | _+1, s :: tail => do
    let i := vars.getD s nat.size
    if let some n := nat[i]? then return (.arg i n,tail)
    return (.lit (← integer s) true,tail)

private def atom (vars : Slots) (nat : Array Bool) (xs : List String) :
    Option (Atom × List String) := do
  let (negated,words) := match xs with
    | "not" :: "(" :: rest => (true,rest)
    | _ => (false,xs)
  let op :: more := words | failure
  guard (!vars.contains op && ["lt", "ne", "int_lt", "int_ne"].contains op)
  let (x,rest) ← expr vars nat 256 more
  let (y,tail) ← expr vars nat 256 rest
  let n := x.natural && y.natural && (op == "lt" || op == "ne")
  let t : Atom := ⟨x.promote n,y.promote n,n,op == "lt" || op == "int_lt",negated⟩
  if negated then
    let ")" :: after := tail | failure
    return (t,after)
  return (t,tail)

-- The body and family are shared by direct and computed queries.
structure Declaration where
  name : String
  sorts : Array Bool
  atoms : Array Atom
  fields : List String

-- Only an enumerator can discharge a request for all answers.
def declaration (source : String) (allowAll : Bool := false) : Option Declaration := do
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
  guard (!nat.isEmpty && vars.length == nat.size && vars.all identifier)
  let "=>" :: body := binder.drop nat.size | failure
  let scope := positions vars
  let mut atoms := #[]
  rest := body
  for _ in [:16384] do
    let (t,tail) ← atom scope nat rest
    atoms := atoms.push t
    rest := tail
    let "&" :: more := tail | break
    rest := more
  let "." :: "%query" :: goal := rest | failure
  let rel :: tail := if allowAll && goal.head? == some "all" then goal.drop 1 else goal | failure
  guard (name == rel && (allowAll || rel != "all"))
  return ⟨name,nat,atoms,tail⟩

def Expr.Scoped (n : Nat) : Expr → Prop
  | .arg i => i < n
  | .lit _ => True
  | .bin _ l r => l.Scoped n ∧ r.Scoped n

structure Query.Scoped (q : Query) : Prop where
  origin : ∀ a ∈ q.args, ∃ b, q.args[a.origin]? = some b ∧ b.origin = a.origin ∧ b.value = a.value
  terms : ∀ t ∈ q.atoms, t.left.Scoped q.args.size ∧ t.right.Scoped q.args.size

private theorem expr_scoped {vars nat fuel xs x tail}
    (ok : expr vars nat fuel xs = some (x,tail)) : x.erase.Scoped nat.size := by
  induction fuel generalizing xs x tail with
  | zero => simp [expr] at ok
  | succ fuel ih =>
    rw [expr.eq_def] at ok
    split at ok <;> try contradiction
    · rename_i m op args eq
      obtain rfl : fuel = m := Nat.succ.inj eq
      by_cases grouped : (op == "(" || op == "-" || vars.contains op || args.head? == some ")") = true
      · rw [if_pos grouped] at ok
        obtain ⟨⟨l,rest⟩,left,finish⟩ := Option.bind_eq_some_iff.mp ok
        have valid := ih left
        split at finish <;> try contradiction
        grind
      simp only [if_neg grouped,pure_bind] at ok
      obtain ⟨⟨l,rest⟩,left,finish⟩ := Option.bind_eq_some_iff.mp ok
      have hl := ih left
      dsimp only at finish
      split at finish
      · split at finish <;> simp [guard,Option.bind_eq_some_iff] at finish
        obtain ⟨_,rfl,_⟩ := finish
        exact hl
      · obtain ⟨⟨r,zs⟩,right,h⟩ := Option.bind_eq_some_iff.mp finish
        have hr := ih right
        split at h <;> try contradiction
        rename_i pair
        obtain ⟨rfl,_⟩ := Prod.mk.inj pair
        split at h <;> simp at h <;> obtain ⟨rfl,_⟩ := h <;>
          simp only [Operand.erase,Operand.erase_promote,Expr.Scoped] <;> exact ⟨hl,hr⟩
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
      cases h
      exact True.intro
    · dsimp only at ok
      split at ok
      · rename_i hit
        simp at ok
        obtain ⟨rfl,_⟩ := ok
        exact (Array.getElem?_eq_some_iff.mp hit).choose
      · simp only [pure_bind] at ok
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
        cases h
        exact True.intro

private theorem atom_scoped {vars nat xs t tail}
    (ok : atom vars nat xs = some (t,tail)) : t.left.Scoped nat.size ∧ t.right.Scoped nat.size := by
  unfold atom at ok
  split at ok
  split at ok <;> try contradiction
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨l,xs⟩,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨r,ys⟩,right,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    all_goals try split at h <;> try contradiction
    all_goals
      simp at h
      obtain ⟨rfl,_⟩ := h
      simp only [Atom.left,Atom.right,Operand.erase_promote]
      exact ⟨expr_scoped left,expr_scoped right⟩

-- The loop invariant tracks remaining iterations. A break discharges
-- its postcondition immediately, a yield spends one element.
theorem forIn_ok {α β : Type} {xs : List α} {init out : β}
    {f : α → β → Option (ForInStep β)} (ok : forIn xs init f = some out)
    (P : Nat → β → Prop) (start : P xs.length init)
    (step : ∀ a s k t, P (k+1) s → f a s = some t →
      match t with
      | .done b => P 0 b
      | .yield b => P k b) : P 0 out := by
  induction xs generalizing init with
  | nil =>
    simp at ok
    exact ok ▸ start
  | cons a xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,h,finish⟩ := Option.bind_eq_some_iff.mp ok
    have next := step a init xs.length t start h
    cases t with
    | done b =>
      simp at finish
      exact finish ▸ next
    | yield b => exact ih finish next

theorem declaration_info {source allowAll d} (ok : declaration source allowAll = some d) :
    constantName d.name = true ∧ ∀ t ∈ d.atoms, t.left.Scoped d.sorts.size ∧ t.right.Scoped d.sorts.size := by
  unfold declaration at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,name,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨nat,rest⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨⟨atoms,rest⟩,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj ok
  dsimp only
  refine ⟨by simpa [guard] using name,?_⟩
  rw [Std.Range.forIn_eq_forIn_range'] at run
  apply forIn_ok run (fun _ state => ∀ t ∈ state.fst,
    t.left.Scoped nat.size ∧ t.right.Scoped nat.size)
  · simp
  rintro _ ⟨seen,words⟩ _ out valid step
  obtain ⟨⟨t,tail⟩,hit,h⟩ := Option.bind_eq_some_iff.mp step
  have terms := atom_scoped hit
  dsimp only at h
  split at h <;> simp at h <;> subst out <;>
    exact fun u mem => (Array.mem_push.mp mem).elim (valid u) (fun eq => eq.symm ▸ terms)

theorem declaration_scoped {source allowAll d} (ok : declaration source allowAll = some d) :
    ∀ t ∈ d.atoms, t.left.Scoped d.sorts.size ∧ t.right.Scoped d.sorts.size :=
  (declaration_info ok).2

#print axioms declaration_info
#print axioms Operand.run_eq
#print axioms declaration_scoped

end No.SignedText
