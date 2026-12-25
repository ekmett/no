import Std

/- The integer statement retains the original source arguments and
   typed operands independently of the parser and its wire format. -/
namespace No.SignedText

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

-- Shared limit for input numerals and derived coefficient bounds.
def integerDigits : Nat := 160

def Expr.Scoped (n : Nat) : Expr → Prop
  | .arg i => i < n
  | .lit _ => True
  | .bin _ l r => l.Scoped n ∧ r.Scoped n

structure Query.Scoped (q : Query) : Prop where
  origin : ∀ a ∈ q.args, ∃ b, q.args[a.origin]? = some b ∧ b.origin = a.origin ∧ b.value = a.value
  terms : ∀ t ∈ q.atoms, t.left.Scoped q.args.size ∧ t.right.Scoped q.args.size

#print axioms Operand.run_eq
end No.SignedText
