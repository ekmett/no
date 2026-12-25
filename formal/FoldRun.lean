import FoldGround
import ScheduleFit

/- A bounded run follows declaration order, with a fresh call stack
   and a single expansion budget shared by all siblings. A resource
   failure records an actual shortfall at the operation that requested it. -/
namespace No.Coverage.Schedule.Fold
open RuleTree (Term Spine)

structure Program where
  group : Group
  names : List String
  emit : P → Option Term

def Program.parameter (d : Program) : Parameter := fun _ _ s i t => d.emit (s i) = some t

structure Witness where
  value : P
  proof : Term
  left : Nat

structure Frame where
  sub : Sub
  args : Spine
  left : Nat

inductive Resource where
  | calls | slots | height | expansion
  deriving Repr, DecidableEq

structure Shortfall where
  resource : Resource
  left : Nat
  cost : Nat
  short : left < cost
  deriving Repr

inductive Failure where
  | invalid
  | exhausted (e : Shortfall)
  deriving Repr

abbrev Attempt (α : Type) := Except Failure α

def require : Option α → Attempt α
  | none => .error .invalid
  | some x => .ok x

def spend (resource : Resource) (left cost : Nat) : Attempt Nat :=
  if h : cost ≤ left then .ok (left-cost)
  else .error (.exhausted ⟨resource,left,cost,Nat.lt_of_not_ge h⟩)

-- Charge expanded syntax, including repeated uses of shared subtrees.
-- An unresolved parameter cannot pay for an input.
def charge (ns : List String) : P → Nat → Nat → Attempt Nat
  | _,0,_ => .error (.exhausted ⟨.height,0,1,by decide⟩)
  | .symbol i,_+1,n => do
    let name ← require ns[i/2]?
    spend .expansion n (name.utf8ByteSize + 3)
  | .app f x,h+1,n => do
    let n ← spend .expansion n 3
    let k ← charge ns f h n
    charge ns x h k
  | .var _,_+1,_ => .error .invalid

def pay (ns : List String) : Row → Nat → Attempt Nat
  | [],n => .ok n
  | x :: xs,n => do
    let k ← charge ns x 256 n
    pay ns xs k

abbrev Recur := String → Row → Nat → Attempt Witness

-- Parameter printing is delayed until all premises have had a chance
-- to supply their bindings. Premises themselves execute left to right.
def fill (d : Program) (recur : Recur) :
    List Slot → Nat → Sub → Nat → Attempt Frame
  | [],_,s,n => .ok ⟨s,[],n⟩
  | .param hidden :: rest,i,s,n => do
    let a ← fill d recur rest (i+1) s n
    let left ← charge d.names (a.sub i) 256 a.left
    let t ← require (d.emit (a.sub i))
    return ⟨a.sub,(hidden,t)::a.args,left⟩
  | .premise family xs y :: rest,i,s,n => do
    let w ← recur family (request s xs) n
    let args ← require (fit [w.value] [y])
    let u := extend s (assignment args)
    unless act u y = w.value do throw .invalid
    let a ← fill d recur rest (i+1) u w.left
    return ⟨a.sub,(false,w.proof)::a.args,a.left⟩

def derive (d : Program) : Nat → Nat → Recur
  | 0,_,_,_,_ => .error (.exhausted ⟨.calls,0,1,by decide⟩)
  | depth+1,slots,f,xs,n => do
    let q ← require (d.group.members.find? (·.family == f))
    let n ← pay d.names xs n
    let (r,args) ← require (select xs q.clauses)
    let left ← spend .expansion n (r.name.utf8ByteSize + 3 * (r.slots.length + 1))
    let next ← spend .slots slots r.slots.length
    let a ← fill d (derive d depth next) r.slots 0 (assignment args) left
    let value := act a.sub r.result
    let left ← charge d.names value 256 a.left
    return ⟨value,.app r.name a.args,left⟩

def run (d : Program) (xs : Row) : Attempt Witness := do
  let overhead := d.group.root.utf8ByteSize + "%check  : ( ).".utf8ByteSize + 3 * xs.length
  let n ← spend .expansion 262144 overhead
  derive d 256 2048 d.group.root xs n

def produce (d : Program) (xs : Row) : Option Witness := (run d xs).toOption

theorem bind_ok {x : Attempt α} {f : α → Attempt β} {y} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [Bind.bind,Except.bind]

theorem pure_ok {x y : α} : (pure x : Attempt α) = .ok y ↔ x = y := (Except.ok.injEq x y).to_iff

theorem require_ok {x : Option α} {y} : require x = .ok y ↔ x = some y := by
  cases x <;> simp [require]

theorem spend_ok {kind n cost left} :
    spend kind n cost = .ok left ↔ cost ≤ n ∧ n - cost = left := by
  unfold spend
  split <;> simp_all

theorem spend_valid {resource left cost} : spend resource left cost ≠ .error .invalid := by
  unfold spend
  split <;> simp

theorem spend_short {resource left cost e} :
    spend resource left cost = .error (.exhausted e) ↔
      e.resource = resource ∧ e.left = left ∧ e.cost = cost := by
  cases e with
  | mk r n k short =>
    unfold spend
    split
    · simp; grind
    · simp; grind

theorem option_ok {x : Attempt α} {y} : x.toOption = some y ↔ x = .ok y := by
  cases x <;> simp [Except.toOption]

#print axioms spend_ok
#print axioms spend_short
end No.Coverage.Schedule.Fold
