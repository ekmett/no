import ChoiceExact

namespace No.ChoiceRelation.Payload
set_option autoImplicit false

inductive Arg where
  | cell (i : Nat)
  | lit (n : Nat)
  deriving DecidableEq, Repr, Inhabited

def Arg.eval (values : List Nat) : Arg → Nat
  | .cell i => values[i]?.getD 0
  | .lit n => n

inductive Test where
  | eq (x y : Arg)
  | lt (x y : Arg)
  | ne (x y : Arg)
  deriving DecidableEq, Repr, Inhabited

def Test.Holds (values : List Nat) : Test → Prop
  | .eq x y => Arg.eval values x = Arg.eval values y
  | .lt x y => Arg.eval values x < Arg.eval values y
  | .ne x y => Arg.eval values x ≠ Arg.eval values y

structure Spec where
  count : Nat
  menus : List (List (List Test))
  deriving DecidableEq, Repr, Inhabited

structure Assignment where
  values : List Nat
  choices : List Nat
  deriving DecidableEq, Repr, Inhabited

def Valid (s : Spec) (a : Assignment) :=
  a.values.length = s.count ∧ (∀ x ∈ a.values, x < 2^256) ∧
  ChoiceTape.Within (s.menus.map List.length) a.choices ∧
  ∀ (i : Nat) (row : List (List Test)) (j : Nat) (ts : List Test), s.menus[i]? = some row → a.choices[i]? = some j →
    row[j]? = some ts → ∀ t ∈ ts, Test.Holds a.values t

structure Tape where
  plan : Record.Plan
  encode : Assignment → Option (List Nat)
  decode : Values → Assignment

def Arg.read (vs : Array Nat) : Arg → Nat
  | .cell i => vs[i]?.getD 0
  | .lit n => n

def Arg.fits (n : Nat) : Arg → Bool
  | .cell j => j < n
  | .lit k => k < 2^256

def Arg.fixed : Arg → List Nat
  | .cell _ => []
  | .lit k => [k]

def Arg.wire (input next : Nat) : Arg → Nat
  | .cell i => input+i
  | .lit _ => next

def Test.left : Test → Arg
  | .eq x _ | .lt x _ | .ne x _ => x

def Test.right : Test → Arg
  | .eq _ y | .lt _ y | .ne _ y => y

def Test.holds (vs : Array Nat) : Test → Bool
  | .eq x y => x.read vs == y.read vs
  | .lt x y => decide (x.read vs < y.read vs)
  | .ne x y => x.read vs != y.read vs

structure Job where
  site : Nat
  arm : Nat
  on : Nat
  test : Test

def Spec.widths (s : Spec) := s.menus.map List.length

def jobs (s : Spec) :=
  let offsets := (starts 1 s.widths).toArray
  s.menus.zipIdx.flatMap fun (row,i) =>
    let start := offsets[i]?.getD 0
    let single := row.length == 1
    row.zipIdx.flatMap fun (arm,j) =>
      arm.map fun t => Job.mk i j (if single then 0 else start+j) t

namespace Job
def fixed (q : Job) := q.test.left.fixed ++ q.test.right.fixed

def width (q : Job) := if q.on = 0 then 0 else match q.test with
  | .eq .. => 1
  | _ => 4

def slots (q : Job) := q.fixed.map some ++ List.replicate q.width (none : Option Nat)

def step (q : Job) (input next : Nat) : List Gate :=
  let x := q.test.left.wire input next
  let y := q.test.right.wire input (next + q.test.left.fixed.length)
  let b := next + q.fixed.length
  if q.on = 0 then
    [match q.test with | .eq .. => .eq x y | .lt .. => .lt x y | .ne .. => .ne x y]
  else match q.test with
    | .eq .. => [.mul q.on x b,.mul q.on y b]
    | _ =>
      [.add q.on b 0,.mul q.on x (b+1),.mul q.on y (b+2),.add (b+2) b (b+3),
        match q.test with | .lt .. => .lt (b+1) (b+3) | _ => .ne (b+1) (b+3)]

def selected (choices : Array Nat) (q : Job) := choices[q.site]? == some q.arm

def Enabled (q : Job) (a : Assignment) :=
  a.choices[q.site]? = some q.arm → Test.Holds a.values q.test

def scratch (choices xs : Array Nat) (q : Job) : List Nat :=
  if q.on = 0 then [] else
  let a := (q.selected choices).toNat
  let x := a * q.test.left.read xs
  let y := a * q.test.right.read xs
  match q.test with
  | .eq .. => [x]
  | _ => [1-a,x,y,y+(1-a)]
end Job

def emit (input : Nat) : Nat → List Job → List Gate
  | _,[] => []
  | next,q::qs => q.step input next ++ emit input (next + q.slots.length) qs

def plan (s : Spec) (bank : ChoiceRelation.Tape) (qs : List Job) (post : List Nat) : Record.Plan :=
  let input := bank.plan.slots.length
  ⟨256,bank.plan.slots ++ List.replicate s.count none ++ qs.flatMap Job.slots ++ post.map some,
    bank.plan.gates ++ emit input (input+s.count) qs⟩

def tape (s : Spec) (bank : ChoiceRelation.Tape) (qs : List Job) (post : List Nat) : Tape :=
  let input := bank.plan.slots.length
  {plan := plan s bank qs post
   encode := fun a => do
     guard (a.values.length = s.count ∧ ∀ x ∈ a.values, x < 2^256)
     let head ← bank.encode a.choices
     let js := a.choices.toArray
     let xs := a.values.toArray
     guard (qs.all fun q => !q.selected js || q.test.holds xs)
     return head ++ a.values ++ qs.flatMap (Job.scratch js xs)
   decode := fun v => ⟨(List.range s.count).map fun i => v (input+i),bank.decode v⟩}

def build (s : Spec) (post : List Nat) : Option Tape := do
  guard (s.count ≤ 4095 ∧ post.length ≤ 4096 ∧ s.menus.length ≤ 4095 ∧
    s.widths.sum ≤ 4095 ∧ ((s.menus.flatten.map List.length).sum) ≤ 4095)
  let b ← ChoiceRelation.build s.widths []
  let qs := jobs s
  guard (qs.all fun q => q.on < b.plan.slots.length && q.test.left.fits s.count &&
    q.test.right.fits s.count)
  let t := tape s b qs post
  guard (t.plan.slots.length ≤ 4096 ∧ t.plan.gates.length ≤ 16384)
  let size := t.plan.slots.length
  guard (post.all fun x => decide (x < 2^256))
  guard (t.plan.gates.all fun g => g.reads.all fun i => decide (i < size))
  return t

#print axioms build
end No.ChoiceRelation.Payload
