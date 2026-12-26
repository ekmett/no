import LFRelativePlan

/- The linear addresses occupy [0,n). Each source port receives a
   further column. A row remembers its original choice ordinal even
   when earlier alternatives disappear. -/
namespace No.LFRelative.ExactCover
set_option autoImplicit false

structure Row where
  port : Nat
  choice : Nat
  reads : List Nat
  deriving DecidableEq, Repr

def Row.cols (n : Nat) (r : Row) := (n+r.port)::r.reads

def Covers (n : Nat) (cols : List Nat) (rows xs : List Row) : Prop :=
  xs ⊆ rows ∧ (xs.flatMap (Row.cols n)).Perm cols

inductive Result where
  | found (pick : Select.Pick)
  | absent
  | exhausted
  deriving DecidableEq, Repr

#print axioms Covers
end No.LFRelative.ExactCover
