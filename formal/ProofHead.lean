import FamilyRewrite

/- Reduce the target of a fixed scalar application to weak-head
   form. The elaborator and proof checker descend through the same
   applications, family definition and remaining lambda telescope. -/
namespace No.ProofHead
open SignedText

-- A scalar comparison has two applications and a primitive. A
-- negation first reduces its child to check for double negation.
def atomic (t : Atom) : Nat :=
  if t.negated then 1 + 3 else 3

-- Conjunctions are left associative. Their outer head is a single
-- node independent of the number of comparisons underneath.
def bodyHead (d : Declaration) (reduce : Nat) :=
  match d.atoms.toList with
  | [] => []
  | [t] => List.replicate (atomic t) reduce
  | _::_::_ => [reduce]

def target (d : Declaration) (reduce rewrite : Nat) :=
  List.replicate (d.sorts.size+1) reduce ++
    (List.range d.sorts.size).flatMap (fun i => reduce :: FamilyRewrite.ticks d i rewrite) ++
    bodyHead d reduce

open FamilyRewrite

-- On this fragment a weak-head comparison stops at its primitive,
-- and a weak-head conjunction stops without visiting its children.
-- Reject any shape that would need an additional reduction rule.
def descend : Term → Option Nat
  | .binary .both _ _ => some 1
  | .binary .app (.binary .app (.head (.test ..)) _) _ => some 3
  | .unary .neg (.binary .app (.binary .app (.head (.test ..)) _) _) => some 4
  | _ => none

theorem atom_head (env : Nat → Term) (t : Atom) :
    descend (atom env t) = some (atomic t) := by
  cases eq : t.negated <;> simp [atom,atomic,applyTwo,descend,eq]

theorem joined (env : Nat → Term) (start : Term) (x xs) :
    descend ((x::xs).foldl (conjoin env) start) = some 1 := by
  induction xs generalizing start x with
  | nil => rfl
  | cons t ts ih => exact ih (conjoin env start x) t

theorem body_head {d : Declaration} {env term} (built : body d env = some term)
    (reduce : Nat) :
    ∃ n, descend term = some n ∧ bodyHead d reduce = List.replicate n reduce := by
  rw [body] at built
  rw [bodyHead]
  cases eq : d.atoms.toList with
  | nil => rw [eq] at built; contradiction
  | cons x xs =>
    rw [eq] at built
    cases built
    cases xs with
    | nil => exact ⟨_,atom_head env x,rfl⟩
    | cons t ts => exact ⟨_,joined env _ t ts,rfl⟩

-- The application descent visits each App and then the declared
-- constant. Entering the lambda at each subsequent contraction is
-- a fresh descent. The body head is visited after the last one.
def normalize (d : Declaration) (args : Nat → Closed) (reduce rewrite : Nat) := do
  let (term,steps) ← (stage d args 0).bind fun t =>
    FamilyRewrite.run [reduce] rewrite args t (List.range d.sorts.size)
  let size ← descend term
  return (term,List.replicate (d.sorts.size+1) reduce ++ steps ++ List.replicate size reduce)

theorem normalized {d : Declaration} (scopedBody : Scoped d) (args : Nat → Closed)
    (reduce rewrite : Nat) :
    normalize d args reduce rewrite =
      (body d (fun i => (args i).val)).map (fun b => (b,target d reduce rewrite)) := by
  rw [normalize,traversal scopedBody]
  cases parsed : body d (fun i => (args i).val) with
  | none => rfl
  | some b =>
    obtain ⟨n,head,shape⟩ := body_head parsed reduce
    simp [head,target,shape]

theorem entered {source all d} (parsed : declaration source all = some d)
    (args : Nat → Closed) (reduce rewrite : Nat) :
    ∃ t, body d (fun i => (args i).val) = some t ∧ t.loose = 0 ∧
      normalize d args reduce rewrite = some (t,target d reduce rewrite) := by
  have scope := declaration_scoped parsed
  obtain ⟨t,hit⟩ := body_some (declaration_nonempty parsed) (fun i => (args i).val)
  exact ⟨t,hit,body_closed scope args hit,by rw [normalized scope,hit];rfl⟩

#print axioms entered
#print axioms body_head
#print axioms normalized
end No.ProofHead
