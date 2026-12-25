import IndexBounds
import IndexInverse

/- A natural equation can constrain one slot if every other referenced
   index has become a literal. Open equations remain for structural
   comparison in the application checker. -/
namespace No.Pattern.Rigid
open Index

abbrev Known := Array (Option Ix)

def Extends (σ : Nat → Ix) (known : Known) :=
  ∀ i x, known[i]?.join = some x → (σ i).normal = x.normal

theorem Extends.set {σ : Nat → Ix} {known : Known} (ext : Extends σ known) (i : Nat) :
    Extends σ (known.setIfInBounds i (some (σ i))) := by
  intro j x hit
  rw [Array.getElem?_setIfInBounds] at hit
  split at hit
  · subst j
    split at hit <;> cases hit
    rfl
  · exact ext j x hit

inductive Limit where
  | any
  | exactly (x : Ix)
  | impossible

def Limit.Allows (x : Ix) : Limit → Prop
  | .any => True
  | .exactly y => x = y
  | .impossible => False

def Limit.meet : Limit → Limit → Limit
  | .any,t | t,.any => t
  | .exactly x,.exactly y => if x = y then .exactly x else .impossible
  | _,_ => .impossible

theorem Limit.meet_keeps {x : Ix} {l r : Limit} (left : Allows x l) (right : Allows x r) :
    Allows x (l.meet r) := by
  cases l <;> cases r <;> simp_all [Allows,meet]

structure Equation where
  offset : Nat
  term : Ix
  target : Nat

namespace Equation

def variables (off : Nat) : Ix → List Nat
  | .lit _ => []
  | .var j => [off+j]
  | .add x y | .mul x y => variables off x ++ variables off y

def slots (e : Equation) := (variables e.offset e.term).eraseDups

def Holds (σ : Nat → Ix) (e : Equation) :=
  (replace (fun j => σ (e.offset+j)) e.term).normal = .lit e.target

private def unary (known : Known) (slot off : Nat) : Ix → Option Ix
  | .var j => do
    if off+j = slot then return .var 0
    let some (.lit n) := known[off+j]?.join | failure
    return .lit n
  | .lit n => some (.lit n)
  | .add a b => return .add (← unary known slot off a) (← unary known slot off b)
  | .mul a b => return .mul (← unary known slot off a) (← unary known slot off b)

private theorem add_lit {a b : Ix} {n} (h : (Ix.add a b).normal = .lit n) :
    ∃ i j, a.normal = .lit i ∧ b.normal = .lit j ∧ i+j=n := by
  rw [Ix.normal] at h
  split at h
  · rename_i i j ha hb
    cases h
    exact ⟨i,j,ha,hb,rfl⟩
  · contradiction

private theorem mul_lit {a b : Ix} {n} (h : (Ix.mul a b).normal = .lit n) :
    ∃ i j, a.normal = .lit i ∧ b.normal = .lit j ∧ i*j=n := by
  rw [Ix.normal] at h
  split at h
  · rename_i i j ha hb
    cases h
    exact ⟨i,j,ha,hb,rfl⟩
  · contradiction

-- Charge two growth probes, at most log2(target)+1 bisections, an
-- image check, and the compatibility test on an inverse miss.
def work (e : Equation) := (e.target.log2 + 5) * e.term.dimensions.1

def solve (known : Known) (slot : Nat) (q : Equation) : Limit :=
  match unary known slot q.offset q.term with
  | none => .any
  | some p =>
    match p.inverse q.target with
    | some n => .exactly (.lit n)
    | none => if p.compatible q.target then .any else .impossible

-- When the selected slot has no literal normal form, any value can be
-- used in the diagnostic polynomial. This rules out a unique inverse.
private def probe (x : Ix) (other : Nat) : Nat :=
  match x.normal with
  | .lit n => n
  | _ => other

-- In a literal normal form, every referenced index has a literal
-- normal form too. A fallback for other slots is therefore arbitrary.
def values (σ : Nat → Ix) (other i : Nat) := probe (σ i) other

private theorem evaluated {σ : Nat → Ix} {x : Ix} {n : Nat}
    (eq : (replace σ x).normal = .lit n) (other : Nat) :
    eval (values σ other) x = n := by
  induction x generalizing n with
  | lit => cases eq; rfl
  | var i =>
    change (σ i).normal = .lit n at eq
    simp [eval,values,probe,eq]
  | add x y l r =>
    obtain ⟨i,j,left,right,rfl⟩ := add_lit eq
    rw [eval,l left,r right]
  | mul x y l r =>
    obtain ⟨i,j,left,right,rfl⟩ := mul_lit eq
    rw [eval,l left,r right]

theorem evaluation {σ : Nat → Ix} {q : Equation} (hit : q.Holds σ) (other : Nat) :
    eval (fun i => values σ other (q.offset+i)) q.term = q.target :=
  evaluated (σ:=fun i => σ (q.offset+i)) hit other

theorem value_lit {σ : Nat → Ix} {n i}
    (eq : (σ i).normal = .lit n) (other : Nat) :
    values σ other i = n := by
  simp [values,probe,eq]

theorem forced_literal {σ : Nat → Ix} {i n} (fixed : ∀ other, values σ other i = n) :
    (σ i).normal = .lit n := by
  have h := fixed (n+1)
  unfold values probe at h
  split at h
  next hit => rw [hit,h]
  all_goals omega

-- Conversely, filling the inferred slot and normalizing the original
-- expression realizes the calculated target. No open expression has
-- been simplified by a numerical identity.
private theorem normalized {σ : Nat → Ix} {known : Known} {slot off x p n}
    (ext : ∀ i m, known[i]?.join = some (.lit m) → (σ i).normal = .lit m)
    (read : unary known slot off x = some p)
    (selected : (σ slot).normal = .lit n) :
    (replace (fun j => σ (off+j)) x).normal = .lit (p.diag n) := by
  induction x generalizing p with
  | lit i =>
    cases read
    rfl
  | var j =>
    by_cases hit : off+j = slot
    · simp [unary,hit] at read
      subst p
      simpa [replace,hit,Ix.diag,eval] using selected
    · simp only [unary,hit,if_false] at read
      split at read
      next u found =>
        cases read
        exact ext _ _ found
      · contradiction
  | add l r hl hr | mul l r hl hr =>
    simp [unary,Option.bind_eq_some_iff] at read
    obtain ⟨a,ra,b,rb,rfl⟩ := read
    simp only [replace,Ix.normal,hl ra,hr rb]
    rfl

-- Both scalar and joint inference use the same interpretation of
-- arbitrary unmentioned indices. A forced coordinate must be a literal.
theorem keeps {q : Equation} {σ : Nat → Ix} {known : Known}
    (ext : Extends σ known) (hit : Holds σ q) (slot : Nat) :
    Limit.Allows (σ slot).normal (solve known slot q) := by
  unfold solve
  split
  · trivial
  next p read =>
    have trial (other : Nat) : p.diag (values σ other slot) = q.target := by
      have eq := normalized (σ:=fun j => .lit (values σ other j)) (n:=values σ other slot)
        (fun i m h => congrArg Ix.lit (value_lit (n:=m) (ext _ _ h) other)) read rfl
      have both := congrArg (eval id) eq
      rw [Ix.eval_normal,eval_replace] at both
      exact both.symm.trans (evaluation hit other)
    split
    next n inv =>
      exact forced_literal fun other => (Ix.inverse_iff.mp inv).2 _ (trial other)
    next miss =>
      have ok := (Ix.compatible_iff miss).mpr ⟨_,trial 0⟩
      rw [if_pos ok]
      trivial

theorem replay {q : Equation} {σ : Nat → Ix} {known : Known} {slot n}
    (ext : Extends σ known) (selected : (σ slot).normal = .lit n)
    (forced : solve known slot q = .exactly (.lit n)) : Holds σ q := by
  unfold solve at forced
  split at forced
  · contradiction
  next p read =>
    split at forced
    next inv =>
      cases forced
      unfold Holds
      rw [normalized (fun i m h => ext i (.lit m) h) read selected,(Ix.inverse_iff.mp inv).1]
    · split at forced <;> contradiction

#print axioms replay
#print axioms keeps
end Equation
end No.Pattern.Rigid
