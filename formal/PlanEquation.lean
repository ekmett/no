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

-- In particular, an open operand of a zero product does not turn
-- into a closed zero. A literal normal form requires both operands.
private theorem unary_eval {σ : Nat → Ix} {known : Known} {slot off x e n v}
    (ext : Extends σ known) (read : unary known slot off x = some e)
    (eq : (replace (fun j => σ (off+j)) x).normal = .lit n)
    (value : ∀ u, (σ slot).normal = .lit u → u = v) :
    eval (fun _ => v) e = n := by
  induction x generalizing e n with
  | lit i =>
    cases read
    cases eq
    rfl
  | var j =>
    change (σ (off+j)).normal = .lit n at eq
    by_cases hit : off+j = slot
    · simp [unary,hit] at read
      subst e
      exact (value _ (by rwa [← hit])).symm
    · simp only [unary,hit,if_false] at read
      split at read
      next u found =>
        have exact := ext _ _ found
        cases read
        rw [exact] at eq
        cases eq
        rfl
      · contradiction
  | add l r hl hr =>
    simp [unary,Option.bind_eq_some_iff] at read
    obtain ⟨a,ra,b,rb,rfl⟩ := read
    obtain ⟨i,j,x,y,rfl⟩ := add_lit eq
    rw [eval,hl ra x,hr rb y]
  | mul l r hl hr =>
    simp [unary,Option.bind_eq_some_iff] at read
    obtain ⟨a,ra,b,rb,rfl⟩ := read
    obtain ⟨i,j,x,y,rfl⟩ := mul_lit eq
    rw [eval,hl ra x,hr rb y]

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

theorem keeps {q : Equation} {σ : Nat → Ix} {known : Known}
    (ext : Extends σ known) (hit : Holds σ q) (slot : Nat) :
    Limit.Allows (σ slot).normal (solve known slot q) := by
  unfold solve
  split
  · trivial
  next p read =>
    have trial (other : Nat) : p.diag (probe (σ slot) other) = q.target := by
      apply unary_eval ext read hit
      intro u h
      simp [probe,h]
    split
    next n inv =>
      have unique := (Ix.inverse_iff.mp inv).2 _ (trial (n+1))
      change (σ slot).normal = .lit n
      unfold probe at unique
      split at unique
      next h => rw [h,unique]
      all_goals omega
    next miss =>
      have ok := (Ix.compatible_iff miss).mpr ⟨_,trial 0⟩
      rw [if_pos ok]
      trivial

-- Conversely, filling the inferred slot and normalizing the original
-- expression realizes the calculated target. No open expression has
-- been simplified by a numerical identity.
private theorem normalized {σ : Nat → Ix} {known : Known} {slot off x p n}
    (ext : Extends σ known) (read : unary known slot off x = some p)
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
      rw [normalized ext read selected,(Ix.inverse_iff.mp inv).1]
    · split at forced <;> contradiction

#print axioms replay
#print axioms keeps
end Equation
end No.Pattern.Rigid
