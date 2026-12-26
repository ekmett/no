import Foundation

/- A nonempty conjunction preserves the grouping of the LF product
   and every listed occurrence. The function is bound exactly once. -/
namespace No.Foundation
open Explicit (Raw)
set_option autoImplicit false

inductive Samples (α : Type) where
  | leaf (input output : α)
  | both (left right : Samples α)
  deriving DecidableEq, Repr

namespace Samples
variable {α β : Type}

def map (g : α → β) : Samples α → Samples β
  | .leaf x y => .leaf (g x) (g y)
  | .both l r => .both (l.map g) (r.map g)

def pairs : Samples α → List (α × α)
  | .leaf x y => [(x,y)]
  | .both l r => l.pairs ++ r.pairs

def count : Samples α → Nat
  | .leaf .. => 1
  | .both l r => l.count + r.count

def depth : Samples α → Nat
  | .leaf .. => 1
  | .both l r => max l.depth r.depth + 1

theorem pairs_ne_nil (s : Samples α) : s.pairs ≠ [] := by
  induction s <;> simp_all [pairs]

theorem length_pairs (s : Samples α) : s.pairs.length = s.count := by
  induction s <;> simp_all [pairs,count]

theorem pairs_map (g : α → β) (s : Samples α) :
    (s.map g).pairs = s.pairs.map (Prod.map g g) := by
  induction s <;> simp_all [map,pairs]

#print axioms pairs_map

-- Unlike the function, the erased proof may use a different
-- introduction at every leaf. Its shape follows the predicate.
def Choices : Samples α → Type
  | .leaf .. => Bool
  | .both l r => l.Choices × r.Choices

structure Intro (s : Samples Raw) where
  church : Bool
  choices : s.Choices

def body (s : Samples Raw) (k : Keys) (a f : Raw) : Raw :=
  match s with
  | .leaf x y => equal k a (.app f x) y
  | .both l r => .both (l.body k a f) (r.body k a f)

def predicate (s : Samples Raw) (k : Keys) (a : Raw) : Raw := .lam (s.body k a (.var 0))

-- The predicate compares outputs at b. Its single live argument
-- has the full linear function type from a to b.
def goalAt (s : Samples Raw) (k : Keys) (a b : Raw) : Inspected :=
  (refined k (.pi .one a b) (s.predicate k b),["arrow"])

def goal (s : Samples Raw) (k : Keys) (a : Raw) : Inspected :=
  (refined k (action a) (s.predicate k a),["arrow"])

def foldProof {β : Type} (one : Raw → Bool → β) (pair : β → β → β) :
    (s : Samples Raw) → s.Choices → β
  | .leaf _ y,b => one y b
  | .both l r,bs => pair (foldProof one pair l bs.1) (foldProof one pair r bs.2)

namespace Intro
variable {s : Samples Raw} (i : Intro s)

def proof (k : Keys) (a : Raw) : Raw :=
  foldProof (fun y b => (Foundation.Intro.mk false b).proof k a y) .pair s i.choices

def required : Op → Bool
  | .eq | .refine => true
  | .pack => !i.church
  | .refl => foldProof (fun _ b => !b) (· || ·) s i.choices

def termAt (k : Keys) (a b f : Raw) : Inspected :=
  let h := i.proof k b
  if i.church then
    (.lam (.lam (.app (.app (.var 0) (Eliminators.lift 2 0 f)) (Eliminators.lift 2 0 h))),[])
  else (Eliminators.apps (.atom k.pack) [.pi .one a b,s.predicate k b,f,h],["arrow"])

-- Preserve the unary unfolding equation used by typed readback.
def term (k : Keys) (a f : Raw) : Inspected :=
  let h := i.proof k a
  if i.church then
    (.lam (.lam (.app (.app (.var 0) (Eliminators.lift 2 0 f)) (Eliminators.lift 2 0 h))),[])
  else (Eliminators.apps (.atom k.pack) [action a,s.predicate k a,f,h],["arrow"])

def single (x y : Raw) (intro : Foundation.Intro) : Intro (.leaf x y) :=
  ⟨intro.church,intro.identity⟩

end Intro

private def readProof (k : Keys) (a : Raw) :
    (s : Samples Raw) → Raw → Option s.Choices
  | .leaf _ y,t =>
    if t = witness k a y then some false
    else if t = .lam (.lam (.var 0)) then some true else none
  | .both l r,.pair u v => return (← readProof k a l u,← readProof k a r v)
  | .both ..,_ => none

def readIntro (s : Samples Raw) (k : Keys) (a : Raw) (church : Bool) (proof : Raw) :
    Option (Intro s) := (readProof k a s proof).map (Intro.mk church)

private theorem readProof_iff (k : Keys) (a : Raw) (s : Samples Raw) (t : Raw) (b : s.Choices) :
    readProof k a s t = some b ↔
      foldProof (fun y d => (Foundation.Intro.mk false d).proof k a y) .pair s b = t := by
  induction s generalizing t with
  | leaf x y =>
    change Bool at b
    cases b <;> simp [readProof,foldProof,Foundation.Intro.proof,witness,Eliminators.apps] <;> grind
  | both l r ih il =>
    change l.Choices × r.Choices at b
    obtain ⟨u,v⟩ := b
    cases t <;> simp [readProof,foldProof,Option.bind_eq_some_iff,ih,il] <;> grind

theorem readIntro_iff {s : Samples Raw} {k : Keys} {a proof : Raw} {church : Bool} {i : Intro s} :
    s.readIntro k a church proof = some i ↔ i.church = church ∧ i.proof k a = proof := by
  obtain ⟨tag,b⟩ := i
  simp [readIntro,Option.map_eq_some_iff,readProof_iff,Intro.proof] <;> grind

theorem goalAt_same (s : Samples Raw) (k : Keys) (a : Raw) :
    s.goalAt k a a = s.goal k a := rfl

theorem Intro.termAt_same {s : Samples Raw} (i : Intro s) (k : Keys) (a f : Raw) :
    i.termAt k a a f = i.term k a f := rfl

@[simp] theorem leaf_goal (k : Keys) (a x y : Raw) :
    (leaf x y).goal k a = Foundation.goal k a x y := rfl

@[simp] theorem Intro.single_required (x y : Raw) (i : Foundation.Intro) (op : Op) :
    (single x y i).required op = i.required op := by cases op <;> rfl

@[simp] theorem Intro.single_proof (x y : Raw) (i : Foundation.Intro) (k : Keys) (a : Raw) :
    (single x y i).proof k a = i.proof k a y := rfl

@[simp] theorem Intro.single_term (x y : Raw) (i : Foundation.Intro) (k : Keys) (a f : Raw) :
    (single x y i).term k a f = i.term k a x y f := rfl

#print axioms goalAt_same
#print axioms Intro.termAt_same
#print axioms readIntro_iff
#print axioms Intro.single_term
end Samples
end No.Foundation
