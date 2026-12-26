import IndexEvents

/- Follow one declaration in binder order. Ordinary operands may move
   between shared premise trees. Specializations stay at their original
   positions, including between two ordinary operands. -/
namespace No.Pattern
open Index

-- Grade belongs to the operand during exchange. Swapping two
-- identical types at different grades must swap their obligations.
inductive Port where
  | linear (a : Ty)
  | shared (a : Ty)
  deriving DecidableEq

def Port.ty : Port → Ty
  | .linear a | .shared a => a

def Port.grade : Port → Kernel.Grade
  | .linear _ => .one
  | .shared _ => .many

def Port.demand : List Port → List Ty :=
  List.filterMap fun | .linear a => some a | .shared _ => none

abbrev Arg := Port × Proof

-- A dependent natural argument has one syntax tree, but may read
-- several binders. Return the paid levels in left-to-right occurrence
-- order, skipping reusable variables and rejecting unavailable ones.
def indexLevels (resolve : Nat → Option (Option Nat)) : Ix → List Nat → Option (List Nat)
  | .lit _, tail => some tail
  | .var i, tail => return (← resolve i).toList ++ tail
  | .add x y, tail | .mul x y, tail => do indexLevels resolve x (← indexLevels resolve y tail)

theorem indexLevels_append (resolve : Nat → Option (Option Nat)) (x : Ix) (tail : List Nat) :
    indexLevels resolve x tail = (indexLevels resolve x []).map (· ++ tail) := by
  induction x generalizing tail with
  | lit => rfl
  | var i => cases hit : resolve i <;> simp [indexLevels,hit]
  | add x y l r | mul x y l r =>
    simp only [indexLevels,Option.bind_eq_bind]
    rw [r tail]
    cases eq : indexLevels resolve y [] with
    | none => rfl
    | some ys =>
      simp only [Option.map_some,Option.bind_some]
      rw [l (ys ++ tail),l ys]
      simp [Function.comp_def]

inductive Step where
  | input (a : Port)
  | atNat (q : Kernel.Grade) (body : Ty) (x : Ix) (levels : List Nat)
  | typeArg (body a : Ty)
  | motiveArg (arity : Nat) (body p : Ty)

namespace Telescope

def inputs : List Step → List Port
  | [] => []
  | .input a :: ts => a :: inputs ts
  | _ :: ts => inputs ts

def levels : List Step → List Nat
  | [] => []
  | .atNat _ _ _ ls :: ts => ls ++ levels ts
  | _ :: ts => levels ts

def required (goal : Ty) : List Step → Ty
  | [] => goal
  | .input a :: ts => arrow a.grade a.ty (required goal ts)
  | .atNat q b _ _ :: _ => .pi q b
  | .typeArg b _ :: _ => .allTy b
  | .motiveArg k b _ :: _ => .allMotive k b

def push (tail : Ty) (e : Proof) : Arg → Proof
  | (.linear (.base .nat),.natural x) => .atNat .one (weaken tail) e x
  | (.shared (.base .nat),.natural x) => .atNat .many (weaken tail) e x
  | (a,x) => .app a.grade a.ty e x

def applyArgs (goal : Ty) : List Step → List Arg → Proof → Proof
  | [], _, e => e
  | .input _ :: _, [], e => e
  | .input _ :: ts, x :: xs, e => applyArgs goal ts xs (push (required goal ts) e x)
  | .atNat q b x _ :: ts, xs, e => applyArgs goal ts xs (.atNat q b e x)
  | .typeArg b a :: ts, xs, e => applyArgs goal ts xs (.atTy b a e)
  | .motiveArg k b p :: ts, xs, e => applyArgs goal ts xs (.atMotive k b p e)

-- Keep each fixed argument in the branch key, including repeated
-- applications at the same reusable variable. An ordinary natural
-- has a weakened codomain and stays in the operand list instead.
inductive Mark where
  | indexVar
  | typeArg (a : Ty)
  | motiveArg (arity : Nat) (p : Ty)
  | atNat (q : Kernel.Grade) (x : Ix)
  deriving DecidableEq

private def record (q : Kernel.Grade) (b : Ty) (x : Ix) (acc : List Mark) :=
  if q != .zero && (IndexEvents.strengthen? b).isSome then acc else .atNat q x :: acc

def stamp : Proof → Nat × List Mark
  | .app _ _ f _ => stamp f
  | .atTy _ a f =>
    let k := stamp f
    (k.1,.typeArg a :: k.2)
  | .atMotive k _ p f =>
    let key := stamp f
    (key.1,.motiveArg k p :: key.2)
  | .atNat q b f x =>
    let k := stamp f
    (k.1,record q b x k.2)
  | .localVar id => (id,[])
  | .natural (.var i) => (i,[.indexVar])
  | _ => (0,[])

private def marks : List Step → List Mark → List Mark
  | [], acc => acc
  | .atNat q b x _ :: ts, acc => marks ts (record q b x acc)
  | .typeArg _ a :: ts, acc => marks ts (.typeArg a :: acc)
  | .motiveArg k _ p :: ts, acc => marks ts (.motiveArg k p :: acc)
  | .input _ :: ts, acc => marks ts acc

def tag (id : Nat) (ts : List Step) := (id, marks ts [])

@[simp] theorem tag_id (id : Nat) (ts : List Step) : (tag id ts).1 = id := rfl

-- Every recorded later argument extends the list at its front.
-- The first motive therefore remains visible at the opposite end.
private theorem marks_append (ts : List Step) (xs ys : List Mark) :
    marks ts (xs ++ ys) = marks ts xs ++ ys := by
  induction ts generalizing xs with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | atNat q b x l =>
      simp only [marks,record]
      split
      · exact ih xs
      · exact ih (.atNat q x::xs)
    | typeArg _ a => exact ih (.typeArg a::xs)
    | motiveArg k _ p => exact ih (.motiveArg k p::xs)
    | input _ => exact ih xs

theorem leading_motive (i k : Nat) (b p : Ty) (ts : List Step) :
    (tag i (.motiveArg k b p :: ts)).2.getLast? = some (.motiveArg k p) := by
  change (marks ts ([] ++ [.motiveArg k p])).getLast? = _
  rw [marks_append]
  simp

-- Erased variable applications are recorded in reverse, just like
-- other fixed marks. Recover this coordinate before decoding any
-- ordinary inputs; their address permutation is independent.
private def erased : Mark → Option Nat
  | .atNat .zero (.var i) => some i
  | _ => none

def indices (xs : List Mark) := (xs.filterMap erased).reverse

def positions : List Step → List Nat
  | [] => []
  | .atNat .zero _ (.var i) _ :: ts => i :: positions ts
  | _ :: ts => positions ts

private theorem erased_marks (ts : List Step) (acc : List Mark) :
    indices (marks ts acc) = indices acc ++ positions ts := by
  induction ts generalizing acc with
  | nil => simp [marks,positions]
  | cons t ts ih =>
    cases t with
    | atNat q b x l =>
      cases q with
      | zero => cases x <;> simp only [marks,ih] <;> simp [indices,positions,erased,record]
      | one | many =>
        simp only [marks,ih,record]
        split <;> simp [indices,positions,erased]
    | _ => simp only [marks,ih] <;> simp [indices,positions,erased]

theorem indices_tag (i : Nat) (ts : List Step) :
    indices (tag i ts).2 = positions ts := by
  simpa [tag,indices] using erased_marks ts []

-- Reading the applications outside in visits the instructions in
-- reverse. Only ordinary operands return to the shared premise list.
private def strip : Step → Proof × List Arg → Option (Proof × List Arg)
  | .input _, (.app .one a f x, xs) => some (f,(.linear a,x) :: xs)
  | .input _, (.app .many a f x, xs) => some (f,(.shared a,x) :: xs)
  | .input _, (.atNat .one _ f x, xs) => some (f,(.linear (.base .nat),.natural x) :: xs)
  | .input _, (.atNat .many _ f x, xs) => some (f,(.shared (.base .nat),.natural x) :: xs)
  | .atNat q b x _, (.atNat r c f y, xs) =>
    if q = r ∧ b = c ∧ x = y then some (f,xs) else none
  | .typeArg b a, (.atTy c d f, xs) =>
    if b = c ∧ a = d then some (f,xs) else none
  | .motiveArg k b p, (.atMotive l c r f, xs) =>
    if k = l ∧ b = c ∧ p = r then some (f,xs) else none
  | _,_ => none

def peel (ts : List Step) (e : Proof) : Option (Proof × List Arg) :=
  ts.foldrM strip (e,[])

private theorem peel_cons (t : Step) (ts : List Step) (e : Proof) :
    peel (t :: ts) e = (peel ts e).bind (strip t) := by
  simp [peel,List.foldrM_cons]

private theorem strip_push (a : Port) (tail : Ty) (e : Proof) (x : Arg) (xs : List Arg) :
    strip (.input a) (push tail e x,xs) = some (e,x :: xs) := by
  obtain ⟨d,x⟩ := x
  cases d <;> unfold push <;> split <;> rename_i eq <;> cases eq <;> rfl

theorem peel_apply {goal : Ty} {ts : List Step} {args : List Arg} {e : Proof}
    (ok : args.length = (inputs ts).length) :
    peel ts (applyArgs goal ts args e) = some (e,args) := by
  induction ts generalizing args e with
  | nil =>
    simp [inputs] at ok
    subst args
    rfl
  | cons t ts ih =>
    cases t with
    | input a =>
      cases args with
      | nil => simp [inputs] at ok
      | cons x xs =>
        simp only [inputs,List.length_cons,Nat.succ.injEq] at ok
        rw [peel_cons,applyArgs,ih ok,Option.bind_some,strip_push]
    | atNat | typeArg | motiveArg =>
      simp only [inputs] at ok
      rw [peel_cons,applyArgs,ih ok]
      simp [strip]

private theorem stamp_push (tail : Ty) (e : Proof) (x : Arg) :
    stamp (push tail e x) = stamp e := by
  unfold push
  split <;> simp [stamp,record,IndexEvents.strengthen?,inst_weaken]

private theorem apply_marks {goal : Ty} {ts : List Step} {args : List Arg} (e : Proof)
    (ok : args.length = (inputs ts).length) :
    stamp (applyArgs goal ts args e) = ((stamp e).1, marks ts (stamp e).2) := by
  induction ts generalizing args e with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | input a =>
      cases args with
      | nil => simp [inputs] at ok
      | cons x xs =>
        simp only [inputs,List.length_cons,Nat.succ.injEq] at ok
        rw [applyArgs,ih _ ok,stamp_push]
        rfl
    | atNat | typeArg | motiveArg =>
      simp only [inputs] at ok
      rw [applyArgs,ih _ ok]
      rfl

-- Application extends the existing stamp, including when the head
-- came from a projection or from a local linear address.
theorem applied_marks {goal : Ty} {ts : List Step} {args : List Arg} (e : Proof)
    (ok : args.length = (inputs ts).length) :
    (stamp (applyArgs goal ts args e)).2 = (tag 0 ts).2 ++ (stamp e).2 := by
  rw [apply_marks _ ok]
  exact marks_append ts [] (stamp e).2

#print axioms applied_marks

theorem apply_stamp {goal : Ty} {ts : List Step} {args : List Arg} {id : Nat}
    (ok : args.length = (inputs ts).length) :
    stamp (applyArgs goal ts args (.localVar id)) = tag id ts :=
  apply_marks _ ok

#print axioms indexLevels_append
#print axioms leading_motive
#print axioms indices_tag
#print axioms peel_apply
#print axioms apply_stamp
end Telescope
end No.Pattern
