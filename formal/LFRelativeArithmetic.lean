import LFRelativeConversion

/- Normalize only whole arithmetic operands. The actual LF judgment
   keeps every ordinary name, numeral and application position. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Forward)

set_option autoImplicit true in
inductive Eval (σ : Signature) : Raw → Nat → Prop where
  | literal : n < 2^256 → Eval σ (.num n) n
  | name : NatRead σ (.atom (i+3)) n k → Eval σ (.atom (i+3)) n
  | sum : Eval σ x m → Eval σ y n → m+n < 2^256 →
      Eval σ (.app (.app .add x) y) (m+n)
  | product : Eval σ x m → Eval σ y n → m*n < 2^256 →
      Eval σ (.app (.app .mul x) y) (m*n)

set_option autoImplicit true in
inductive Field (σ : Signature) : Raw → Raw → Prop where
  | literal : n < 2^256 → Field σ (.num n) (.num n)
  | name (i : Nat) : Field σ (.atom (i+3)) (.atom (i+3))
  | sum : Eval σ x m → Eval σ y n → m+n < 2^256 →
      Field σ (.app (.app .add x) y) (.num (m+n))
  | product : Eval σ x m → Eval σ y n → m*n < 2^256 →
      Field σ (.app (.app .mul x) y) (.num (m*n))

set_option autoImplicit true in
inductive Computed (σ : Signature) : Raw → Raw → Prop where
  | head (i : Nat) : Computed σ (.atom (i+3)) (.atom (i+3))
  | push : Computed σ f g → Field σ x y → Computed σ (.app f x) (.app g y)

variable {σ : Signature} {x y : Raw} {n : Nat}

theorem Eval.forward (h : Eval σ x n) : Forward σ.env x (.num n) := by
  induction h with
  | literal => exact .refl
  | name read => exact read.forward
  | sum _ _ _ l r => exact .trans (.app (.app .refl l) r) .add
  | product _ _ _ l r => exact .trans (.app (.app .refl l) r) .mul

theorem Field.forward (h : Field σ x y) : Forward σ.env x y := by
  cases h with
  | name | literal => exact .refl
  | sum l r ok => exact (Eval.sum l r ok).forward
  | product l r ok => exact (Eval.product l r ok).forward

theorem Computed.forward (h : Computed σ x y) : Forward σ.env x y := by
  induction h with
  | head => exact .refl
  | push _ a f => exact .app f a.forward

#print axioms Eval.forward
#print axioms Computed.forward

private theorem read_unique {t : Raw} {i j m : Nat} (a : NatRead σ t m i)
    (b : NatRead σ t n j) : m = n := by
  induction a generalizing j n with
  | literal => cases b; rfl
  | name _ body _ _ ih =>
    cases b with
    | name _ value _ next =>
      cases Option.some.inj (body.symm.trans value)
      exact ih next

theorem Eval.unique {m : Nat} (a : Eval σ x m) (b : Eval σ x n) : m = n := by
  induction a generalizing n with
  | literal => cases b; rfl
  | name read => cases b with | name next => exact read_unique read next
  | sum _ _ _ l r =>
    cases b with
    | sum a b _ => rw [l a,r b]
  | product _ _ _ l r =>
    cases b with
    | product a b _ => rw [l a,r b]

theorem Field.unique {z : Raw} (a : Field σ x y) (b : Field σ x z) : y = z := by
  cases a with
  | name | literal => cases b; rfl
  | sum l r _ => cases b with | sum a b _ => rw [l.unique a,r.unique b]
  | product l r _ => cases b with | product a b _ => rw [l.unique a,r.unique b]

-- The completed signature and written application determine the
-- entire concrete goal, including its non-arithmetic operands.
theorem Computed.unique {z : Raw} (a : Computed σ x y) (b : Computed σ x z) : y = z := by
  induction a generalizing z with
  | head => cases b; rfl
  | push _ x ih =>
    cases b with
    | push g y => rw [ih g,x.unique y]

#print axioms Computed.unique

namespace Arithmetic

-- Both subtrees must evaluate, even under multiplication by zero.
-- The enclosing matcher prepays both syntax trees. Each operation
-- and every earlier binding reference consumes additional work.
private def evaluate (σ : Signature) : (t : Raw) → (fuel : Nat) →
    Option {z : Nat × Nat // z.2 ≤ fuel ∧ Eval σ t z.1}
  | .num n,fuel => do
    if h : n < 2^256 then return ⟨(n,fuel),Nat.le_refl _,.literal h⟩
    failure
  | .atom (i+3),fuel => do
    let ⟨(n,left),hit⟩ ← (readNat σ fuel (.atom (i+3))).attach
    return ⟨(n,left),by
      obtain ⟨k,cost,valid⟩ := readNat_ok hit
      exact ⟨by dsimp; omega,.name valid⟩⟩
  | .app (.app .add x) y,fuel+1 => do
    let ⟨(m,a),l,first⟩ ← evaluate σ x fuel
    let ⟨(n,b),r,second⟩ ← evaluate σ y a
    if h : m+n < 2^256 then return ⟨(m+n,b),by omega,.sum first second h⟩
    failure
  | .app (.app .mul x) y,fuel+1 => do
    let ⟨(m,a),l,first⟩ ← evaluate σ x fuel
    let ⟨(n,b),r,second⟩ ← evaluate σ y a
    if h : m*n < 2^256 then return ⟨(m*n,b),by omega,.product first second h⟩
    failure
  | _,_ => none
termination_by t _ => sizeOf t
decreasing_by all_goals simp_wf <;> omega

private def field (σ : Signature) : (s t : Raw) → (fuel : Nat) →
    Option {left : Nat // left ≤ fuel ∧ Field σ s t}
  | .atom (i+3),.atom (j+3),fuel => do
    if eq : i = j then return ⟨fuel,Nat.le_refl _,by subst j; exact .name i⟩
    failure
  | s,.num n,fuel => do
    if nom : (s matches .atom _) = false then
      let ⟨(m,left),le,ok⟩ ← evaluate σ s fuel
      if eq : m = n then
        return ⟨left,le,by
          subst n
          dsimp only at ok
          cases ok with
          | literal h => exact .literal h
          | name => contradiction
          | sum a b bound => exact .sum a b bound
          | product a b bound => exact .product a b bound⟩
    failure
  | _,_,_ => none

private def spine (σ : Signature) : (s t : Raw) → (fuel : Nat) →
    Option {left : Nat // left ≤ fuel ∧ Computed σ s t}
  | .atom (i+3),.atom (j+3),fuel => do
    if eq : i = j then return ⟨fuel,Nat.le_refl _,by subst j; exact .head i⟩
    failure
  | .app f x,.app g y,fuel => do
    let ⟨n,a,h⟩ ← spine σ f g fuel
    let ⟨m,b,v⟩ ← field σ x y n
    return ⟨m,Nat.le_trans b a,.push h v⟩
  | _,_,_ => none

def verify (σ : Signature) (source actual : Raw) (fuel : Nat) :
    Option {left : Nat // left < fuel ∧ Computed σ source actual} := do
  let ⟨n,a⟩ ← Meter.reserve source fuel
  let ⟨m,b⟩ ← Meter.reserve actual n
  let ⟨left,c,ok⟩ ← spine σ source actual m
  return ⟨left,by omega,ok⟩

#print axioms verify

-- Replacing an untouched name by its value would change the graph.
-- Zero multiplication cannot discard an unknown or overflowing child.
#guard Id.run do
  let family := Raw.pi .many .nat (.pi .many .nat .universe)
  let σ := arrayPrefix #[⟨"n",.nat,[]⟩,⟨"k",.nat,[]⟩,⟨"opaque",.nat,[]⟩,
    ⟨"expr",.nat,[]⟩,⟨"p",family,["arrow","arrow"]⟩] 5
  let plus := fun x y => Raw.app (.app .add x) y
  let times := fun x y => Raw.app (.app .mul x) y
  let prefixAt := fun x t => Raw.app (.app (.atom 7) x) t
  let σ := {σ with env := {σ.env with body := fun
    | 3 => some (.num 7)
    | 4 => some (.atom 3)
    | 6 => some (plus (.num 3) (.num 4))
    | _ => none}}
  let x := Raw.atom 4
  let source := prefixAt x (plus (times (.num 3) x) (.num 2))
  let actual := prefixAt x (.num 23)
  let some result := verify σ source actual 1024 | return false
  let used := 1024-result.val
  let noZero := fun t => (verify σ (prefixAt x (times (.num 0) t)) (prefixAt x (.num 0)) 1024).isNone
  let top := Raw.num (2^256-1)
  return (verify σ source actual used).isSome && (verify σ source actual (used-1)).isNone &&
    (verify σ source (prefixAt (.num 7) (.num 23)) 1024).isNone &&
    (verify σ source (prefixAt x (.num 24)) 1024).isNone &&
    (verify σ (prefixAt x (times top (.num 1))) (prefixAt x top) 1024).isSome &&
    noZero (.atom 5) && noZero (.atom 6) && noZero (plus top (.num 1)) &&
    noZero (times top (.num 2)) && noZero (.num (2^256))

end Arithmetic
end No.LFRelative.Sequence
