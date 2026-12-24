import Std

/- A semantic batch opening. Addresses are paths from the root. A closed
   subtree contributes exactly one digest. The byte codec and the ordering
   of siblings within each serialized level are separate obligations. -/
namespace No.Merkle
variable {A H : Type}

inductive Tree (A : Type) where
  | leaf (row : A)
  | branch (left right : Tree A)

inductive Opening (A H : Type) where
  | closed (digest : H)
  | cell (row : A)
  | branch (left right : Opening A H)

structure Hash (A H : Type) where
  leaf : A → H
  node : H → H → H

def root (h : Hash A H) : Tree A → H
  | .leaf x => h.leaf x
  | .branch l r => h.node (root h l) (root h r)

def digest (h : Hash A H) : Opening A H → H
  | .closed d => d
  | .cell x => h.leaf x
  | .branch l r => h.node (digest h l) (digest h r)

def reveal (h : Hash A H) (pick : A → Bool) : Tree A → Opening A H
  | .leaf x => if pick x then .cell x else .closed (h.leaf x)
  | .branch l r =>
    let a := reveal h pick l
    let b := reveal h pick r
    match a, b with
    | .closed x, .closed y => .closed (h.node x y)
    | _, _ => .branch a b

theorem honest (h : Hash A H) (pick : A → Bool) (t : Tree A) :
    digest h (reveal h pick t) = root h t := by
  induction t with
  | leaf x => simp [reveal, root]; split <;> rfl
  | branch l r hl hr =>
    rw [reveal, root, ← hl, ← hr]
    cases reveal h pick l <;> cases reveal h pick r <;> rfl

def get : Tree A → List Bool → Option A
  | .leaf x, [] => some x
  | .branch l _, false :: path => get l path
  | .branch _ r, true :: path => get r path
  | _, _ => none

def read : Opening A H → List Bool → Option A
  | .cell x, [] => some x
  | .branch l _, false :: path => read l path
  | .branch _ r, true :: path => read r path
  | _, _ => none

theorem requested (h : Hash A H) (pick : A → Bool) (t : Tree A) (path : List Bool) :
    read (reveal h pick t) path = (get t path).filter pick := by
  induction t generalizing path with
  | leaf x =>
    cases path <;> simp [get, reveal, Option.filter] <;> split <;> rfl
  | branch l r hl hr =>
    rw [reveal]
    cases path with
    | nil =>
      cases reveal h pick l <;> cases reveal h pick r <;> rfl
    | cons dir path =>
      cases dir
      · rw [get, ← hl]
        cases reveal h pick l <;> cases reveal h pick r <;> rfl
      · rw [get, ← hr]
        cases reveal h pick l <;> cases reveal h pick r <;> rfl

-- Require equal shapes only at disclosed nodes. No injectivity of a
-- finite hash function over its whole input domain is assumed.
-- Local binding hypothesis for the pairs actually compared.
def Bound (h : Hash A H) : Tree A → Opening A H → Prop
  | _, .closed _ => True
  | .leaf x, .cell y => h.leaf y = h.leaf x → y = x
  | .branch l r, .branch a b =>
    (h.node (digest h a) (digest h b) = h.node (root h l) (root h r) →
      digest h a = root h l ∧ digest h b = root h r) ∧
    Bound h l a ∧ Bound h r b
  | _, _ => False

theorem binding {h : Hash A H} {t : Tree A} {p : Opening A H}
    (bound : Bound h t p) (same : digest h p = root h t)
    {path : List Bool} {x : A} (opened : read p path = some x) :
    get t path = some x := by
  induction t generalizing p path with
  | leaf y =>
    cases p with
    | closed => cases path <;> contradiction
    | branch => contradiction
    | cell z =>
      have eq : z = y := bound same
      subst z
      cases path <;> exact opened
  | branch l r hl hr =>
    cases p with
    | closed => cases path <;> contradiction
    | cell => contradiction
    | branch a b =>
      obtain ⟨left, right⟩ := bound.1 same
      cases path with
      | nil => contradiction
      | cons dir path =>
        cases dir
        · exact hl bound.2.1 left (path := path) opened
        · exact hr bound.2.2 right (path := path) opened

#print axioms honest
#print axioms requested
#print axioms binding
end No.Merkle
