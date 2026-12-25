import IndexEvents

/- Element semantics for an erased application of the abstract vector library.
   A checked type establishes which declarations may occupy the five roles.
   It says nothing about the behavior of those declarations. -/
namespace No.VectorLaw
open Index IndexEvents

inductive Role where
  | nil | cons | replicate | zipWith | fold
  deriving DecidableEq

private def vec (v : Nat) (n : Ix) (a : Ty) : Ty := .family v (.nat n (.ty a .nil))

-- v is the family key read from the goal. The three variable stacks
-- in the signatures count naturals, types and motives independently.
private def classify (v : Nat) (t : Ty) : Option Role :=
  let V := vec v
  let a := Ty.tvar 0
  let n := Ix.var 0
  let next := Ix.add n (.lit 1)
  let P := Ty.motive 0
  let binary := Ty.arr .one (.tvar 2) (.arr .one (.tvar 1) a)
  let step := Ty.pi .zero (.arr .one a (.arr .one (P n) (P next)))
  if t = .allTy (V (.lit 0) a) then some .nil
  else if t = .pi .zero (.allTy (.arr .one a (.arr .one (V n a) (V next a)))) then some .cons
  else if t = .pi .many (.allTy (.arr .many a (V n a))) ∨
          t = .pi .one (.allTy (.arr .many a (V n a))) then some .replicate
  else if t = .pi .zero (.allTy (.allTy (.allTy (.arr .many binary
      (.arr .one (V n (.tvar 2)) (.arr .one (V n (.tvar 1)) (V n a))))))) then some .zipWith
  else if t = .pi .zero (.allTy (.arr .one (V n a) (.allMotive
      (.arr .one (P (.lit 0)) (.arr .many step (P n)))))) then some .fold
  else none

inductive Expr where
  | width
  | matrix
  | prim (op : Role)
  | app (f x : Expr)
  deriving DecidableEq

-- The width is the only live natural. Under an erased natural lambda
-- its index increases. An object variable uses a separate stack.
private def erase (objs : List (Option Expr)) (width : Nat) : Proof → Option Expr
  | .localVar i => objs[i]?.join
  | .natural (.var i) => if i = width then some .width else none
  | .intro .zero b => erase objs (width+1) b
  | .introTy b | .introMotive b | .atTy _ _ b | .atMotive _ _ b | .atNat .zero _ b _ =>
    erase objs width b
  | .atNat _ _ f (.var i) => do
    guard (i = width)
    return .app (← erase objs width f) .width
  | .app q _ f x => do
    guard (q ≠ .zero)
    return .app (← erase objs width f) (← erase objs width x)
  | _ => none

def project (s : Statement) (term : Proof) : Option Expr := do
  let .pi .zero (.pi q (.allTy (.arr .one (.family v _) _))) := s.goal | failure
  let matrix := fun i j => vec v (.var i) (vec v (.var j) (.tvar 0))
  guard (q ≠ .zero ∧ s.goal = .pi .zero (.pi q (.allTy (.arr .one (matrix 1 0) (matrix 0 1)))))
  let .intro .zero (.intro r (.introTy (.lam .one b))) := term | failure
  guard (q = r)
  let roles := s.globals.map (classify v)
  guard (roles.filterMap id).Nodup
  erase (some .matrix :: roles.map (Option.map Expr.prim)) 0 b

def read (dag source : String) : Option Expr := do
  let s ← statement (← EventText.header source) dag
  project s (← program s).term

-- The live expression of interest, independent of all names and numbering.
def columns : Expr :=
  .app (.app (.app (.prim .fold) .matrix) (.app (.app (.prim .replicate) .width) (.prim .nil)))
    (.app (.prim .zipWith) (.prim .cons))

-- Only the instances of the five operations used here need an interpretation.
-- Width and matrix are supplied separately even when no rows are present.
universe u
abbrev Matrix (α : Type u) := List (List α)
abbrev Prepend (α : Type u) := α → List α → List α
abbrev Step (α : Type u) := List α → Matrix α → Matrix α

structure Library (α : Type u) where
  nil : List α
  cons : Prepend α
  replicate : Nat → List α → Matrix α
  zipWith : Prepend α → Step α
  fold : Matrix α → Matrix α → Step α → Matrix α

structure Laws {α : Type u} (ops : Library α) : Prop where
  nil : ops.nil = []
  cons : ∀ a xs, ops.cons a xs = a :: xs
  replicate : ∀ m x, ops.replicate m x = List.replicate m x
  zipWith : ∀ f xs ys, xs.length = ys.length → ops.zipWith f xs ys = List.zipWith f xs ys
  base : ∀ z step, ops.fold [] z step = z
  step : ∀ x xs z f, ops.fold (x :: xs) z f = f x (ops.fold xs z f)

def lists (α : Type u) : Library α :=
  ⟨[],List.cons,List.replicate,List.zipWith,fun xs z f => xs.foldr f z⟩

theorem lists_lawful (α : Type u) : Laws (lists α) :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

-- Interpret applications compositionally. These runtime sorts are separate
-- from LF typing. They keep the domains of partial applications explicit.
private inductive SortTag where
  | width | cell | row | matrix
  | fn (a b : SortTag)
  deriving DecidableEq

private def SortTag.denote (α : Type u) : SortTag → Type u
  | .width => ULift Nat
  | .cell => α
  | .row => List α
  | .matrix => Matrix α
  | .fn a b => a.denote α → b.denote α

private abbrev Value (α : Type u) := (k : SortTag) × k.denote α
variable {α : Type u}

private def eval (ops : Library α) (m : Nat) (xs : Matrix α) : Expr → Option (Value α)
  | .width => some ⟨.width,⟨m⟩⟩
  | .matrix => some ⟨.matrix,xs⟩
  | .prim .nil => some ⟨.row,ops.nil⟩
  | .prim .cons => some ⟨.fn .cell (.fn .row .row),ops.cons⟩
  | .prim .replicate => some ⟨.fn .width (.fn .row .matrix),fun n => ops.replicate n.down⟩
  | .prim .zipWith => some ⟨.fn (.fn .cell (.fn .row .row)) (.fn .row (.fn .matrix .matrix)),
      ops.zipWith⟩
  | .prim .fold => some ⟨.fn .matrix (.fn .matrix (.fn (.fn .row (.fn .matrix .matrix)) .matrix)),
      ops.fold⟩
  | .app f x => do
    let ⟨.fn a b,g⟩ ← eval ops m xs f | failure
    let ⟨c,y⟩ ← eval ops m xs x
    if h : c = a then return ⟨b,g (h ▸ y)⟩ else failure

def run (ops : Library α) (m : Nat) (xs : Matrix α) (e : Expr) : Option (Matrix α) := do
  let ⟨.matrix,ys⟩ ← eval ops m xs e | failure
  return ys

theorem computation (ops : Library α) (m : Nat) (xs : Matrix α) :
    run ops m xs columns =
      some (ops.fold xs (ops.replicate m ops.nil) (ops.zipWith ops.cons)) := by rfl

-- Replacing prepend by append respects the length and reverses this column.
#guard run { lists Nat with cons := fun a xs => xs ++ [a] } 1 [[0],[1]] columns == some [[1,0]]

variable {n m : Nat}
def rows (x : Fin n → Fin m → α) : Matrix α :=
  List.ofFn fun i => List.ofFn (x i)

theorem elements {ops : Library α} (law : Laws ops) (x : Fin n → Fin m → α) :
    run ops m (rows x) columns = some (rows fun j i => x i j) := by
  rw [computation]
  congr 1
  induction n with
  | zero =>
    simp only [rows,List.ofFn_zero,law.base,law.nil,law.replicate]
    apply List.ext_getElem <;> simp
  | succ n ih =>
    rw [show rows x = List.ofFn (x 0) :: rows (fun i => x i.succ) from List.ofFn_succ]
    rw [law.step,ih,law.zipWith _ _ _ (by simp [rows])]
    apply List.ext_getElem <;> simp [rows,law.cons]

theorem checked {trace dag source} (ok : validate trace dag source = true)
    (live : read dag source = some columns) :
    ∃ h s p, EventText.header source = some h ∧ statement h dag = some s ∧
      program s = some p ∧ (witness s trace).isSome ∧
      IndexEvents.Reads s.graph [] s.graph.root p.term ∧
      verify s.globals s.goal p.term = true ∧
      ∀ {α : Type u} {ops : Library α}, Laws ops → ∀ {n m} (x : Fin n → Fin m → α),
        (project s p.term).bind (run ops m (rows x)) = some (rows fun j i => x i j) := by
  obtain ⟨h,s,p,src,stmt,built,record,seen,valid⟩ := IndexEvents.sound ok
  refine ⟨h,s,p,src,stmt,built,record,seen,valid,?_⟩
  intro α ops law n m x
  simp [read,src,stmt,built] at live
  rw [live,Option.bind_some]
  exact elements law x

#print axioms lists_lawful
#print axioms elements
#print axioms checked
end No.VectorLaw
