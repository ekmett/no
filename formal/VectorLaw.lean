import EventUsage
import OpenedProgram

/- Element semantics for an erased application of the abstract vector library.
   A checked type establishes which declarations may occupy the five roles.
   It says nothing about the behavior of those declarations. -/
namespace No.VectorLaw
open Index IndexEvents

inductive Role where
  | nil | cons | replicate | zipWith | fold
  deriving DecidableEq

private def vec (v : Nat) (n : Ix) (a : Ty) : Ty := .family v (.nat n (.ty a .nil))

-- Only for role comparison, look under leading type binders for the
-- erased length. Its index lives on a separate stack. Leave every type
-- binder and every reference in the body in its original order.
def lengthBody : Ty → Option Ty
  | .pi .zero b => some b
  | .allTy b => return .allTy (← lengthBody b)
  | _ => none

-- The matched prefix contains exactly these type binders before the
-- length. No live, natural or motive binder can move across it.
theorem lengthBody_exact {t b} (ok : lengthBody t = some b) :
    ∃ n a, t = Nat.repeat Ty.allTy n (.pi .zero a) ∧ b = Nat.repeat Ty.allTy n a := by
  cases t with
  | pi q a =>
    cases q <;> simp [lengthBody] at ok
    subst b
    exact ⟨0,a,rfl,rfl⟩
  | allTy a =>
    obtain ⟨c,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨n,d,hd,rfl⟩ := lengthBody_exact read
    exact ⟨n+1,d,congrArg Ty.allTy hd,rfl⟩
  | _ => simp [lengthBody] at ok
termination_by structural t

-- v is the family key read from the goal. The three variable stacks
-- in the signatures count naturals, types and motives independently.
private def classify (v : Nat) (t : Ty) : Option Role :=
  let V := vec v
  let a := Ty.tvar 0
  let n := Ix.var 0
  let next := Ix.add n (.lit 1)
  let P := fun x => Ty.motive 0 [x]
  let binary := Ty.arr .one (.tvar 2) (.arr .one (.tvar 1) a)
  let step := Ty.pi .zero (.arr .one a (.arr .one (P n) (P next)))
  let indexed := lengthBody t
  if t = .allTy (V (.lit 0) a) then some .nil
  else if indexed = some (.allTy (.arr .one a (.arr .one (V n a) (V next a)))) then some .cons
  else if t = .pi .many (.allTy (.arr .many a (V n a))) ∨
          t = .pi .one (.allTy (.arr .many a (V n a))) then some .replicate
  else if indexed = some (.allTy (.allTy (.allTy (.arr .many binary
      (.arr .one (V n (.tvar 2)) (.arr .one (V n (.tvar 1)) (V n a))))))) then some .zipWith
  else if indexed = some (.allTy (.arr .one (V n a) (.allMotive 1
      (.arr .one (P (.lit 0)) (.arr .many step (P n)))))) then some .fold
  else none

-- Lengths disappear in the list model, but the element types of nil and
-- cons differ between a fold over rows and a fold over individual cells.
inductive Layer where
  | cell
  | vec (a : Layer)
  deriving DecidableEq

private def layer (v : Nat) : Ty → Option Layer
  | .tvar 0 => some .cell
  | .family w (.nat _ (.ty a .nil)) => do
    guard (w = v)
    return .vec (← layer v a)
  | _ => none

inductive Op where
  | nil (a : Layer)
  | cons (a : Layer)
  | replicate (a : Layer)
  | zipWith (a b c : Layer)
  | fold (a acc : Layer)
  deriving DecidableEq

private def specialize : Role → List Layer → Option Op
  | .nil,[a] => some (.nil a)
  | .cons,[a] => some (.cons a)
  | .replicate,[a] => some (.replicate a)
  | .zipWith,[a,b,c] => some (.zipWith a b c)
  | .fold,[a,b] => some (.fold a b)
  | _,_ => none

inductive Expr where
  | width
  | matrix
  | prim (op : Op)
  | app (f x : Expr)
  deriving DecidableEq

-- Each type argument specializes the head of its application spine.
-- In particular the fold's motive follows the live argument. Collect its
-- result layer along the function edge, never along the argument edge.
private def erase (v : Nat) (roles : List (Option Role)) (width : Nat) :
    Proof → List Layer → Option Expr
  | .localVar 0,[] => some .matrix
  | .localVar (i+1),args => do return .prim (← specialize (← roles[i]?.join) args)
  | .natural (.var i),[] => if i = width then some .width else none
  | .intro .zero b,args => erase v roles (width+1) b args
  | .atTy _ a f,args | .atMotive 1 _ a f,args => do
    erase v roles width f ((← layer v a)::args)
  | .atNat .zero _ f _,args => erase v roles width f args
  | .atNat _ _ f (.var i),args => do
    guard (i = width)
    return .app (← erase v roles width f args) .width
  | .app q _ f x,args => do
    guard (q ≠ .zero)
    return .app (← erase v roles width f args) (← erase v roles width x [])
  | _,_ => none

def project (s : Statement) (term : Proof) : Option Expr := do
  let .pi .zero (.pi q (.allTy (.arr .one (.family v _) _))) := s.goal | failure
  let matrix := fun i j => vec v (.var i) (vec v (.var j) (.tvar 0))
  guard (q ≠ .zero ∧ s.goal = .pi .zero (.pi q (.allTy (.arr .one (matrix 1 0) (matrix 0 1)))))
  let .intro .zero (.intro r (.introTy (.lam .one b))) := term | failure
  guard (q = r)
  let roles := s.globals.map (classify v)
  guard (roles.filterMap id).Nodup
  erase v roles 0 b []

def read (dag source : String) : Option Expr := do
  let s ← statement (← EventText.header source) dag
  project s (← program s).term

abbrev row := Layer.vec .cell

def columnsOf (xs : Expr) : Expr :=
  .app (.app (.app (.prim (.fold row (.vec row))) xs)
    (.app (.app (.prim (.replicate row)) .width) (.prim (.nil .cell))))
    (.app (.prim (.zipWith .cell row row)) (.prim (.cons .cell)))

def columns := columnsOf .matrix

universe u
abbrev Matrix (α : Type u) := List (List α)

def Layer.denote (α : Type u) : Layer → Type u
  | .cell => α
  | .vec a => List (a.denote α)

structure Library (α : Type u) where
  nil : (a : Layer) → List (a.denote α)
  cons : (a : Layer) → a.denote α → List (a.denote α) → List (a.denote α)
  replicate : (a : Layer) → Nat → a.denote α → List (a.denote α)
  zipWith : (a b c : Layer) → (a.denote α → b.denote α → c.denote α) →
    List (a.denote α) → List (b.denote α) → List (c.denote α)
  fold : (a b : Layer) → List (a.denote α) → b.denote α →
    (a.denote α → b.denote α → b.denote α) → b.denote α

structure Laws {α : Type u} (ops : Library α) : Prop where
  nil : ∀ a, ops.nil a = []
  cons : ∀ a x xs, ops.cons a x xs = x :: xs
  replicate : ∀ a m x, ops.replicate a m x = List.replicate m x
  zipWith : ∀ a b c f xs ys, xs.length = ys.length →
    ops.zipWith a b c f xs ys = List.zipWith f xs ys
  base : ∀ a b z step, ops.fold a b [] z step = z
  step : ∀ a b x xs z f, ops.fold a b (x :: xs) z f = f x (ops.fold a b xs z f)

def lists (α : Type u) : Library α :=
  ⟨fun _ => [],fun _ => List.cons,fun _ => List.replicate,
    fun _ _ _ => List.zipWith,fun _ _ xs z f => xs.foldr f z⟩

theorem lists_lawful (α : Type u) : Laws (lists α) := by
  constructor <;> intros <;> rfl

variable {α : Type u} {ops : Library α}

theorem rebuild (law : Laws ops) (a : Layer) (xs : List (a.denote α)) :
    ops.fold a (.vec a) xs (ops.nil a) (ops.cons a) = xs := by
  induction xs with
  | nil => rw [law.base,law.nil]
  | cons x xs ih => rw [law.step,ih,law.cons]

-- These sorts describe the list interpretation, including partial applications.
-- LF typing and linear usage are checked separately on the original term.
private inductive Tag where
  | width
  | data (a : Layer)
  | fn (a b : Tag)
  deriving DecidableEq

private def Tag.denote (α : Type u) : Tag → Type u
  | .width => ULift Nat
  | .data a => a.denote α
  | .fn a b => a.denote α → b.denote α

private def Op.tag : Op → Tag
  | .nil a => .data (.vec a)
  | .cons a => .fn (.data a) (.fn (.data (.vec a)) (.data (.vec a)))
  | .replicate a => .fn .width (.fn (.data a) (.data (.vec a)))
  | .zipWith a b c =>
    .fn (.fn (.data a) (.fn (.data b) (.data c)))
      (.fn (.data (.vec a)) (.fn (.data (.vec b)) (.data (.vec c))))
  | .fold a b =>
    .fn (.data (.vec a)) (.fn (.data b) (.fn (.fn (.data a) (.fn (.data b) (.data b))) (.data b)))

private def Op.value (ops : Library α) : (op : Op) → op.tag.denote α
  | .nil a => ops.nil a
  | .cons a => ops.cons a
  | .replicate a => fun n => ops.replicate a n.down
  | .zipWith a b c => ops.zipWith a b c
  | .fold a b => ops.fold a b

private abbrev Value (α : Type u) := (k : Tag) × k.denote α

private def applyValue (f x : Option (Value α)) : Option (Value α) := do
  let ⟨.fn a b,g⟩ ← f | failure
  let ⟨c,y⟩ ← x
  if h : c = a then return ⟨b,g (h ▸ y)⟩ else failure

private def eval (ops : Library α) (m : Nat) (xs : Matrix α) : Expr → Option (Value α)
  | .width => some ⟨.width,⟨m⟩⟩
  | .matrix => some ⟨.data (.vec row),xs⟩
  | .prim op => some ⟨op.tag,op.value ops⟩
  | .app f x => applyValue (eval ops m xs f) (eval ops m xs x)

def run (ops : Library α) (m : Nat) (xs : Matrix α) (e : Expr) : Option (Matrix α) := do
  let ⟨.data (.vec (.vec .cell)),ys⟩ ← eval ops m xs e | failure
  return ys

-- Only follow the function spine to learn the result sort of a successful evaluation.
private def result : Expr → Option Tag
  | .width => some .width
  | .matrix => some (.data (.vec row))
  | .prim op => some op.tag
  | .app f _ => do
    let .fn _ b ← result f | failure
    return b

private theorem result_of_eval {e m xs value} (ok : eval ops m xs e = some value) :
    result e = some value.1 := by
  induction e generalizing value with
  | width | matrix | prim => simp only [eval] at ok; cases ok; rfl
  | app f x ih _ =>
    cases hf : eval ops m xs f with
    | none => simp [eval,hf,applyValue] at ok
    | some fn =>
      obtain ⟨t,g⟩ := fn
      simp only [result,ih hf]
      cases hx : eval ops m xs x with
      | none => cases t <;> simp [eval,hf,hx,applyValue] at ok
      | some arg =>
        obtain ⟨c,y⟩ := arg
        cases t <;> simp [eval,hf,hx,applyValue] at ok
        split at ok
        · cases ok; rfl
        · contradiction

-- Rebuild only a vector of the declared layer. On an ill-sorted subject
-- the application can fail, so dropping it unconditionally is unsound.
private def contract (f x : Expr) : Expr :=
  match f,x with
  | .app (.app (.prim (.fold a b)) ys) (.prim (.nil c)), .prim (.cons d) =>
    if b = .vec a ∧ c = a ∧ d = a ∧ result ys = some (.data (.vec a)) then ys else .app f x
  | _,_ => .app f x

def normalize : Expr → Expr
  | .app f x => contract (normalize f) (normalize x)
  | e => e

-- The parser bounds the expanded input graph. A successful contraction
-- simply returns a subexpression, without substituting or copying it.
theorem normalize_size (e : Expr) : sizeOf (normalize e) ≤ sizeOf e := by
  have bound (f x : Expr) : sizeOf (contract f x) ≤ sizeOf (Expr.app f x) := by
    unfold contract
    split
    · split <;> simp <;> omega
    · exact Nat.le_refl _
  induction e with
  | app f x ihf ihx =>
    rw [normalize]
    apply Nat.le_trans (bound _ _)
    simp
    omega
  | _ => exact Nat.le_refl _

private theorem contract_sound (law : Laws ops) (m : Nat) (xs : Matrix α) (f x : Expr) :
    eval ops m xs (contract f x) = eval ops m xs (.app f x) := by
  unfold contract
  split
  · rename_i a b ys c d
    split
    · rename_i matchTypes
      obtain ⟨rfl,rfl,rfl,ty⟩ := matchTypes
      cases h : eval ops m xs ys with
      | none => simp [eval,h,applyValue,Op.tag]
      | some v =>
        obtain ⟨k,z⟩ := v
        have key : k = .data (.vec d) := Option.some.inj ((result_of_eval h).symm.trans ty)
        subst k
        simp [eval,h,applyValue,Op.tag,Op.value,rebuild law]
    · rfl
  · rfl

private theorem eval_normalize (law : Laws ops) (m : Nat) (xs : Matrix α) (e : Expr) :
    eval ops m xs (normalize e) = eval ops m xs e := by
  induction e with
  | app f x ihf ihx =>
    rw [normalize,contract_sound law,eval,eval,ihf,ihx]
  | _ => rfl

theorem run_normalize (law : Laws ops) (m : Nat) (xs : Matrix α) (e : Expr) :
    run ops m xs (normalize e) = run ops m xs e := by
  simp only [run,eval_normalize law]

theorem computation (ops : Library α) (m : Nat) (xs : Matrix α) :
    run ops m xs columns = some (ops.fold row (.vec row) xs
      (ops.replicate row m (ops.nil .cell)) (ops.zipWith .cell row row (ops.cons .cell))) := by rfl

-- An implementation can prepend cells and still append whole rows.
-- The second program needs the law at both types, even on a 2 by 1 input.
private def appendAt (bad : Layer) : Library Nat :=
  { lists Nat with cons := fun a x xs => if a = bad then xs ++ [x] else x :: xs }

private def copyRows : Expr :=
  .app (.app (.app (.prim (.fold row (.vec row))) .matrix) (.prim (.nil row))) (.prim (.cons row))

#guard run (appendAt .cell) 1 [[0],[1]] columns == some [[1,0]]
#guard run (appendAt row) 1 [[0],[1]] columns == some [[0,1]]
#guard run (appendAt row) 1 [[0],[1]] (columnsOf copyRows) == some [[1,0]]

variable {n m : Nat}

def rows (x : Fin n → Fin m → α) : Matrix α :=
  List.ofFn fun i => List.ofFn (x i)

theorem elements (law : Laws ops) (x : Fin n → Fin m → α) :
    run ops m (rows x) columns = some (rows fun j i => x i j) := by
  rw [computation]
  congr 1
  induction n with
  | zero =>
    simp only [rows,List.ofFn_zero,law.base,law.nil,law.replicate]
    apply List.ext_getElem <;> simp
  | succ n ih =>
    rw [show rows x = List.ofFn (x 0) :: rows (fun i => x i.succ) from List.ofFn_succ]
    rw [law.step,ih,law.zipWith _ _ _ _ _ _ (by simp [rows])]
    apply List.ext_getElem <;> simp [rows,law.cons]

-- The two evidence routes share the same statement and program.
-- The library laws determine element behavior at every nesting depth.
private theorem recognized {s : Statement} {t : Proof}
    (live : (project s t).map normalize = some columns) :
    ∀ {α : Type u} {ops : Library α}, Laws ops → ∀ {n m} (x : Fin n → Fin m → α),
      (project s t).bind (run ops m (rows x)) = some (rows fun j i => x i j) := by
  intro α ops law n m x
  obtain ⟨e,proj,norm⟩ := Option.map_eq_some_iff.mp live
  rw [proj,Option.bind_some,← run_normalize law,norm]
  exact elements law x

-- Recognize the normalized tree, then transport the result back to the
-- projection of the actual checked program.
theorem checked {trace dag source} (ok : validate trace dag source = true)
    (live : (read dag source).map normalize = some columns) :
    ∃ h s p, EventText.header source = some h ∧ statement h dag = some s ∧
      program s = some p ∧ (witness s trace).isSome ∧
      IndexEvents.Reads s.graph [] s.graph.root p.term ∧
      verify s.globals s.goal p.term = true ∧
      ∀ {α : Type u} {ops : Library α}, Laws ops → ∀ {n m} (x : Fin n → Fin m → α),
        (project s p.term).bind (run ops m (rows x)) = some (rows fun j i => x i j) := by
  obtain ⟨h,s,p,src,stmt,built,record,seen,valid⟩ := IndexEvents.sound ok
  refine ⟨h,s,p,src,stmt,built,record,seen,valid,recognized ?_⟩
  simpa only [read,src,stmt,built,Option.bind_eq_bind,Option.bind_some] using live

-- The first erased natural in this projection selects the indexed
-- judgment. The opening supplies all typing and usage obligations.
theorem opened {dag source tape record}
    (ok : EventProof.linkText dag source tape record = true)
    (live : (read dag source).map normalize = some columns) :
    ∃ h s p, EventText.header source = some h ∧ statement h dag = some s ∧
      program s = some p ∧ IndexEvents.Reads s.graph [] s.graph.root p.term ∧
      verify s.globals s.goal p.term = true ∧
      ∀ {α : Type u} {ops : Library α}, Laws ops → ∀ {n m} (x : Fin n → Fin m → α),
        (project s p.term).bind (run ops m (rows x)) = some (rows fun j i => x i j) := by
  obtain ⟨e,observed,norm⟩ := Option.map_eq_some_iff.mp live
  obtain ⟨h,src,rest⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨s,stmt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨p,built,proj⟩ := Option.bind_eq_some_iff.mp rest
  have indexed : h.indexed = true := by
    unfold project at proj
    split at proj
    · exact IndexEvents.erased_goal stmt (by assumption)
    · contradiction
  obtain ⟨_,_,_,_,_,_,valid⟩ := EventProof.linked_program ok src stmt built (.inl indexed)
  exact ⟨h,s,p,src,stmt,built,valid.1,valid.2.1,recognized (by rw [proj,Option.map_some,norm])⟩

#print axioms lengthBody_exact
#print axioms lists_lawful
#print axioms rebuild
#print axioms normalize_size
#print axioms run_normalize
#print axioms elements
#print axioms checked
#print axioms opened
end No.VectorLaw
