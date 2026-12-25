import IndexRename

/- Types and motives use separate lexical slots. A motive family
   supplies its body in a scope with exactly the formal natural
   indices of the occurrence. -/
namespace No.Index
open Kernel (Grade)

inductive ErasedKind where
  | typeVar | motive
  deriving DecidableEq

def ErasedKind.kind : ErasedKind → Kind
  | .typeVar => .typeVar
  | .motive => .motive

structure TypeSubst where
  sort : ErasedKind
  slot : Nat
  family : Nat → Ty

namespace TypeSubst

abbrev arg (s : TypeSubst) := s.family 0

-- A scope may be extended by any sort of binder. Protect all formal
-- indices at each width when shifting the ambient natural variables.
def protect (j : Kind) (n : Nat) : Renaming :=
  fun k => if k = .index then liftMany n (Renaming.insert j k) else Renaming.insert j k

def under (s : TypeSubst) (k : Kind) : TypeSubst :=
  ⟨s.sort,if k = s.sort.kind then s.slot+1 else s.slot,fun n => (protect k n).ty (s.family n)⟩

def underMany (s : TypeSubst) (n : Nat) : TypeSubst :=
  {s with family := fun k => renAll (liftMany k (· + n)) id id (s.family k)}

def slotAt (s : TypeSubst) (k : ErasedKind) (i : Nat) : Option Nat :=
  if s.sort = k then
    if i = s.slot then none else some (if i < s.slot then i else i-1)
  else some i

def typeMap (s : TypeSubst) (i : Nat) :=
  ((slotAt s .typeVar i).map Ty.tvar).getD s.arg

-- The structural action is total on annotations of any width.
-- Close a residual telescope or weaken across surplus coordinates.
-- The arity guard fixes the only entry used by the declared result.
def close : Nat → Ty → Ty
  | 0,p => p
  | n+1,p => .pi .zero (close n p)

def atWidth (k : Nat) (p : Ty) (n : Nat) :=
  if n ≤ k then close (k-n) p else liftTy (n-k) p

def bind (sort : ErasedKind) (width : Nat) (p : Ty) : TypeSubst :=
  ⟨sort,0,atWidth width p⟩

@[simp] theorem atWidth_self (k p) : atWidth k p k = p := by
  simp [atWidth,close]

@[simp] theorem atWidth_zero (p n) : atWidth 0 p n = liftTy n p := by
  cases n with
  | zero => exact (renAll_id p).symm
  | succ => rfl

mutual
  def act (s : TypeSubst) : Ty → Ty
    | .tvar i => s.typeMap i
    | .motive i xs =>
      match s.slotAt .motive i with
      | none => instMany (s.family xs.length) xs
      | some j => .motive j xs
    | .family p xs => .family p (s.args xs)
    | .arr q a b => .arr q (s.act a) (s.act b)
    | .pi q b => .pi q ((s.under .index).act b)
    | .allTy b => .allTy ((s.under .typeVar).act b)
    | .allMotive k b => .allMotive k ((s.under .motive).act b)
    | .both a b => .both (s.act a) (s.act b)
    | .neg a => .neg (s.act a)
    | t => t
  def args (s : TypeSubst) : Args → Args
    | .nil => .nil
    | .nat i xs => .nat i (s.args xs)
    | .ty a xs => .ty (s.act a) (s.args xs)
end

end TypeSubst
end No.Index

/- Retain the checked introduction forms. A type substitution may turn
   an ordinary arrow into a natural product. Reconcile the domain at
   the application using the exact source and expected annotations. -/
namespace No.Index

-- Project the next expected goal. The checker supplies the outer
-- constructor for each call to these projections.
def Ty.body : Ty → Ty
  | .arr _ _ b | .pi _ b | .allTy b | .allMotive _ b | .neg b => b
  | a => a

def Ty.component (side : Bool) : Ty → Ty
  | .both a b => if side then a else b
  | a => a

def Proof.adapt (source target : Ty) (p : Proof) : Proof :=
  if source = target then p else .convert source p

def Proof.specialize (s : TypeSubst) (goal : Ty) : Proof → Proof
  | .lam q p => .lam q (p.specialize s goal.body)
  | .intro q p => .intro q (p.specialize (s.under .index) goal.body)
  | .introTy p => .introTy (p.specialize (s.under .typeVar) goal.body)
  | .introMotive p => .introMotive (p.specialize (s.under .motive) goal.body)
  | .app q a f x =>
    let dom := s.act a
    let head := arrow q a goal
    .app q dom (adapt (s.act head) (arrow q dom (s.act goal)) (f.specialize s head))
      (x.specialize s a)
  | .atNat q b f x =>
    let out := (s.under .index).act b
    adapt (normal (inst out x)) (s.act goal) (.atNat q out (f.specialize s (.pi q b)) x)
  | .atTy b a f =>
    let out := (s.under .typeVar).act b
    let arg := s.act a
    adapt (normal (instTy out arg)) (s.act goal) (.atTy out arg (f.specialize s (.allTy b)))
  | .atMotive k b p f =>
    let out := (s.under .motive).act b
    let arg := (s.underMany k).act p
    adapt (normal (instMotive out arg)) (s.act goal)
      (.atMotive k out arg (f.specialize s (.allMotive k b)))
  | .pair l r => .pair (l.specialize s (goal.component true)) (r.specialize s (goal.component false))
  | .fst b p => .fst (s.act b) (p.specialize s (.both goal b))
  | .snd a p => .snd (s.act a) (p.specialize s (.both a goal))
  | .inl p => .inl (p.specialize s (goal.body.component true).body)
  | .inr p => .inr (p.specialize s (goal.body.component false).body)
  | .cases a b t l r =>
    let dom := s.act a
    let cod := s.act b
    let left := arrow .one a goal
    let right := arrow .one b goal
    .cases dom cod (t.specialize s (either a b))
      (adapt (s.act left) (arrow .one dom (s.act goal)) (l.specialize s left))
      (adapt (s.act right) (arrow .one cod (s.act goal)) (r.specialize s right))
  | .counter q x p => .counter q x (p.specialize s (.neg (inst goal.body.body x)))
  | .unpack q b p k => .unpack q ((s.under .index).act b)
      (p.specialize s (.neg (.pi q b))) (k.specialize s (.pi q (.arr .one (.neg b) (weaken goal))))
  | .cut a t p => .cut (s.act a) (t.specialize s a) (p.specialize s (.neg a))
  | .double p => .double (p.specialize s goal.body.body)
  | .cancel p => .cancel (p.specialize s (.neg (.neg goal)))
  | .convert a p => .convert (s.act a) (p.specialize s a)
  | e => e

@[simp] theorem Proof.adapt_flow (a b p gs) : (adapt a b p).flow gs = p.flow gs := by
  unfold adapt
  split <;> rfl

-- Both proof variables and natural expressions ignore an erased
-- family binder. An arbitrary prefix may contain additional binders
-- of any sort and any number of live linear slots.
private theorem erase_use (before after : Grades) (k : ErasedKind) (w : Kind)
    (other : k.kind ≠ w) (i n : Nat) :
    use w (before ++ after) i n = use w (before ++ (k.kind,.zero)::after) i n := by
  induction before generalizing i n with
  | nil => simp [use,other]
  | cons entry _ ih =>
    obtain ⟨j,q⟩ := entry
    simp only [List.cons_append,use]
    split
    · rfl
    · exact ih _ _

private theorem erase_ix (before after : Grades) (k : ErasedKind) (x : Ix) :
    x.flow (before ++ after) = x.flow (before ++ (k.kind,.zero)::after) := by
  induction x with
  | var i => exact erase_use before after k .index (by cases k <;> decide) i 0
  | _ => simp_all only [Ix.flow]

theorem Proof.specialize_flow (s : TypeSubst) (goal : Ty) (e : Proof)
    (before after : Grades) (k : ErasedKind) :
    (e.specialize s goal).flow (before ++ after) =
      e.flow (before ++ (k.kind,.zero)::after) := by
  induction e generalizing before s goal with
  | localVar i => exact erase_use before after k .proof (by cases k <;> decide) i 0
  | lam q _ ih => exact congrArg (Quantitative.scope q) (ih s goal.body ((.proof,q)::before))
  | intro q _ ih =>
    exact congrArg (Quantitative.scope q) (ih (s.under .index) goal.body ((.index,q)::before))
  | introTy _ ih => exact ih (s.under .typeVar) goal.body ((.typeVar,.zero)::before)
  | introMotive _ ih => exact ih (s.under .motive) goal.body ((.motive,.zero)::before)
  | _ => simp_all only [specialize,adapt_flow,flow,erase_ix before after k]

#print axioms Proof.specialize_flow

#print axioms Proof.adapt_flow
end No.Index
