import Footprint
import Explicit

/- Shared event syntax and resource accounting. IndexEvents replays the
   rows. EventProof uses Reads to relate Core evidence directly to the
   public graph, including arguments omitted by erasure. -/
namespace No.CheckEvents
open Core Footprint Usage

-- Each node in the external graph has a stable id. Global names are
-- interpreted as positions in the public, unrestricted outer context.
inductive Node where
  | var (index : Nat)
  | global (index : Nat)
  | lam (body : Nat)
  | app (fn arg : Nat)
  | pair (left right : Nat)
  | proj (first : Bool) (child : Nat)
  | inj (first : Bool) (child : Nat)
  | cases (scrut left right : Nat)
  deriving DecidableEq

/- Fixed-width rows. Terms reference the external code table. Other
   references index the already processed prefix, with zero reserved for
   the empty environment and footprint. Auxiliary merge rows and
   applications check the same disjoint union. -/
inductive Rule where
  | atom | tvar | all | arrow | both | sum | bind | tbind | use | merge
  | intro | inst
  | goal | num | nadd | nmul | handler
  | mref | mall | mbind | mintro | minst
  | nvar | nlit | fiber | npi | nbind | narg | napp | nintro
  | var | global | lam | app | pair | proj (first : Bool)
  | inj (first : Bool) | arms | cases
  -- Internal phases derived from the parent's argument grade. These
  -- alternatives have no spelling in the external row format.
  | erasedVar | erasedGlobal | erasedApp | zeroApp | erasedProj (first : Bool)

structure Row where
  rule : Rule
  code : Nat := 0
  env : Nat := 0
  ty : Nat := 0
  left : Nat := 0
  right : Nat := 0
  uses : Nat := 0

-- A use names a particular linear binder by its event address. Slots
-- enumerate those addresses from the innermost linear binder out.
abbrev UsesList := List Nat

def budget (slots : List Nat) (xs : UsesList) : Counts := fun i =>
  match slots[i]? with
  | some j => if j ∈ xs then 1 else 0
  | none => 0

def union (left right : UsesList) : Option UsesList :=
  if (left ++ right).Nodup then some (left.merge right (· ≥ ·)) else none

#guard union [9,4] [10,5] == some [10,9,5,4]
#guard union [9,4] [10,4] == none

@[simp] theorem empty (slots : List Nat) : budget slots [] = zero := by
  funext i
  unfold budget zero
  split <;> simp

theorem union_sound {xs ys zs} (slots : List Nat) (ok : union xs ys = some zs) :
    disjoint (budget slots xs) (budget slots ys) ∧
    budget slots zs = merge (budget slots xs) (budget slots ys) := by
  unfold union at ok
  split at ok
  · rename_i nd
    cases ok
    have sep (k : Nat) (h : k ∈ xs) : k ∉ ys :=
      fun m => (List.nodup_append.mp nd).2.2 k h k m rfl
    have mem {k : Nat} : k ∈ xs.merge ys (· ≥ ·) ↔ k ∈ xs ∨ k ∈ ys :=
      (List.merge_perm_append _).mem_iff.trans List.mem_append
    constructor
    · intro i
      cases he : slots[i]? <;> simp [budget, he] <;> grind
    · funext i
      cases he : slots[i]? <;> simp [budget, merge, he, mem] <;> grind
  · contradiction

-- Core interpretation of the graph and opaque object declarations.
structure Statement where
  globals : Ctx
  code : Nat → Option Node
  goal : Ty
  root : Nat
  typeCode : Nat → Option Explicit.Raw

def Statement.argument (s : Statement) (d : Explicit.Ctx) (k : Nat) : Option Ty :=
  match s.code k with
  | some (.var i) => Explicit.readTy d (.var i)
  | some _ => none
  | none => do Explicit.readTy d (← s.typeCode k)

-- Type and term binders share the syntax telescope but only objects
-- have evidence indices. Type arguments are part of the readback even
-- when erasure would remove the whole application.
def rank (cs : Explicit.Ctx) (i : Nat) := ((cs.take i).filterMap id).length

inductive Reads (s : Statement) : Explicit.Ctx → Nat → Evidence → Prop where
  | var : s.code k = some (.var i) → d[i]? = some (some a) → Reads s d k (.var (rank d i))
  | global : s.code k = some (.global i) → Reads s d k (.var ((d.filterMap id).length+i))
  | lam : s.code k = some (.lam i) → Reads s (some a::d) i t → Reads s d k (.lam t)
  | intro : s.code k = some (.lam i) → Reads s (Explicit.under d) i t → Reads s d k (.introTy t)
  | app : s.code k = some (.app i j) → Reads s d i f → Reads s d j x → Reads s d k (.app q a f x)
  | inst : s.code k = some (.app i j) → Reads s d i f → s.argument d j = some a →
      Reads s d k (.elimTy b a f)
  | pair : s.code k = some (.pair i j) → Reads s d i x → Reads s d j y → Reads s d k (.pair x y)
  | fst : s.code k = some (.proj true i) → Reads s d i p → Reads s d k (.fst b p)
  | snd : s.code k = some (.proj false i) → Reads s d i p → Reads s d k (.snd a p)
  | inl : s.code k = some (.inj true i) → Reads s d i p → Reads s d k (.inl p)
  | inr : s.code k = some (.inj false i) → Reads s d i p → Reads s d k (.inr p)
  | cases : s.code k = some (.cases i j l) → Reads s d i x → Reads s d j f →
      Reads s d l g → Reads s d k (.cases a b x f g)

-- One shared LF variable can denote a type and an object under
-- different binders. At a fixed occurrence the two roles are disjoint.
theorem variable_roles {s : Statement} {k i} (node : s.code k = some (.var i))
    {d : Explicit.Ctx} :
    (d[i]? = some none → s.argument d k = some (.atom (Explicit.typeCount (d.take i)))) ∧
    (∀ a, d[i]? = some (some a) → s.argument d k = none ∧
      Reads s d k (.var (rank d i))) := by
  constructor
  · intro hit
    simp [Statement.argument,node,Explicit.readTy,hit,guard]
  · intro a hit
    exact ⟨by simp [Statement.argument,node,Explicit.readTy,hit,guard],.var node hit⟩

def shifted (Γ : Ctx) : Nat → Ctx
  | 0 => Γ
  | n+1 => (shifted Γ n).map raiseTy

-- Count the expanded type before building it. Substitution replaces
-- each free occurrence of the selected variable with the whole argument.
-- Raising that argument under further quantifiers preserves its size.
private def extent (slot : Nat → Nat × Nat) : Ty → Nat × Nat
  | .atom i => slot i
  | .arr a b _ | .both a b =>
    let l := extent slot a
    let r := extent slot b
    (l.1+r.1+1,max l.2 r.2+1)
  | .allTy b =>
    let t := extent (Core.cons (1,1) slot) b
    (t.1+1,t.2+1)
  | .neg b =>
    let t := extent slot b
    (t.1+1,t.2+1)
  | _ => (1,1)

def dimensions := extent fun _ => (1,1)

private theorem size_ren (a : Ty) (σ : Nat → Nat) : dimensions (ren σ a) = dimensions a := by
  have same : Core.cons (1,1) (fun _ => (1,1)) = (fun _ : Nat => (1,1)) := by
    funext i; cases i <;> rfl
  unfold dimensions
  induction a generalizing σ <;> simp_all [ren,extent]

private theorem size_replace (a : Ty) (σ : Nat → Ty) :
    dimensions (replaceTy σ a) = extent (dimensions ∘ σ) a := by
  have same : Core.cons (1,1) (fun _ => (1,1)) = (fun _ : Nat => (1,1)) := by
    funext i; cases i <;> rfl
  have lift (f : Nat → Ty) : dimensions ∘ liftTy f = Core.cons (1,1) (dimensions ∘ f) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact size_ren _ _
  unfold dimensions at *
  induction a generalizing σ <;> simp_all [replaceTy,extent,Function.comp_def]

def fitsInstance (body arg : Ty) : Bool :=
  let (n,d) := extent (Core.cons (dimensions arg) (fun _ => (1,1))) body
  n ≤ 32768 && d ≤ 256

theorem fitsInstance_iff (b a : Ty) : fitsInstance b a = true ↔
    (dimensions (inst b a)).1 ≤ 32768 ∧ (dimensions (inst b a)).2 ≤ 256 := by
  have shape : dimensions ∘ Core.cons a Ty.atom = Core.cons (dimensions a) (fun _ => (1,1)) := by
    funext i; cases i <;> rfl
  simp [fitsInstance,inst,size_replace,shape]

#print axioms variable_roles
#print axioms fitsInstance_iff
#print axioms union_sound
end No.CheckEvents
