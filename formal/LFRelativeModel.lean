import LFRelativeSignature

/- Propositional inhabitation over indexed families. Each opaque sort
   has its own tagged carrier, which may be empty. A value supplies a
   token and a membership predicate at each list of index arguments.
   The interpretation of a family can depend on every supplied token.
   This model concerns the sorted fragment of the raw judgment. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)

inductive Token (carrier : Nat → Type) where
  | nat (n : Nat)
  | int (z : Int)
  | nominal (i : Nat) (x : carrier i)
  | other

structure Model where
  carrier : Nat → Type
  index : Nat → List (Token carrier) → Token carrier
  family : Nat → List (Token carrier) → Token carrier → Prop

abbrev Index (M : Model) := Token M.carrier
abbrev Value (M : Model) := List (Index M) → Index M × (Index M → Prop)
abbrev Env (M : Model) := List (Value M)

-- A token alone carries no predicate. This is enough for a motive's
-- formal argument when it is used only as an index.
def point {M : Model} (x : Index M) : Value M := fun _ => (x,fun _ => False)
def sort {M : Model} (p : Index M → Prop) : Value M := fun _ => (.other,p)
def empty {M : Model} : Value M := point .other

-- User slots start at three. A nullary nominal sort admits exactly its
-- own tokens. Applied families use the relation supplied by the world.
def global (M : Model) : Nat → Value M
  | 0 => sort (fun v => ∃ z, v = .int z)
  | 1 => empty
  | 2 => fun args => match args with
    | .nat n :: _ => (.int (Int.ofNat n),fun _ => False)
    | _ => empty []
  | i+3 => fun args => (M.index i args,match args with
    | [] => fun x => ∃ y, x = .nominal i y
    | _::_ => M.family i args)

-- Read the index components of a spine in application order. Total
-- defaults keep eval defined outside its intended syntax. The sorted
-- proof justifies each use of an evaluated argument in a dependent type.
def eval (M : Model) (ρ : Env M) : Raw → Value M
  | .var i => ρ[i]?.getD empty
  | .atom i => global M i
  | .nat => sort (fun v => ∃ n, v = .nat n)
  | .num n => point (.nat n)
  | .app f x => fun args => eval M ρ f ((eval M ρ x []).1 :: args)
  | .lam b => fun args => match args with
    | [] => empty []
    | i::is => eval M (point i :: ρ) b is
  | _ => empty

-- Products assert that every admissible input has some output. They
-- ignore the proposed function value and binder quantity. The separate
-- raw derivation and usage trace retain the actual term and its grades.
def Member (M : Model) (ρ : Env M) : Raw → Value M → Prop
  | .universe, _ => True
  | .pi _ a b, _ => ∀ x, Member M ρ a x → ∃ y, Member M (x::ρ) b y
  | a,v => (eval M ρ a []).2 (v []).1

def Plain : Raw → Bool
  | .pi .. | .universe => false
  | _ => true

def Holds (M : Model) (ρ : Env M) (a : Raw) := ∃ v, Member M ρ a v

-- Only user declarations enter this premise. In particular, widening
-- and the uninhabited primitive have fixed interpretations.
def Valid (M : Model) (decls : List Entry) :=
  ∀ (i : Nat) (d : Entry), decls[i]? = some d → Member M [] d.ty (global M (i+3))

structure Good (M : Model) (ρ : Env M) (σ : Eliminators.Signature) : Prop where
  globals : ∀ (η : Env M) (i : Nat) (a : Raw), σ.globals i = some a →
    Member M η a (global M i)
  widen : σ.globals 2 = some widenTy
  length : ρ.length = σ.locals.length
  locals : ∀ (i : Nat) (q : Kernel.Grade) (a : Raw), σ.locals[i]? = some (q,a) →
    Member M (ρ.drop (i+1)) a (eval M ρ (.var i))

theorem member_voidBody (M : Model) (ρ : Env M) (v : Value M) :
    ¬ Member M ρ voidBody v := by
  intro bad
  rw [voidBody,Member] at bad
  obtain ⟨_,no⟩ := bad empty trivial
  exact no

theorem member_void (M : Model) (ρ : Env M) (v : Value M) :
    ¬ Member M ρ voidTy v := by
  intro h
  exact h

theorem member_widen (M : Model) (ρ : Env M) (v : Value M) :
    Member M ρ widenTy v := by
  rw [widenTy,Member]
  intro x hit
  obtain ⟨n,_⟩ := (show ∃ n, (x []).1 = .nat n from hit)
  refine ⟨point (.int (Int.ofNat n)),?_⟩
  change ∃ z, Token.int (carrier := M.carrier) (Int.ofNat n) = .int z
  exact ⟨_,rfl⟩

theorem cast_eval (M : Model) (ρ : Env M) (x : Raw) (n : Nat)
    (hit : (eval M ρ x []).1 = .nat n) :
    (eval M ρ (.app widen x) []).1 = .int (Int.ofNat n) := by
  simp only [eval,hit,widen,global]

theorem member_cast (M : Model) (ρ : Env M) (x : Raw)
    (hit : Member M ρ .nat (eval M ρ x)) :
    Member M ρ intTy (eval M ρ (.app widen x)) := by
  obtain ⟨n,e⟩ := (show ∃ n, (eval M ρ x []).1 = .nat n from hit)
  exact ⟨_,cast_eval M ρ x n e⟩

theorem nominal (M : Model) (ρ : Env M) (i : Nat) (v : Value M) :
    Member M ρ (.atom (i+3)) v ↔ ∃ x, (v []).1 = .nominal i x := Iff.rfl

theorem nominal_disjoint {M : Model} {ρ : Env M} {i j : Nat} {v : Value M}
    (hi : Member M ρ (.atom (i+3)) v) (hj : Member M ρ (.atom (j+3)) v) : i = j := by
  obtain ⟨_,a⟩ := (nominal ..).mp hi
  obtain ⟨_,b⟩ := (nominal ..).mp hj
  cases a.symm.trans b
  rfl

theorem sort_holds (M : Model) (ρ : Env M) (i : Nat) :
    Holds M ρ (.atom (i+3)) ↔ Nonempty (M.carrier i) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨x,_⟩ := (nominal ..).mp h
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨point (.nominal i x),(nominal ..).mpr ⟨x,rfl⟩⟩

theorem family_holds (M : Model) (ρ : Env M) (i : Nat) (x : Raw) :
    Holds M ρ (.app (.atom (i+3)) x) ↔
    ∃ y, M.family i [(eval M ρ x []).1] y := by
  constructor
  · rintro ⟨v,hit⟩
    exact ⟨(v []).1,hit⟩
  · rintro ⟨y,hit⟩
    exact ⟨point y,hit⟩

theorem holds_pi (M : Model) (ρ : Env M) (q : Kernel.Grade) (a b : Raw) :
    Holds M ρ (.pi q a b) ↔ ∀ x, Member M ρ a x → Holds M (x::ρ) b :=
  ⟨fun ⟨_,hit⟩ => hit,fun hit => ⟨empty,hit⟩⟩

theorem no_void (M : Model) (ρ : Env M) :
    ¬ Holds M ρ voidTy := fun ⟨v,h⟩ => member_void M ρ v h

theorem primitive_disjoint (M : Model) (ρ : Env M) (v : Value M) :
    Member M ρ .nat v → ¬ Member M ρ intTy v := by
  intro hn hz
  obtain ⟨_,n⟩ := (show ∃ n, (v []).1 = .nat n from hn)
  obtain ⟨_,z⟩ := (show ∃ z, (v []).1 = .int z from hz)
  cases n.symm.trans z

#print axioms member_voidBody
#print axioms member_void
#print axioms member_widen
#print axioms cast_eval
#print axioms member_cast
#print axioms nominal_disjoint
#print axioms sort_holds
#print axioms family_holds
#print axioms holds_pi
#print axioms no_void
#print axioms primitive_disjoint
end No.LFRelative
