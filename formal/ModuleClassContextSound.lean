import ModuleClassContext
import ModuleClassClosedSound

/- Recover the actual caller and operand from a plan derivation.
   Permission is attached to one application in the selected syntax,
   independently of the planner's grouping or search order. -/
namespace No.ModuleClassContext
set_option autoImplicit false
open EventText EventText.Classes EventText.ModuleClassAssembly
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads
open Index (Proof)
open ModuleClassClosed.Forcing (Fixes atArg_ok)

-- Count just the explicit operands beyond the two hidden arguments.
set_option autoImplicit true in
inductive Applied (n m k d : Nat) : Nat → Proof → Prop where
  | head : Applied n m k d 0
      (.app .many dom (.atTy b (.base (.atom k)) (.localVar (n+m))) (.localVar (n+d)))
  | more : Applied n m k d i f → Applied n m k d (i+1) (.app q t f x)

def Parent (a : Assembly) (c : Certificate a.probe) (n m given : Nat) (f : Proof) : Prop :=
  ∃ k d i, Call a c m k d ∧ Applied n m k d i f ∧ given = i+2

def Child (a : Assembly) (c : Certificate a.probe) (n m extra k : Nat) (x : Proof) : Prop :=
  ∃ d, Specialization a c m k d ∧ Applied n m k d extra x ∧
    2 ≤ k ∧ ¬Visible a c.registration.header.atoms k

def Declared {p : Probe} (c : Certificate p) (m given j extra k : Nat) : Prop :=
  ∃ parent child left right,
    c.registration.header.objects[m]? = some (parent,left) ∧
    c.registration.header.objects[j]? = some (child,right) ∧
    Fixes left right given extra k 1

theorem permitted_sound {p : Probe} {c : Certificate p} {m given j extra k : Nat}
    (ok : permitted c (.privateCall j extra k) (some (m,given))) :
    Declared c m given j extra k := by
  rw [permitted] at ok
  split at ok <;> try contradiction
  rename_i parent left child right head arg
  exact ⟨parent,child,left,right,head,arg,atArg_ok ok⟩

def Forced (a : Assembly) (c : Certificate a.probe) (n : Nat) (f x : Proof) : Prop :=
  ∃ m given j extra k, Parent a c n m given f ∧ Child a c n j extra k x ∧
    Declared c m given j extra k

-- The marked input of a forced application is the only way into
-- private mode. The mark follows its function spine, never an operand.
set_option autoImplicit true in
inductive Authorized (a : Assembly) (c : Certificate a.probe) : Nat → Bool → Proof → Prop where
  | ordinary : Legal a c n on e → Authorized a c n false e
  | hidden : Specialization a c m k d → 2 ≤ k → ¬Visible a c.registration.header.atoms k →
      Authorized a c n true
        (.app .many dom (.atTy b (.base (.atom k)) (.localVar (n+m))) (.localVar (n+d)))
  | app : Authorized a c n mark f → Authorized a c n false x →
      Authorized a c n mark (.app q t f x)
  | forced : Forced a c n f x → Authorized a c n false f → Authorized a c n true x →
      Authorized a c n false (.app q t f x)
  | pair : Authorized a c n false x → Authorized a c n false y →
      Authorized a c n false (.pair x y)
  | lam : Authorized a c (n+1) false x → Authorized a c n false (.lam q x)

def OriginOf (a : Assembly) (c : Certificate a.probe) (n : Nat) (e : Proof) : Phase → Prop
  | .prefixOf .plain | .ready none => Authorized a c n false e
  | .prefixOf (.visible m given) => Authorized a c n false e ∧ Parent a c n m given e
  | .prefixOf (.privateCall j extra k) => Authorized a c n true e ∧ Child a c n j extra k e
  | .ready (some (m,given)) => Authorized a c n false e ∨
      (Authorized a c n true e ∧ ∃ j extra k, Child a c n j extra k e ∧ Declared c m given j extra k)

variable {a : Assembly} {c : Certificate a.probe} {p : Phase} {n : Nat} {on : Bool} {e : Proof}

private theorem ready {r : Request} (h : Authorized a c n false e) : OriginOf a c n e (.ready r) := by
  cases r with
  | none => exact h
  | some pair => exact Or.inl h

theorem Valid.origin (h : Valid a c p n on e) : OriginOf a c n e p := by
  induction h with
  | leaf leaf =>
    cases leaf with
    | plain ok => exact Authorized.ordinary ok
    | visible ok => exact ⟨.ordinary (.call ok),_,_,0,ok,.head,rfl⟩
    | privateCall ok size absent =>
      exact ⟨.hidden ok size absent,_,ok,.head,size,absent⟩
  | @app o n i f j x q t _ _ l r =>
    cases o with
    | plain => exact Authorized.app l r
    | privateCall m extra k =>
      obtain ⟨head,d,call,applied,size,absent⟩ := l
      exact ⟨.app head r,d,call,.more applied,size,absent⟩
    | visible m given =>
      obtain ⟨head,k,d,i,call,applied,rfl⟩ := l
      refine ⟨?_,k,d,i+1,call,.more applied,rfl⟩
      rcases r with arg | ⟨marked,child,extra,key,origin,forces⟩
      · exact .app head arg
      exact .forced ⟨m,i+2,child,extra,key,⟨k,d,i,call,applied,rfl⟩,origin,forces⟩ head marked
  | pair _ _ x y => exact ready (.pair x y)
  | lam _ x => exact ready (.lam x)
  | @finish o n on e r _ ok ih =>
    cases o with
    | plain => exact ready ih
    | visible => exact ready ih.1
    | privateCall j extra k =>
      cases r with
      | none => contradiction
      | some pair =>
        obtain ⟨m,given⟩ := pair
        exact Or.inr ⟨ih.1,j,extra,k,ih.2,permitted_sound ok⟩

theorem Valid.authorized (h : Valid a c (.ready none) n on e) : Authorized a c n false e :=
  h.origin

#print axioms permitted_sound
#print axioms Valid.origin
#print axioms Valid.authorized
end No.ModuleClassContext
