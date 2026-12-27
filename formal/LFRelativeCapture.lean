import LFRelativeJoin

/- A logical slot keeps its first domain and operand. Repeated reads
   must join both with that same pair in the completed signature.
   Slots hold references to existing terms and add no declarations. -/
namespace No.LFRelative.Sequence.Capture
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature)
open EventText (Join)

abbrev Bank := Array (Option (Raw × Raw))

def Extends (b c : Bank) := ∀ (i : Nat) p, b[i]? = some (some p) → c[i]? = some (some p)

def Fits (σ : Signature) (b : Bank) (i : Nat) (a x : Raw) :=
  ∃ dom value, b[i]? = some (some (dom,value)) ∧ Join σ.env dom a ∧ Join σ.env value x

variable {σ : Signature} {b c d : Bank} {i : Nat} {a x : Raw}

theorem Extends.refl (b : Bank) : Extends b b := fun _ _ hit => hit

theorem Extends.trans (first : Extends b c) (later : Extends c d) : Extends b d :=
  fun j p hit => later j p (first j p hit)

theorem Fits.extend (ok : Fits σ b i a x) (more : Extends b c) : Fits σ c i a x := by
  obtain ⟨dom,value,hit,ty,eq⟩ := ok
  exact ⟨dom,value,more _ _ hit,ty,eq⟩

-- Spend one unit for the indexed operation, including a fresh slot.
-- Both conversions use the same remaining allowance in sequence.
def add (σ : Signature) (once : σ.fuel = 1) (b : Bank) (i : Nat) (a x : Raw) (fuel : Nat) :
    Option {z : Bank × Nat // z.2 ≤ fuel ∧ Extends b z.1 ∧ Fits σ z.1 i a x} := do
  let n+1 := fuel | failure
  match hit : b[i]? with
  | none => failure
  | some none =>
    have inside := (Array.getElem?_eq_some_iff.mp hit).choose
    return ⟨(b.set i (some (a,x)) inside,n),Nat.le_succ _,by
      intro j p read
      have ne : i ≠ j := by rintro rfl; rw [hit] at read; cases read
      exact (Array.getElem?_set_ne inside ne).trans read,
      a,x,Array.getElem?_set_self inside,⟨_,.refl,.refl⟩,⟨_,.refl,.refl⟩⟩
  | some (some (dom,value)) =>
    let ⟨m,le,ty⟩ ← Conversion.meet σ once 256 dom a n
    let ⟨left,paid,eq⟩ ← Conversion.meet σ once 256 value x m
    return ⟨(b,left),Nat.le_trans paid (Nat.le_trans le (Nat.le_succ _)),
      Extends.refl _,dom,value,hit,ty,eq⟩

variable {once : σ.fuel = 1} {fuel : Nat}
  {out : {z : Bank × Nat // z.2 ≤ fuel ∧ Extends b z.1 ∧ Fits σ z.1 i a x}}

-- The first occurrence stores both exact terms together. Later
-- occurrences preserve that pair, regardless of which reduct matched.
theorem first (fresh : b[i]? = some none)
    (hit : add σ once b i a x fuel = some out) :
    out.val.1[i]? = some (some (a,x)) ∧ out.val.2 + 1 = fuel := by
  cases fuel with
  | zero => contradiction
  | succ n =>
    unfold add at hit
    dsimp only at hit
    split at hit <;> simp_all
    subst out
    simp

theorem repeated {dom value : Raw} (prev : b[i]? = some (some (dom,value)))
    (hit : add σ once b i a x fuel = some out) :
    out.val.1 = b ∧ ∃ n m k, fuel = n+1 ∧
      Conversion.meet σ once 256 dom a n = some m ∧
      Conversion.meet σ once 256 value x m.val = some k ∧ out.val.2 = k.val := by
  cases fuel with
  | zero => contradiction
  | succ n =>
    unfold add at hit
    dsimp only at hit
    split at hit
    · contradiction
    · rename_i missing
      cases Option.some.inj (missing.symm.trans prev)
    rename_i dom' value' read
    cases Option.some.inj (read.symm.trans prev)
    obtain ⟨⟨m,a₁,a₂⟩,ty,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨k,b₁,b₂⟩,eq,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    exact ⟨rfl,n,⟨m,a₁,a₂⟩,⟨k,b₁,b₂⟩,rfl,ty,eq,rfl⟩

#print axioms first
#print axioms repeated

#print axioms Extends.trans
#print axioms Fits.extend
#print axioms add
end No.LFRelative.Sequence.Capture
