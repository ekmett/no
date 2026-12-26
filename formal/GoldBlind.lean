import NativeWorld

/- One branch of the joint oracle experiment. The used list includes
   both engines and all earlier observations, including failed draws.
   An exposure reserves the whole stream, even for a short prefix. -/
namespace No.GoldBlind
open Encoding NativeJoint NativeRaw FreshDraw
open NativeFri (Suite)

def Known (a b : Suite) (used : Support) :=
  ∀ g m, (g,m) ∈ used → ∀ n, stream a g m n = stream b g m n

def Scoped {Ω : Type} (hashes : Ω → Suite) (pool s : List Ω) (used : Support) :=
  ∀ g m, (g,m) ∉ used → Blind hashes pool s g m 0

namespace Scoped
variable {Ω A : Type} {hashes : Ω → Suite} {pool s : List Ω} {used next : Support}

theorem start (hashes : Ω → Suite) (pool : List Ω) : Scoped hashes pool pool [] :=
  fun g m _ => NativeRaw.start hashes pool g m

theorem weaken (h : Scoped hashes pool s used) (sub : used ⊆ next) :
    Scoped hashes pool s next :=
  fun g m unseen => h g m (fun old => unseen (sub old))

-- Here next includes newly disclosed streams. No test may inspect
-- another coordinate of the tape on the way to this branch.
theorem filter (h : Scoped hashes pool s used) (sub : used ⊆ next)
    (test : Ω → Bool) (stable : ∀ x y, Known (hashes x) (hashes y) next → test x = test y) :
    Scoped hashes pool (s.filter test) next := by
  intro g m unseen
  apply (h.weaken sub g m unseen).filter (Nat.le_refl _)
  intro x y same
  apply stable
  intro a b mem n
  exact same a b n (.inl (fun eq => unseen (eq ▸ mem)))

theorem branch (h : Scoped hashes pool s used) (sub : used ⊆ next)
    (read : Ω → A) (stable : ∀ x y, Known (hashes x) (hashes y) next → read x = read y)
    (v : A) : Scoped hashes pool (part s read v) next := by
  unfold part
  apply h.filter sub
  intro x y same
  apply Bool.eq_iff_iff.mpr
  simp [stable x y same]

theorem blind (h : Scoped hashes pool s used) {g : Engine} {m : Bytes}
    (new : (g,m) ∉ used) (j : Nat) : Blind hashes pool s g m j := by
  obtain ⟨test,eq,stable⟩ := h g m new
  refine ⟨test,eq,fun x y same => stable x y ?_⟩
  intro a b n known
  exact same a b n (known.imp_right fun bound => by omega)

section
open NativeWorld
variable {support : Support} {horizon n j : Nat} {g : Engine} {m : Bytes} {t : List Tape}
    (h : Scoped NativeWorld.hashes (NativeWorld.pool support horizon) t used)
    (allowed : (g,m) ∈ support) (new : (g,m) ∉ used)

include h allowed new in
theorem block (inside : j < max horizon 64) :
    Fresh t (fun ω => chunk (NativeWorld.hashes ω) g m j) (2^256) :=
  NativeWorld.independent allowed inside (h.blind new j)

include h allowed new in
theorem uniform (room : n ≤ horizon*32) :
    Fresh t (fun ω => stream (NativeWorld.hashes ω) g m n) (256^n) :=
  NativeWorld.uniform allowed room (h g m new)

include h in
theorem digest (ok : (.blake,m) ∈ support) (unused : (.blake,m) ∉ used) :
    Fresh t (NativeJoint.digest xof m) (2^256) :=
  (laws support horizon).digest ok (h _ _ unused)
end
end Scoped

#print axioms Scoped.branch
#print axioms Scoped.block
#print axioms Scoped.uniform
#print axioms Scoped.digest
end No.GoldBlind
