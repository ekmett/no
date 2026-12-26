import LFRelativeSignature

/- The final result may force an earlier argument. Look through the
   remaining products, then compare application spines from the outside
   in. A local head may reduce after substitution, so it gives no hint. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (aliases instantiate telescope)

-- Failure means the heads or arities did not establish rigidity.
-- A matching user head alone has not identified an operand yet.
private def scan (d : Nat) : Raw → Raw → Option (Option Raw)
  | .atom (i+3),.atom (j+3) => if i = j then some none else none
  | .app f a,.app g b => do
    let other ← scan d f g
    return if a = .var d then some b else other
  | _,_ => none

def forced (body goal : Raw) : Option Raw :=
  let (tail,result) := telescope body
  (scan tail.length result goal).join

private theorem rigid {d : Nat} {result goal x : Raw} {hint : Option Raw}
    (hit : scan d result goal = some hint) {args : List Raw} (slot : args[d]? = some x) :
    let actual := aliases primitive 1 (instantiate args 0 result)
    (∀ z, actual ≠ .lam z) ∧
      (actual = goal → ∀ y, hint = some y → aliases primitive 1 x = y) := by
  induction result, goal using scan.induct generalizing hint with
  | case1 j =>
    simp [scan] at hit
    subst hint
    exact ⟨fun z => by change Raw.atom (j+3) ≠ .lam z; simp, by simp⟩
  | case2 i j ne => simp [scan,ne] at hit
  | case3 f a g b ih =>
    rw [scan] at hit
    obtain ⟨other,found,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    obtain ⟨notLam,earlier⟩ := ih found
    have stable : ∀ t, Eliminators.contract (aliases primitive 1 (instantiate args 0 f)) t =
        .app (aliases primitive 1 (instantiate args 0 f)) t := by
      exact fun t => Eliminators.contract.eq_2 _ t notLam
    simp only [instantiate,aliases,stable,Raw.app.injEq]
    refine ⟨by simp,?_⟩
    rintro ⟨fn,arg⟩ y chosen
    split at chosen
    · rename_i same
      subst a
      cases chosen
      simpa [instantiate,Eliminators.read,slot] using arg
    · exact earlier fn y chosen
  | case4 t u first second => rw [scan.eq_3 _ _ _ first second] at hit; contradiction

theorem forced_eq {body goal x t : Raw} {post pre : List Raw}
    (selected : forced body goal = some t) (size : post.length = (telescope body).1.length)
    (same : aliases primitive 1 (instantiate (post ++ x :: pre) 0 (telescope body).2) = goal) :
    aliases primitive 1 x = t := by
  have found : scan post.length (telescope body).2 goal = some (some t) := by
    rw [size]
    exact Option.join_eq_some_iff.mp selected
  have slot : (post ++ x :: pre)[post.length]? = some x := by simp
  exact (rigid found slot).2 same t rfl
-- The first argument occurs in a nonfinal position, under another
-- binder. A different family or a reducible head supplies no hint.
#guard
  let atIndex := fun a => Raw.app (.app (.atom 4) a) (.atom 5)
  let body := Raw.pi .one intTy (atIndex (.var 1))
  decide (forced body (atIndex (.var 3)) = some (.var 3)) &&
    decide (forced body (atIndex voidBody) = some (aliases primitive 1 voidTy)) &&
    (forced body (.app (.app (.atom 7) (.var 3)) (.atom 5))).isNone &&
    (forced body (.app (.atom 4) (.var 3))).isNone &&
    (forced (.app (.var 1) (.var 0)) (atIndex (.var 3))).isNone

#print axioms forced_eq
end No.LFRelative
