import FoundationSound
import ClassEvaluation

namespace No.Foundation
open EventText (objectKey)
open EventText.Classes (Registration hiddenKey foundationKeys)
open ClassEvaluation (environment)
open Eliminators (Scoped Forward)
open Explicit (Raw)
set_option autoImplicit false

theorem fresh (r : Registration) (op : Op) : hiddenKey r < (foundationKeys r).key op := by
  cases op <;> simp [hiddenKey,foundationKeys,Keys.key,objectKey] <;> omega

theorem installed (r : Registration) :
    Installed (foundationKeys r) (extend (foundationKeys r) (environment r)) := by
  intro op
  cases op <;> simp [extend,foundationKeys,Keys.key,objectKey,decl] <;> grind

private theorem keep (r : Registration) (i : Nat) (b : Raw) (hit : (environment r).body i = some b) :
    (extend (foundationKeys r) (environment r)).body i = some b := by
  have no (op : Op) : i ≠ (foundationKeys r).key op := by
    intro eq
    rw [eq,ClassEvaluation.body_above r (fresh r op)] at hit
    contradiction
  exact (if_neg (no .eq)).trans ((if_neg (no .refl)).trans
    ((if_neg (no .refine)).trans ((if_neg (no .pack)).trans hit)))

-- Installing the library leaves each directed class computation intact.
theorem class_forward {r : Registration} {t u : Raw} (computed : Forward (environment r) t u) :
    Forward (extend (foundationKeys r) (environment r)) t u :=
  ClassEvaluation.forward_extend (keep r) (fun _ _ _ h => h) rfl computed

theorem observable {r : Registration} {a x y : Nat} {f : Raw}
    (closed : Scoped 0 f) (computed : Forward (environment r) (.app f (.atom x)) (.atom y)) :
    Realizes (foundationKeys r) (environment r) (.atom a) (.atom x) (.atom y) f :=
  realizes (installed r) closed computed (class_forward computed)

#print axioms fresh
#print axioms installed
#print axioms class_forward
#print axioms observable
theorem Intro.observable (i : Intro) {r : Registration} {a x y : Nat} {f : Raw}
    (closed : Scoped 0 f) (computed : Forward (environment r) (.app f (.atom x)) (.atom y)) :
    CorrectIntro i (foundationKeys r) (environment r) a x y f :=
  (Foundation.observable (a := a) closed computed).intro i

#print axioms Intro.observable
end No.Foundation
