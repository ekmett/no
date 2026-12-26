import LFGroundPlant
import LFGroundForestSound

namespace No.LFRelative.Ground.Open
set_option autoImplicit false
variable {p : Spec} {rs : List Rule} {level : Heights} {frameSize : Nat} {ss : Table}

theorem planted (ok : plant p rs level frameSize = some ss) :
    horizon p rs level frameSize = some (height ss) ∧
    height ss ≤ bound rs p.locals.length ∧
    forestAt rs level (key .one p.goal) (height ss) p.locals.length = some ss := by
  simp [plant,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨h,chosen,valid,ready⟩ := ok
  rw [forestAt_height ready]
  exact ⟨chosen,valid,ready⟩

theorem plant_ok (ok : plant p rs level frameSize = some ss) :
    Good rs level (key .one p.goal) ss :=
  forestAt_ok (planted ok).2.2

theorem plant_range (ok : plant p rs level frameSize = some ss) :
    0 < level (key .one p.goal) ∧ level (key .one p.goal) ≤ height ss ∧
      p.locals.length + height ss ≤ 256 :=
  forestAt_range (planted ok).2.2

#print axioms plant_range
#print axioms planted
#print axioms plant_ok
end No.LFRelative.Ground.Open
