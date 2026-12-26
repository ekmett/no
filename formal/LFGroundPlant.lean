import LFGroundSizing
import LFGroundForest

/- Size once from the public declarations. Only the chosen height
   proceeds to expansion and independent validation. -/
namespace No.LFRelative.Ground.Open
set_option autoImplicit false

def plant (p : Spec) (rs : List Rule) (level : Heights) (frameSize : Nat) : Option Table := do
  let h ← horizon p rs level frameSize
  guard (h ≤ bound rs p.locals.length)
  forestAt rs level (key .one p.goal) h p.locals.length

#print axioms plant
end No.LFRelative.Ground.Open
