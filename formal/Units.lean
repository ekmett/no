import Lexical

/- The four linear units as ordinary object types. These unfolded
   certificates use the same result parameter as src/core/units.no. -/
namespace No.Units
open No.Core No.Core.Ty No.Levels

abbrev top := neg void
abbrev one := allTy (arr (atom 0) (atom 0))
abbrev bot := neg one

theorem duals : Conv (neg top) void ∧ Conv (neg bot) one :=
  ⟨.invol,.invol⟩

def unit : Evidence := .introTy (.lam (.var 0))

theorem unit_ok : accepts one unit = true := by decide

-- The sole type variable in the body of void is the bound result.
def eliminate (r : Ty) (v : Evidence) : Evidence := .elimTy (atom 0) r v

theorem absurd_ok :
    accepts (allTy (arr void (atom 0)))
      (.introTy (.lam (eliminate (atom 0) (.var 0)))) = true := by decide

theorem contradict_ok :
    accepts (allTy (allTy (arr (atom 1) (arr (neg (atom 1)) (atom 0)))))
      (.introTy (.introTy (.lam (.lam
        (eliminate (atom 0) (.cut (atom 1) (.var 1) (.var 0))))))) = true := by decide

-- Package the environment at the hidden type not A. The payload
-- is used exactly once as evidence of not (not A).
theorem toTop_ok :
    accepts (allTy (arr (atom 0) top))
      (.introTy (.lam (.hide (neg (atom 0)) (.convert (atom 0) (.var 0))))) = true := by decide

theorem runBot_ok :
    accepts (allTy (arr bot (arr top (atom 0))))
      (.introTy (.lam (.lam (eliminate (atom 0)
        (.cut void (.cut one unit (.var 1)) (.var 0)))))) = true := by decide

theorem no_bot (t : Term) : ¬ Has [] t bot := by
  intro h
  exact no_closed_void _ (.cut (derives unit_ok) h)

#print axioms duals
#print axioms unit_ok
#print axioms absurd_ok
#print axioms contradict_ok
#print axioms toTop_ok
#print axioms runBot_ok
#print axioms no_bot
end No.Units
