import LFRelativeSequence

/- Numeric proposals for a declaration slot can use direct ground
   comparisons on that slot. The map contains no term or proof from
   a selected assignment. Missing upper bounds never supply a range. -/
namespace No.LFSequencePlan.Numerals
set_option autoImplicit false
open LFRelative.Sequence (Query)

structure Window where
  lower : Nat := 0
  upper : Option Nat := none

abbrev Windows := Std.HashMap Nat Window

def Window.accepts (w : Window) (n : Nat) : Bool :=
  decide (w.lower ≤ n) && w.upper.any fun h => decide (n < h)

def admitted (ws : Windows) (slot n : Nat) : Bool :=
  (ws[slot]?.getD {}).accepts n

def insert (ws : Windows) (q : Query) : Windows :=
  match q.arity,q.goal with
  | 0,.app (.app .lt (.atom (i+3))) (.num h) =>
    let w := ws[i]?.getD {}
    if h < 2^256 then ws.insert i {w with upper := some (min h (w.upper.getD h))} else ws
  | 0,.app (.app .lt (.num l)) (.atom (i+3)) =>
    let w := ws[i]?.getD {}
    if l < 2^256 then ws.insert i {w with lower := max w.lower (l+1)} else ws
  | _,_ => ws

def windows (qs : List Query) : Windows := qs.foldl insert {}

#print axioms windows
end No.LFSequencePlan.Numerals
