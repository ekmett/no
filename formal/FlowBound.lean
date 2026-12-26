import HonestWidths

/- Separate the public widths true of a satisfying assignment from
   the exponents available when replaying arbitrary retained inputs. -/
namespace No.FlowBound
set_option autoImplicit false

def honest (p : Record.Plan) (i : Nat) := (WidthFlow.read (HonestWidths.facts p) i).bits
def free (p : Record.Plan) (j : Nat) := p.slots[j]? = some none

def simple : Gate → Prop
  | .add .. | .eq .. => True
  | _ => False

def Simple (gs : List Gate) := ∀ g ∈ gs, simple g

def Span (f : Nat → Nat) (lo hi b : Nat) := ∀ j, lo ≤ j → j < hi → f j ≤ b

structure Closed (gs : List Gate) (h : Nat → Nat) (free : Nat → Prop) : Prop where
  eqL : ∀ x y, Gate.eq x y ∈ gs → free x → h x ≤ h y
  eqR : ∀ x y, Gate.eq x y ∈ gs → free y → h y ≤ h x
  addL : ∀ x y z, Gate.add x y z ∈ gs → free x → h x ≤ h z
  addR : ∀ x y z, Gate.add x y z ∈ gs → free y → h y ≤ h z
  add : ∀ x y z, Gate.add x y z ∈ gs → free z → h z ≤ max (h x) (h y) + 1
  zero : ∀ x, Gate.add x x x ∈ gs → free x → h x = 0

def Origin (gs : List Gate) (h r : Nat → Nat) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → r j ≤ h j+7 ∨
    ∃ x y, Gate.add x y j ∈ gs ∧ x ≠ j ∧ y ≠ j ∧ r j ≤ max (r x) (r y)+1

def Driven (gs : List Gate) (r : Nat → Nat) (b : Nat) : Prop :=
  ∀ x y z, Gate.add x y z ∈ gs → x ≠ z → y ≠ z → max (r x) (r y)+1 ≤ b

theorem Closed.mono {gs gs' : List Gate} {h : Nat → Nat} {f : Nat → Prop}
    (ok : Closed gs h f) (sub : gs' ⊆ gs) : Closed gs' h f :=
  ⟨fun x y g => ok.eqL x y (sub g),fun x y g => ok.eqR x y (sub g),
    fun x y z g => ok.addL x y z (sub g),fun x y z g => ok.addR x y z (sub g),
    fun x y z g => ok.add x y z (sub g),fun x g => ok.zero x (sub g)⟩

theorem replay_span {gs : List Gate} {h r : Nat → Nat} {size bits depth : Nat}
    (seed : Span h 0 size bits) (origin : Origin gs h r 0 size)
    (driven : Driven gs r (bits+7+depth)) :
    Span r 0 size (bits+7+depth) := by
  intro i lo hi
  have start := seed i lo hi
  rcases origin i lo hi with bound | ⟨x,y,g,xne,yne,bound⟩
  · omega
  · exact Nat.le_trans bound (driven x y i g xne yne)

#print axioms replay_span
#print axioms Closed.mono
end No.FlowBound
