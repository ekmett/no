import ComponentTraversal

/- A comparison can keep its truth even under a formally weaker bound.
   Pull back precisely the peer values on which it could change. Bounds
   and links are justified for this component and this separator key. -/
namespace No.Separator.ComparisonWindow
open Record AffineView

inductive Window where
  | points (a b : Int)
  | span (d : Domain)

def Window.contains : Window → Int → Prop
  | .points a b => fun z => z = a ∨ z = b
  | .span d => d.allows

def Window.pull (f : View) : Window → Window
  | .points a b => .points (f.inverse.eval a) (f.inverse.eval b)
  | .span d => .span (d.pull f)

theorem Window.transport (w : Window) (f : View) (z : Int) :
    (w.pull f).contains z ↔ w.contains (f.eval z) := by
  cases w with
  | span d => exact d.transport f z
  | points a b =>
    simp only [pull,contains]
    rw [eq_comm (a:=z),eq_comm (a:=z),f.inv_eq,f.inv_eq,eq_comm (a:=a),eq_comm (a:=b)]

inductive Test where
  | lt | le | eq | ne

def Test.gate (x y : Nat) : Test → Gate
  | .lt => .lt x y
  | .le => .le x y
  | .eq => .eq x y
  | .ne => .ne x y

def Test.holds (x y : Nat) : Test → Prop
  | .lt => x < y
  | .le => x ≤ y
  | .eq => x = y
  | .ne => x ≠ y

theorem Test.atGate (t : Test) (x y : Nat) (v : Values) :
    (t.gate x y).holds v ↔ t.holds (v x) (v y) := by cases t <;> rfl

def Test.window (onLeft : Bool) (a b : Int) : Test → Window
  | .eq | .ne => .points a b
  | .lt => if onLeft then .span ⟨some (min a b + 1),some (max a b),[]⟩
            else .span ⟨some (min a b),some (max a b - 1),[]⟩
  | .le => if onLeft then .span ⟨some (min a b),some (max a b - 1),[]⟩
            else .span ⟨some (min a b + 1),some (max a b),[]⟩

def Test.check (t : Test) (onLeft : Bool) (a z : Nat) :=
  if onLeft then t.holds a z else t.holds z a

-- The side of the changed pin determines which endpoint is included.
theorem Test.window_iff (t : Test) (side : Bool) {a b : Nat} (changed : a ≠ b) (z : Nat) :
    ¬(t.window side a b).contains z ↔ (t.check side a z ↔ t.check side b z) := by
  cases t <;> cases side <;>
    simp [check,holds,window,Window.contains,Domain.allows] <;> omega

variable {p : Plan} {gs : List Gate} {before after : Pins} {old : Values}

def Avoids (p : Plan) (gs : List Gate) (pins : Pins) (i : Nat) (w : Window) :=
  Conditional p gs pins i (fun z => ¬w.contains z)

theorem Avoids.bounds {i w} {domain : Domain}
    (support : Conditional p gs after i (fun z => domain.allows z))
    (disjoint : ∀ z, domain.allows z → ¬w.contains z) :
    Avoids p gs after i w :=
  support.weaken (fun x ok => disjoint x ok)

-- One endpoint may already be excluded at this wire while the other
-- still needs to be ruled out through a link. An interval can similarly
-- be clipped to its intersection with the local bounds.
theorem Avoids.refine {i w smaller} {a : Nat → Prop}
    (support : Conditional p gs after i a)
    (keep : ∀ x, a x → w.contains x → smaller.contains x)
    (excluded : Avoids p gs after i smaller) : Avoids p gs after i w :=
  fun v fit valid bound h => excluded v fit valid bound
    (keep _ (support v fit valid bound) h)

-- Either orientation of the actual signed equation is available.
-- An equality is the identity view, a fixed sum a reflection.
theorem Avoids.link {i w g eq get} (rev : Bool)
    (known : ∀ k n, get k = some n → Conditional p gs after k (· = n))
    (actual : g ∈ gs) (edge : Local.link get g = some eq)
    (target : i = (eq.orient rev).x)
    (excluded : Avoids p gs after (eq.orient rev).y (w.pull (eq.orient rev).view)) :
    Avoids p gs after i w := by
  subst i
  intro v fit ok pinned hit
  have holds := Local.link_ok (fun k n h => known k n h v fit ok pinned) (ok g actual) edge
  have directed := (eq.orient_iff rev _).mpr holds
  apply excluded v fit ok pinned
  rw [Window.transport]
  exact (show (v (eq.orient rev).x : Int) =
    (eq.orient rev).view.eval (v (eq.orient rev).y) from directed) ▸ hit

theorem Avoids.unit {x y z w}
    (gate : Gate.mul x y z ∈ gs ∨ Gate.mul y x z ∈ gs)
    (one : Conditional p gs after y (· = 1)) (input : Avoids p gs after x w) :
    Avoids p gs after z w := by
  intro v fit ok pins
  have xy : v x = v z := by
    rcases gate with mem|mem <;> simpa [Gate.holds,one v fit ok pins] using ok _ mem
  rw [← xy]
  exact input v fit ok pins

-- Evidence from unchanged pins works on either side of the edit. In
-- particular a comparison that passes on an old row needs no rescan
-- once its disagreement window has been excluded.
theorem Test.agrees (t : Test) {i a b : Nat} (side : Bool) (changed : a ≠ b)
    {fixed pins} (held : fixed ⊆ pins)
    (excluded : Avoids p gs fixed i (t.window side a b))
    {v} (fit : Fits p v) (ok : Accept gs v) (bound : Pinned pins v) :
    t.check side a (v i) ↔ t.check side b (v i) :=
  (t.window_iff side changed (v i)).mp (excluded v fit ok (fun q h => bound q (held h)))

-- Two pinned ports can be moved jointly, including repeated addresses.
theorem Test.both (t : Test) {i j a b}
    (x : i ∈ before.map Prod.fst) (y : j ∈ before.map Prod.fst)
    (lhs : Conditional p gs after i (· = a)) (rhs : Conditional p gs after j (· = b))
    (safe : t.holds a b → t.holds (old i) (old j)) :
    GateReview p gs before after old (t.gate i j) := by
  refine .compare (by cases t <;> rfl) lhs rhs ?_
  intro v left right now
  rw [t.atGate,left,right] at now
  simpa [t.atGate,revise,x,y] using safe now

theorem Test.single (t : Test) {i j b} (side : Bool)
    (pin : i ∈ before.map Prod.fst) (free : j ∉ before.map Prod.fst)
    (bound : Conditional p gs after i (· = b)) (changed : old i ≠ b)
    (stable : Avoids p gs after j (t.window side (old i) b)) :
    GateReview p gs before after old (if side then t.gate i j else t.gate j i) := by
  cases side
  · refine .compare (by cases t <;> rfl) stable bound ?_
    intro v away fixed now
    have iff := (t.window_iff false changed (v j)).mp away
    rw [if_neg (by decide),t.atGate,fixed] at now
    simpa [t.atGate,revise,pin,free] using iff.mpr now
  · refine .compare (by cases t <;> rfl) bound stable ?_
    intro v fixed away now
    have iff := (t.window_iff true changed (v j)).mp away
    rw [if_pos rfl,t.atGate,fixed] at now
    simpa [t.atGate,revise,pin,free] using iff.mpr now

#print axioms Test.window_iff
#print axioms Window.transport
#print axioms Avoids.link
#print axioms Avoids.unit
#print axioms Test.agrees
#print axioms Test.both
#print axioms Test.single
end No.Separator.ComparisonWindow
