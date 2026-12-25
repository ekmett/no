import Std

/- Exact signed views in the solver. An edge labelled f from a variable
   to a parent means variable = f(parent). We model a forest by the
   results of find, independently of array layout or compression. -/
namespace No.AffineView

structure View where
  reflected : Bool
  offset : Int

def View.eval (f : View) (r : Int) : Int :=
  if f.reflected then f.offset - r else r + f.offset

def View.inverse (f : View) : View :=
  ⟨f.reflected, if f.reflected then f.offset else -f.offset⟩

def View.comp (f g : View) : View :=
  ⟨f.reflected != g.reflected, f.eval g.offset⟩

@[simp] theorem View.comp_eval (f g : View) (r : Int) :
    (f.comp g).eval r = f.eval (g.eval r) := by
  cases hf : f.reflected <;> cases hg : g.reflected <;> simp [comp,eval,hf,hg] <;> omega

@[simp] theorem View.cancel (f : View) (r : Int) : f.inverse.eval (f.eval r) = r := by
  cases h : f.reflected <;> simp [inverse,eval,h] <;> omega

@[simp] theorem View.undo (f : View) (r : Int) : f.eval (f.inverse.eval r) = r := by
  cases h : f.reflected <;> simp [inverse,eval,h] <;> omega

theorem View.inv_eq (f : View) (x y : Int) : f.inverse.eval x = y ↔ x = f.eval y :=
  ⟨fun h => by rw [← h, undo], fun h => by rw [h, cancel]⟩

-- When d takes the old root to the new one, observers use its inverse.
def relocate (d : View) (read : Int → α) : Int → α := read ∘ d.inverse.eval

theorem observe (d : View) (read : Int → α) (old : Int) :
    relocate d read (d.eval old) = read old := by simp [relocate]

theorem relocate_comp (f g : View) (read : Int → α) :
    relocate (f.comp g) read = relocate f (relocate g read) := by
  funext x
  have eq : (f.comp g).inverse.eval x = g.inverse.eval (f.inverse.eval x) := by
    rw [View.inv_eq]
    simp
  simp [relocate,eq]

-- A missing endpoint is unbounded. In particular, a natural's lower
-- bound is the explicit constraint 0 ≤ x, including after translation.
structure Domain where
  low : Option Int
  high : Option Int
  excluded : List Int

def Domain.allows (d : Domain) (x : Int) :=
  (∀ l ∈ d.low, l ≤ x) ∧ (∀ h ∈ d.high, x ≤ h) ∧ x ∉ d.excluded

def Domain.pull (d : Domain) (f : View) : Domain :=
  let move := f.inverse.eval
  ⟨(if f.reflected then d.high else d.low).map move,
   (if f.reflected then d.low else d.high).map move, d.excluded.map move⟩

theorem Domain.transport (d : Domain) (f : View) (r : Int) :
    (d.pull f).allows r ↔ d.allows (f.eval r) := by
  have holes : r ∈ d.excluded.map f.inverse.eval ↔ f.eval r ∈ d.excluded := by
    simp [List.mem_map, View.inv_eq]
  simp only [allows,pull,holes]
  cases d with
  | mk low high excluded =>
    cases reflected : f.reflected <;> cases low <;> cases high <;>
      simp [View.inverse,View.eval,reflected] <;> grind

-- The induced equation at two roots. Either orientation of the union
-- has the same meaning. At one root this becomes a fixed-point test.
def edge (x h y : View) := (x.inverse.comp h).comp y

theorem connect (x h y : View) (a b : Int) :
    x.eval a = h.eval (y.eval b) ↔ a = (edge x h y).eval b := by
  rw [edge, View.comp_eval, View.comp_eval, eq_comm (a := a), View.inv_eq, eq_comm (a := x.eval a)]

theorem flip_edge (d : View) (a b : Int) :
    a = d.eval b ↔ b = d.inverse.eval a := by rw [eq_comm (a := b), View.inv_eq]

def View.fixed (d : View) (r : Int) :=
  if d.reflected then d.offset % 2 = 0 ∧ r = d.offset / 2 else d.offset = 0

theorem View.fixed_iff (d : View) (r : Int) : d.fixed r ↔ r = d.eval r := by
  unfold fixed eval
  split <;> omega

abbrev Assignment := Nat → Int

structure Equation where
  x : Nat
  y : Nat
  view : View

def Equation.holds (e : Equation) (a : Assignment) :=
  a e.x = e.view.eval (a e.y)

def Equation.orient (e : Equation) (reverse : Bool) :=
  if reverse then Equation.mk e.y e.x e.view.inverse else e

theorem Equation.orient_iff (e : Equation) (reverse : Bool) (a : Assignment) :
    (e.orient reverse).holds a ↔ e.holds a := by
  cases reverse
  · rfl
  · exact (flip_edge ..).symm

-- An assignment of representatives determines all original coordinates.
-- Cycle constraints that fixed a root must follow it through later merges.
structure Forest where
  root : Nat → Nat
  view : Nat → View
  cycles : Assignment → Prop

def Forest.lift (f : Forest) (r : Assignment) : Assignment :=
  fun i => (f.view i).eval (r (f.root i))

-- The coordinates outside the representatives play no part in the
-- reconstructed assignment. Each surviving coordinate is recoverable.
theorem Forest.same_roots (f : Forest) (r s : Assignment) :
    f.lift r = f.lift s ↔ ∀ i, r (f.root i) = s (f.root i) := by
  constructor
  · intro h i
    have eq := congrArg (f.view i).inverse.eval (congrFun h i)
    simpa only [lift, View.cancel] using eq
  · intro h
    funext i
    exact congrArg (f.view i).eval (h i)

def Forest.edgeAt (f : Forest) (e : Equation) : Equation :=
  ⟨f.root e.x, f.root e.y, edge (f.view e.x) e.view (f.view e.y)⟩

theorem Forest.edge_iff (f : Forest) (e : Equation) (r : Assignment) :
    (f.edgeAt e).holds r ↔ e.holds (f.lift r) :=
  (connect ..).symm

-- Extend to the old roots by reinstating the eliminated coordinate.
def Equation.extend (e : Equation) (r : Assignment) : Assignment :=
  fun i => if i = e.x then e.view.eval (r e.y) else r i

def Forest.attach (f : Forest) (e : Equation) : Forest where
  root i := if f.root i = e.x then e.y else f.root i
  view i := if f.root i = e.x then (f.view i).comp e.view else f.view i
  cycles r := f.cycles (e.extend r)

theorem Forest.attach_lift (f : Forest) (e : Equation) (r : Assignment) :
    (f.attach e).lift r = f.lift (e.extend r) := by
  funext i
  simp [attach, lift, Equation.extend]
  split <;> simp

def Forest.join (f : Forest) (e : Equation) : Forest :=
  if e.x = e.y then
    { f with cycles := fun r => f.cycles r ∧ e.view.fixed (r e.x) }
  else f.attach e

theorem Forest.join_iff (f : Forest) (e : Equation) (w : Assignment) :
    (∃ r, (f.join e).cycles r ∧ (f.join e).lift r = w) ↔
      ∃ r, f.cycles r ∧ f.lift r = w ∧ e.holds r := by
  unfold join
  split
  · rename_i same
    simp only [Equation.holds, View.fixed_iff, same]
    exact exists_congr fun _ => ⟨fun ⟨⟨h,e⟩,q⟩ => ⟨h,q,e⟩, fun ⟨h,q,e⟩ => ⟨⟨h,e⟩,q⟩⟩
  · rename_i distinct
    constructor
    · rintro ⟨r, ok, rfl⟩
      exact ⟨e.extend r, ok, (attach_lift ..).symm, by
        simp [Equation.holds, Equation.extend, Ne.symm distinct]⟩
    · rintro ⟨r, ok, rfl, eq⟩
      have ext : e.extend r = r := by
        funext i
        unfold Equation.extend
        split
        · rename_i h; rw [h]; exact eq.symm
        · rfl
      exact ⟨r, show f.cycles (e.extend r) from ext.symm ▸ ok, by rw [attach_lift, ext]⟩

-- Either endpoint may become the new root. This handles any union-by-size
-- choices, including ties, without a size or ordering assumption.
def Forest.add (f : Forest) (e : Equation) (reverse : Bool) :=
  f.join ((f.edgeAt e).orient reverse)

def Forest.represents (f : Forest) (w : Assignment) :=
  ∃ r, f.cycles r ∧ f.lift r = w

theorem Forest.add_iff (f : Forest) (e : Equation) (reverse : Bool) (w : Assignment) :
    (f.add e reverse).represents w ↔ f.represents w ∧ e.holds w := by
  simp only [add, represents, join_iff, edge_iff, Equation.orient_iff]
  constructor
  · rintro ⟨r, h, rfl, eq⟩; exact ⟨⟨r, h, rfl⟩, eq⟩
  · rintro ⟨⟨r,h,rfl⟩, eq⟩; exact ⟨r,h,rfl,eq⟩

def start : Forest := ⟨id, fun _ => ⟨false, 0⟩, fun _ => True⟩

def insert (f : Forest) (step : Equation × Bool) := f.add step.1 step.2

theorem build_iff (steps : List (Equation × Bool)) (f : Forest) (w : Assignment) :
    (steps.foldl insert f).represents w ↔
      f.represents w ∧ ∀ s ∈ steps, s.1.holds w := by
  induction steps generalizing f with
  | nil => simp
  | cons s steps ih =>
    rw [List.foldl_cons, ih, insert, Forest.add_iff, List.forall_mem_cons, and_assoc]

-- The same original assignment must satisfy all remaining obligations.
-- Use rest for non-affine constraints or an observation of the public answer.
theorem reconstruct (steps : List (Equation × Bool)) (d : Nat → Domain)
    (rest : Assignment → Prop) (w : Assignment) :
    let f := steps.foldl insert start
    ((∀ s ∈ steps, s.1.holds w) ∧ (∀ i, (d i).allows (w i)) ∧ rest w) ↔
      ∃ r, f.cycles r ∧ f.lift r = w ∧
        (∀ i, ((d i).pull (f.view i)).allows (r (f.root i))) ∧ rest (f.lift r) := by
  let f := steps.foldl insert start
  have first : start.represents w :=
    ⟨w, trivial, by funext; simp [start, Forest.lift, View.eval]⟩
  have holds : f.represents w ↔ ∀ s ∈ steps, s.1.holds w := by
    rw [build_iff, and_iff_right first]
  dsimp only
  rw [← holds]
  constructor
  · rintro ⟨⟨r,h,rfl⟩,allowed,ok⟩
    exact ⟨r,h,rfl,fun i => (Domain.transport ..).mpr (allowed i),ok⟩
  · rintro ⟨r,h,rfl,allowed,ok⟩
    exact ⟨⟨r,h,rfl⟩,fun i => (Domain.transport ..).mp (allowed i),ok⟩

#print axioms observe
#print axioms relocate_comp
#print axioms Domain.transport
#print axioms connect
#print axioms flip_edge
#print axioms View.fixed_iff
#print axioms Forest.same_roots
#print axioms Forest.join_iff
#print axioms Forest.add_iff
#print axioms reconstruct
end No.AffineView
