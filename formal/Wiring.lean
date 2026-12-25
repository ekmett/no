import Air
import Opening

/- Transpose the wiring map before touching the witness. One scatter pass
   gives the weights for a column, with aliasing handled by addition. -/
namespace No.Wiring
open Air
variable {F : Type} [Lean.Grind.Field F]

inductive Source where
  | zero | one | wire (i : Nat)

def read (w : Nat → F) : Source → F
  | .zero => 0
  | .one => 1
  | .wire i => w i

def layout : Gate → Option (Row Source)
  | .eq x y => some ⟨.wire x, .zero, .wire y, .one, .zero⟩
  | .add x y z => some ⟨.wire x, .wire y, .wire z, .one, .zero⟩
  | .mul x y z => some ⟨.wire x, .wire y, .wire z, .zero, .one⟩
  | _ => none

def gather (w : Nat → F) (r : Row Source) : Row F :=
  ⟨read w r.x, read w r.y, read w r.z, read w r.add, read w r.mul⟩

theorem layout_agrees (gs : List Gate) (w : Nat → F) :
    (gs.filterMap layout).map (gather w) = gs.filterMap (lower w) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [layout, lower, ih, gather, read]

-- A prepared verifier uses two literal slots and one slot per wire read
-- by a committed row. No hypothesis is needed about wires read only by
-- exact checks. The slot values must come from this opening in this field.
def address (slot : Nat → Nat) : Source → Nat
  | .zero => 0
  | .one => 1
  | .wire i => slot i

def mapCells {A B : Type} (f : A → B) (r : Row A) : Row B :=
  ⟨f r.x, f r.y, f r.z, f r.add, f r.mul⟩

theorem prepared (gs : List Gate) (slot : Nat → Nat) (w stored : Nat → F)
    (zero : stored 0 = 0) (one : stored 1 = 1)
    (bound : ∀ r ∈ gs.filterMap layout, ∀ i,
      Source.wire i ∈ [r.x,r.y,r.z,r.add,r.mul] → stored (slot i) = w i) :
    ((gs.filterMap layout).map (mapCells (address slot))).map (mapCells stored) =
      gs.filterMap (lower w) := by
  rw [← layout_agrees, List.map_map]
  apply List.map_congr_left
  intro r hr
  have same : ∀ s ∈ [r.x,r.y,r.z,r.add,r.mul], stored (address slot s) = read w s := by
    intro s hs
    cases s with
    | zero => exact zero
    | one => exact one
    | wire i => exact bound r hr i hs
  simp only [Function.comp_apply,mapCells,gather]
  rw [same r.x (by simp), same r.y (by simp), same r.z (by simp),
    same r.add (by simp), same r.mul (by simp)]

structure Form (F : Type) where
  bias : F
  coeff : Nat → F

def dot (w c : Nat → F) : Nat → F
  | 0 => 0
  | n+1 => dot w c n + c n * w n

def eval (n : Nat) (w : Nat → F) (a : Form F) := a.bias + dot w a.coeff n

def bump (c : Nat → F) (i : Nat) (k : F) : Nat → F :=
  fun j => if j = i then c j + k else c j

private theorem outside (w c : Nat → F) (k : F) {i n : Nat} (hi : n ≤ i) :
    dot w (bump c i k) n = dot w c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot.eq_2, dot.eq_2 w c, ih (by omega)]
    simp [bump, show n ≠ i by omega]

theorem scatter (w c : Nat → F) (k : F) {i n : Nat} (hi : i < n) :
    dot w (bump c i k) n = dot w c n + k*w i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dot.eq_2, dot.eq_2 w c]
    by_cases eq : i = n
    · subst i
      rw [outside w c k (Nat.le_refl n)]
      simp [bump]
      <;> grind
    · rw [ih (by omega)]
      have same : bump c i k n = c n := if_neg (Ne.symm eq)
      rw [same]
      grind

def step (a : Form F) (s : Source) (k : F) : Form F :=
  match s with
  | .zero => a
  | .one => ⟨a.bias+k, a.coeff⟩
  | .wire i => ⟨a.bias, bump a.coeff i k⟩

def inScope (n : Nat) : Source → Prop
  | .wire i => i < n
  | _ => True

theorem eval_step {n : Nat} (w : Nat → F) (a : Form F) (k : F) {s : Source}
    (ok : inScope n s) : eval n w (step a s k) = eval n w a + k * read w s := by
  cases s with
  | wire i =>
    change i < n at ok
    simp [eval, step, read, scatter w a.coeff k ok]
    <;> grind
  | _ => simp [eval, step, read] <;> grind

-- The source address may occur many times in this ordered list.
def pull {ι : Type} (s : ι → Source) (weight : ι → F) (xs : List ι) (a : Form F) : Form F :=
  xs.foldl (fun form x => step form (s x) (weight x)) a

def weight (n : Nat) (z x : F) := ((z^n - 1) / Opening.count n) * (x / (z-x))

theorem transpose {width : Nat} (n : Nat) (w : Nat → F) (s : F → Source)
    (xs : List F) (a : Form F) (z : F) (ok : ∀ x ∈ xs, inScope width (s x)) :
    eval width w (pull s (weight n z) xs a) =
      eval width w a + Opening.barycentric n (fun x => read w (s x)) xs z := by
  induction xs generalizing a with
  | nil =>
    simp [pull, Opening.barycentric]
    <;> grind
  | cons x xs ih =>
    change eval width w (pull s (weight n z) xs (step a (s x) (weight n z x))) = _
    rw [ih _ (fun y hy => ok y (by simp [hy])), eval_step _ _ _ (ok x (by simp)),
      Opening.barycentric, weight]
    grind

theorem pull_opening {width n : Nat} {w : Nat → F} {s : F → Source} {xs : List F}
    {z : F} {p : F → F} (ok : ∀ x ∈ xs, inScope width (s x))
    (positive : 0 < n) (nonzero : (Opening.count n : F) ≠ 0)
    (sep : xs.Nodup) (length : xs.length = n) (roots : ∀ a ∈ xs, a^n = 1)
    (away : z^n ≠ 1) (small : Polynomial.Degree (n-1) p)
    (rows : ∀ x ∈ xs, p x = read w (s x)) :
    eval width w (pull s (weight n z) xs ⟨0, fun _ => 0⟩) = p z := by
  rw [transpose _ _ _ _ _ _ ok,
      Opening.agreement _ z positive nonzero sep length roots away small rows]
  have zero : dot w (fun _ => 0) width = 0 := by
    clear ok
    induction width with
    | zero => rfl
    | succ m ih => rw [dot, ih]; grind
  simp [eval, zero]
  <;> grind

#print axioms layout_agrees
#print axioms prepared
#print axioms scatter
#print axioms transpose
#print axioms pull_opening
end No.Wiring
