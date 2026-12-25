import QuadraticWindow
import ScalarPropagation

/- Sparse signed observations on the two coordinates r and r² of
   each original representative. Coefficient magnitudes never specify
   an iteration count. A single simultaneous projection shares the
   left and right sums instead of subtracting dependent intervals. -/
namespace No.QuadraticBounds
open AffineView SignedText FusedSweep

structure Entry where
  root : Nat
  square : Int
  linear : Int

def Entry.eval (w : Assignment) (t : Entry) :=
  term t.square t.linear (w t.root)

def total (w : Assignment) (ts : List Entry) := (ts.map (Entry.eval w)).sum

private theorem total_append (w) (xs ys) :
    total w (xs ++ ys) = total w xs + total w ys := by
  induction xs <;> simp [total] at * <;> omega

private theorem total_perm (w) {xs ys} (h : List.Perm xs ys) :
    total w xs = total w ys := by
  induction h <;> simp [total] at * <;> omega

-- Coalesce adjacent coefficients after grouping by representative.
-- A vanished coefficient imposes no condition on that input.
private def emit (x : Entry) : List Entry → List Entry
  | [] => [x]
  | y::ys =>
    if x.root = y.root then ⟨x.root,x.square+y.square,x.linear+y.linear⟩ :: ys
    else x :: y :: ys

private theorem emit_ok (w x ts) :
    total w (emit x ts) = x.eval w + total w ts := by
  cases ts with
  | nil => simp [emit,total]
  | cons y ys =>
    rw [emit]
    split
    · rename_i eq
      simp [total,Entry.eval,eq,term]
      grind
    · simp [total]

def collect (ts : List Entry) : List Entry :=
  let grouped := ts.mergeSort (fun x y => decide (x.root ≤ y.root))
  (grouped.foldr emit []).filter (fun e => e.square != 0 || e.linear != 0)

theorem collect_ok (w ts) : total w (collect ts) = total w ts := by
  have combine (xs : List Entry) : total w (xs.foldr emit []) = total w xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons,emit_ok,ih]
      simp [total]
  have prune (xs : List Entry) :
      total w (xs.filter (fun t => t.square != 0 || t.linear != 0)) = total w xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons]
      split
      · simp [total] at *; exact ih
      · rename_i h
        simp at h
        simp [total,Entry.eval,term,h.1,h.2] at ih ⊢
        exact ih
  exact (prune _).trans ((combine _).trans (total_perm w (List.mergeSort_perm ..)))

structure Form where
  bias : Int
  entries : List Entry

def Form.eval (w : Assignment) (s : Form) := s.bias + total w s.entries
def Form.literal (z : Int) : Form := ⟨z,[]⟩
def Form.line (i : Nat) (v : View) : Form :=
  ⟨v.offset,[⟨i,0,if v.reflected then -1 else 1⟩]⟩

def Form.product (i : Nat) (l r : View) : Form :=
  let m := basis l r
  ⟨m.bias,[⟨i,m.y,m.x⟩]⟩

@[simp] theorem Form.eval_line (w : Assignment) (i : Nat) (v : View) :
    (line i v).eval w = v.eval (w i) := by
  cases hv : v.reflected <;> simp [line,eval,total,Entry.eval,term,View.eval,hv] <;> omega

@[simp] theorem Form.eval_product (w : Assignment) (i) (l r : View) :
    (product i l r).eval w = l.eval (w i) * r.eval (w i) := by
  simp [product,eval,total,Entry.eval,basis_eval]

def Form.add (x y : Form) := Form.mk (x.bias+y.bias) (x.entries ++ y.entries)

def Form.scale (k : Int) (x : Form) : Form :=
  ⟨k*x.bias,x.entries.map fun t => ⟨t.root,k*t.square,k*t.linear⟩⟩

@[simp] theorem Form.eval_add (w x y) :
    (Form.add x y).eval w = x.eval w + y.eval w := by
  simp only [add,eval,total_append]
  omega

@[simp] theorem Form.eval_scale (w k x) :
    (Form.scale k x).eval w = k * x.eval w := by
  have mul (ts : List Entry) : total w (ts.map fun t => Entry.mk t.root (k*t.square) (k*t.linear)) =
      k * total w ts := by
    induction ts with
    | nil => simp [total]
    | cons h t ih =>
      simp [total,Entry.eval,term] at ih ⊢
      grind
  simp only [scale,eval,mul]
  grind

private def sum (x y : Domain) := ScalarBounds.image .add false x y

private theorem sum_ok {l r : Domain} {x y : Int} (hx : l.allows x) (hy : r.allows y) :
    (sum l r).allows (x+y) := ScalarBounds.image_ok .add false hx hy (by simp)

private def point (x : Int) : Domain := ⟨some x,some x,[]⟩

-- The recursive descent carries the prefix. The return value carries
-- the suffix and one inverse restriction per remaining term.
private def walk (seed : Nat → Domain) (out : Domain) :
    List Entry → Domain → Domain × List (Nat × Window)
  | [],_ => (point 0,[])
  | t::ts,prior =>
    let here := image t.square t.linear (seed t.root)
    let (after,more) := walk seed out ts (sum prior here)
    let wanted := (ScalarBounds.inverse .add false out here (sum prior after)).1
    (sum here after,(t.root,restrict t.square t.linear wanted) :: more)

private theorem walk_ok {seed : Nat → Domain} {out : Domain} {w : Assignment}
    (known : ∀ i, (seed i).allows (w i)) (ts : List Entry) {prior : Domain} {x}
    (prefixOK : prior.allows x) (valid : out.allows (x + total w ts)) :
    let (after,hints) := walk seed out ts prior
    after.allows (total w ts) ∧ ∀ p ∈ hints, p.2.allows (w p.1) := by
  induction ts generalizing prior x with
  | nil => simp [walk,total,point,Domain.allows]
  | cons h t ih =>
    have split : total w (h::t) = h.eval w + total w t := by simp [total]
    rw [split] at valid
    have here := image_ok h.square h.linear (known h.root)
    obtain ⟨after,rest⟩ := ih (sum_ok prefixOK here) (by rwa [Int.add_assoc])
    have target := (ScalarBounds.inverse_ok .add false here (sum_ok prefixOK after)
      (by simp) (out:=out) (by rw [Op.eval]; simpa [Entry.eval,Int.add_left_comm] using valid)).1
    rw [walk]
    refine ⟨?_,List.forall_mem_cons.mpr ⟨restrict_ok _ _ _ target,rest⟩⟩
    rw [split]
    exact sum_ok here after

-- The caller coalesces representatives once, before sharing this
-- list with the grounded secant sweep.
def project (seed : Nat → Domain) (out : Domain) (s : Form) : List (Nat × Window) :=
  (walk seed out s.entries (point s.bias)).2

theorem project_ok {seed : Nat → Domain} {out : Domain} {w : Assignment} {s : Form}
    (known : ∀ i, (seed i).allows (w i)) (valid : out.allows (s.eval w))
    {hint} (hit : hint ∈ project seed out s) : hint.2.allows (w hint.1) := by
  have start : (point s.bias).allows s.bias := by simp [point,Domain.allows]
  exact (walk_ok known s.entries start (out:=out) valid).2 _ hit

#print axioms collect_ok
#print axioms Form.eval_product
#print axioms Form.eval_scale
#print axioms project_ok

def assignment (a : Array Int) : Assignment := fun i => a[i]?.getD 0

private theorem constant {s : Form} (w : Assignment) (none : s.entries = []) :
    s.eval w = s.bias := by simp [Form.eval,total,none]

private def multiply {q} (axes : ScalarBounds.Axes q) (x y : Expr) (l r : Form) :
    Option Form := do
  if l.entries.isEmpty then return r.scale l.bias
  if r.entries.isEmpty then return l.scale r.bias
  let (i,u) ← axes.view x
  let (j,v) ← axes.view y
  guard (i = j)
  return .product i u v

private theorem multiply_ok {q a axes x y l r s} (stmt : Statement q a)
    (lhs : Form.eval (assignment a) l = Expr.eval a x) (rhs : Form.eval (assignment a) r = Expr.eval a y)
    (hit : multiply (q:=q) axes x y l r = some s) : s.eval (assignment a) = x.eval a * y.eval a := by
  simp [multiply] at hit
  split at hit
  · next empty =>
    cases hit
    rw [Form.eval_scale,rhs,← lhs,constant _ (List.isEmpty_iff.mp empty)]
  split at hit
  · next empty =>
    cases hit
    rw [Form.eval_scale,lhs,← rhs,constant _ (List.isEmpty_iff.mp empty),Int.mul_comm]
  simp [guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,left,_,_,right,rfl,rfl⟩ := hit
  rw [Form.eval_product]
  unfold assignment
  rw [axes.sound stmt left,axes.sound stmt right]

-- An already determined root is a scale, including under translation
-- or reflection. Neither its source slot nor its check is removed.
def expression {q} (axes : ScalarBounds.Axes q) (fixed : Nat → Option Int) : Expr → Option Form
  | .arg i => do
    let arg ← q.args[i]?
    if let some z := arg.value then return .literal z
    let (j,v) ← axes.view (.arg i)
    if let some z := fixed j then return .literal (v.eval z)
    return .line j v
  | .lit z => some (.literal z)
  | .bin op x y => do
    let l ← expression axes fixed x
    let r ← expression axes fixed y
    match op with
    | .add => return l.add r
    | .sub => return l.add (r.scale (-1))
    | .mul => multiply axes x y l r

theorem expression_ok {q a axes e s fixed} (stmt : Statement q a)
    (known : ∀ i z, fixed i = some z → z = assignment a i)
    (hit : expression (q:=q) axes fixed e = some s) : s.eval (assignment a) = e.eval a := by
  induction e generalizing s with
  | arg i =>
    obtain ⟨arg,h,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest
    · next z fixed =>
      cases rest
      obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp h
      have hj : i < a.size := stmt.1 ▸ hi
      have mem : (q.args[i],a[i]) ∈ q.args.zip a :=
        Array.mem_of_getElem (i := i) (h := by simp; omega) Array.getElem_zip
      have pin := (stmt.2.1 _ mem).2.2
      simp [fixed] at pin
      simp [Form.eval,Form.literal,total,Expr.eval,hj,pin]
    · simp [Option.bind_eq_some_iff] at rest
      obtain ⟨j,v,found,step⟩ := rest
      have val : v.eval (assignment a j) = _ := axes.sound stmt found
      rw [← val]
      cases h : fixed j with
      | none =>
        simp [h] at step
        subst s
        exact Form.eval_line ..
      | some z =>
        simp [h] at step
        subst s
        simp [Form.eval,Form.literal,total,known _ _ h]
  | lit z =>
    cases hit
    simp [Form.literal,Form.eval,total,Expr.eval]
  | bin op x y ix iy =>
    rw [expression] at hit
    obtain ⟨l,hl,r,hr,rest⟩ := by
      simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using hit
    cases op
    · cases rest
      rw [Form.eval_add,ix hl,iy hr]
      rfl
    · exact multiply_ok stmt (ix hl) (iy hr) rest
    · cases rest
      rw [Form.eval_add,Form.eval_scale,ix hl,iy hr,Expr.eval,Op.eval]
      simp [Int.sub_eq_add_neg]

structure Observation where
  out : Domain
  body : Form

def Observation.valid (w : Assignment) (row : Observation) := row.out.allows (row.body.eval w)

-- Keep original comparisons live. In particular, no inferred window
-- replaces the final equality or range check.
def observe {q} (axes : ScalarBounds.Axes q) (fixed : Nat → Option Int) (t : Atom) : Option Observation := do
  guard (t.less || t.negated)
  let lhs ← expression axes fixed t.left
  let rhs ← expression axes fixed t.right
  return ⟨Window.cutoff t.less t.negated true 0,lhs.add (rhs.scale (-1))⟩

theorem observe_ok {q a axes t row fixed} (stmt : Statement q a)
    (known : ∀ i z, fixed i = some z → z = assignment a i) (holds : Atom.holds a t)
    (hit : observe (q:=q) axes fixed t = some row) : row.valid (assignment a) := by
  simp [observe,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,left,_,right,rfl⟩ := hit
  simp only [Observation.valid,Form.eval_add,Form.eval_scale,
    expression_ok stmt known left,expression_ok stmt known right]
  apply Window.cutoff_ok
  cases lt : t.less <;> cases neg : t.negated <;>
    simp [Atom.holds,Window.relates,lt,neg] at holds ⊢ <;> omega

#print axioms observe_ok
end No.QuadraticBounds
