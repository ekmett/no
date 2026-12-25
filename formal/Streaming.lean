import LiveTape

/- The producer stores one prefix product per active row. Padding enters
   only through the initial suffix. The consumer sees the active weights
   in reverse order, whether it evaluates rows or transposes them. -/
namespace No.Streaming
open Polynomial Wiring LiveTape AffineTape
variable {F : Type} [Lean.Grind.Field F] {α : Type}

def factors : List F → F → F
  | [], _ => 1
  | x :: xs, z => (z-x) * factors xs z

-- The leading powers cancel, so the difference has degree strictly
-- less than the number of roots.
private theorem monic (xs : List F) :
    Degree xs.length (factors xs) ∧
      ∀ a, Degree xs.length (fun z => z^(xs.length+1) - factors (a::xs) z) := by
  induction xs with
  | nil =>
    refine ⟨.constant 1, fun a => ?_⟩
    have eq : (fun z => z^(([] : List F).length+1) - factors [a] z) = (fun _ => a) := by
      funext z
      simp [factors] <;> grind
    rw [eq]
    exact .constant _
  | cons x xs ih =>
    have prod : Degree (x::xs).length (factors (x::xs)) := by
      have eq : factors (x::xs) = fun z => (-x) * factors xs z + (0 + z * factors xs z) := by
        funext z
        rw [factors]
        grind
      rw [eq]
      exact (ih.1.scale (-x)).inc.add (.step 0 ih.1)
    refine ⟨prod, fun a => ?_⟩
    have eq : (fun z => z^((x::xs).length+1) - factors (a::x::xs) z) =
        fun z => a * factors (x::xs) z + (0 + z * (z^(xs.length+1) - factors (x::xs) z)) := by
      funext z
      rw [Lean.Grind.Semiring.pow_succ, List.length_cons, factors]
      grind
    rw [eq]
    exact (prod.scale a).add (.step 0 (ih.2 x))

theorem factors_degree (xs : List F) : Degree xs.length (factors xs) := (monic xs).1

theorem vanishes {xs : List F} {z : F} (h : z ∈ xs) : factors xs z = 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [factors]
    rcases List.mem_cons.mp h with rfl | mem
    · grind
    · rw [ih mem]; grind

theorem factorization {n : Nat} {xs : List F} (positive : 0 < n)
    (sep : xs.Nodup) (length : xs.length = n) (roots : ∀ x ∈ xs, x^n = 1) (z : F) :
    factors xs z = z^n - 1 := by
  subst n
  cases xs with
  | nil => simp at positive
  | cons x xs =>
    have eq := (((monic xs).2 x).sub (const _ 1)).zeros (x::xs) sep (by simp) (by
      intro y mem
      rw [vanishes mem, ← List.length_cons (a := x), roots y mem]
      grind) z
    rw [List.length_cons]
    grind

-- On descent save the left product, including 1/n. On return consume
-- the row with both products excluding that row, then extend the suffix.
def scan (emit : F → F → α → α) (init : α) (z right : F) : List F → F → F × α
  | [], _ => (right, init)
  | x :: xs, left =>
    let (suffix, acc) := scan emit init z right xs (left * (z-x))
    (suffix * (z-x), emit x (x * (left * suffix)) acc)

private theorem invariant {n : Nat} {xs : List F} {left right z : F}
    (emit : F → F → α → α) (init : α)
    (roots : ∀ x ∈ xs, x^n = 1) (away : z^n ≠ 1)
    (total : left * factors xs z * right = (z^n - 1) / Opening.count n) :
    scan emit init z right xs left =
      (factors xs z * right, xs.foldr (fun x => emit x (weight n z x)) init) := by
  induction xs generalizing left with
  | nil => simp [scan, factors] <;> grind
  | cons x xs ih =>
    have ne : z ≠ x := fun h => away (h ▸ roots x (by simp))
    rw [factors] at total
    have k : x * (left * (factors xs z * right)) = weight n z x := by
      rw [weight, ← total]
      grind
    rw [scan, ih (fun y h => roots y (by simp [h])) (by grind), factors, List.foldr_cons]
    simp only [k, Prod.mk.injEq, and_true]
    grind

private theorem append (xs ys : List F) (z : F) :
    factors (xs ++ ys) z = factors xs z * factors ys z := by
  induction xs with
  | nil => simp [factors] <;> grind
  | cons x xs ih =>
    rw [List.cons_append, factors, factors, ih]
    grind

theorem reverse_lagrange {n : Nat} {active pad : List F} {z : F}
    (emit : F → F → α → α) (init : α)
    (positive : 0 < n) (sep : (active ++ pad).Nodup) (length : (active ++ pad).length = n)
    (roots : ∀ x ∈ active ++ pad, x^n = 1) (away : z^n ≠ 1) :
    (scan emit init z (factors pad z) active (1 / Opening.count n)).2 =
      active.foldr (fun x => emit x (weight n z x)) init := by
  have total := factorization positive sep length roots z
  rw [append] at total
  rw [invariant (n := n) emit init (fun x h => roots x (by simp [h])) away (by grind)]

private theorem padding {pad : List F} {s : F → Source} (empty : ∀ x ∈ pad, s x = .zero)
    (k : F → F) (a : Form F) : pull s k pad a = a := by
  induction pad with
  | nil => rfl
  | cons x xs ih =>
    change pull s k xs (step a (s x) (k x)) = a
    rw [empty x (by simp)]
    exact ih (fun y h => empty y (by simp [h]))

def stream (width n : Nat) (b : Nat → F) (s : F → Source) (actions : F → Action)
    (z : F) (active pad : List F) :=
  (scan (fun x w a => (actions x).apply width b (step a (s x) w))
    ⟨0, fun _ => 0⟩ z (factors pad z) active (1 / Opening.count n)).2

private theorem fold_sweep (width n : Nat) (b : Nat → F) (s : F → Source)
    (actions : F → Action) (z : F) (xs : List F) :
    xs.foldr (fun x a => (actions x).apply width b (step a (s x) (weight n z x)))
      ⟨0, fun _ => 0⟩ = sweep width b s actions (weight n z) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, sweep]

-- The padding roots affect the interpolation weights but do not need
-- row actions, live addresses, or entries in the prefix buffer.
theorem streamed_opening {q width ds fixed n} (e : Air.Encoding F q)
    (region : Region ds width fixed) (b : Values)
    {s : F → Source} {actions : F → Action} {active pad : List F} {z : F} {p : F → F}
    (ok : ∀ x ∈ active, inScope width (s x)) (valid : ∀ x ∈ active, (actions x).Valid ds)
    (done : Releases s actions active (fun _ => False)) (empty : ∀ x ∈ pad, s x = .zero)
    (positive : 0 < n) (nonzero : (Opening.count n : F) ≠ 0)
    (sep : (active ++ pad).Nodup) (length : (active ++ pad).length = n)
    (roots : ∀ x ∈ active ++ pad, x^n = 1) (away : z^n ≠ 1)
    (small : Degree (n-1) p)
    (rows : ∀ x ∈ active ++ pad, p x = Wiring.read (e.cast ∘ replay ds b) (s x)) :
    (stream width n (e.cast ∘ b) s actions z active pad).bias = p z := by
  rw [stream, reverse_lagrange _ _ positive sep length roots away, fold_sweep,
      LiveTape.transpose e region b _ ok valid done]
  have scope : ∀ x ∈ active ++ pad, inScope width (s x) := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ok x h
    · rw [empty x h]; trivial
  rw [← pull_opening scope positive nonzero sep length roots away small rows]
  rw [show pull s (weight n z) (active ++ pad) ⟨0, fun _ => 0⟩ =
      pull s (weight n z) pad (pull s (weight n z) active ⟨0, fun _ => 0⟩)
      by simp [pull], padding empty]

#print axioms factorization
#print axioms reverse_lagrange
#print axioms streamed_opening
end No.Streaming
