import AffineTape
import Link
import Scalar

/- Audit two exact revisions of one plan. Both endpoints are projected
   in the same field. Products can be crossed here because their two
   endpoints are known. They still require independent gate checks. -/
namespace No.DeltaTape
open AffineTape Record Wiring

-- Def.scaleRight keeps the multiplication operands in their written order.
-- Here neither operand has to be a public constant.
private def select (slots : Array (Option Nat)) (seen : Std.HashSet Nat)
    (g : Gate) : Option Def := do
  let d ← match g with
    | .add x y z => some (Def.mk .add x y z)
    | .mul x y z => some (Def.mk .scaleRight x y z)
    | _ => none
  guard (slots[d.z]? = some none ∧ d.z ∉ seen ∧ d.x ≠ d.z ∧ d.y ≠ d.z)
  return d

private def scan (slots : Array (Option Nat)) : List Gate → Std.HashSet Nat → List Def
  | [], _ => []
  | g :: gs, seen =>
    let rest := scan slots gs (seen.insertMany g.reads)
    match select slots seen g with
    | none => rest
    | some d => d :: rest

def definitions (p : Plan) := scan p.slots.toArray p.gates ∅

-- Include aliases and shared products. A preceding comparison makes an
-- address ineligible even if it has not yet appeared in a ring equation.
#guard (definitions ⟨16, [none, none, none, none],
  [.lt 0 1, .mul 0 0 2, .add 2 2 3, .mul 2 3 1]⟩).map Def.z == [2,3]

private theorem selected {slots g seen d} (h : select slots seen g = some d) :
    d.gate = g ∧ d.z ∉ seen ∧ d.x ≠ d.z ∧ d.y ≠ d.z := by
  cases g <;> simp [select,guard,Option.bind_eq_some_iff] at h
  all_goals obtain ⟨⟨_,fresh,hx,hy⟩,rfl⟩ := h
  all_goals exact ⟨rfl,fresh,hx,hy⟩

private theorem schedule (slots gs seen) :
    Ordered (scan slots gs seen) ∧
    ∀ d ∈ scan slots gs seen, d.gate ∈ gs ∧ d.z ∉ seen := by
  induction gs generalizing seen with
  | nil => simp [scan,Ordered]
  | cons g gs ih =>
    obtain ⟨ord,tail⟩ := ih (seen.insertMany g.reads)
    have later (a) (ha : a ∈ scan slots gs (seen.insertMany g.reads)) :
        a.gate ∈ g :: gs ∧ a.z ∉ seen :=
      ⟨List.mem_cons_of_mem _ (tail a ha).1,
       fun h => (tail a ha).2 (Std.HashSet.mem_insertMany_of_mem h)⟩
    rw [scan]
    cases h : select slots seen g with
    | none => exact ⟨ord, later⟩
    | some d =>
      obtain ⟨rfl,fresh,hx,hy⟩ := selected h
      have absent (i) (hi : i ∈ d.gate.reads) :
          i ∉ (scan slots gs (seen.insertMany d.gate.reads)).map Def.z := by
        intro mem
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
        exact (tail a ha).2 (by simp [hi])
      have reads : d.x ∈ d.gate.reads ∧ d.y ∈ d.gate.reads ∧ d.z ∈ d.gate.reads := by
        cases op : d.op <;> simp [Def.gate, op, Gate.reads]
      constructor
      · exact ⟨absent _ reads.2.2, by simpa [hx] using absent _ reads.1,
          by simpa [hy] using absent _ reads.2.1, ord⟩
      · exact List.forall_mem_cons.mpr ⟨⟨by simp,fresh⟩,later⟩

variable {F : Type} [Lean.Grind.Field F]

def change (u v : Nat → F) (i : Nat) := v i - u i

theorem product (x₀ x₁ y₀ y₁ : F) :
    x₁ * y₁ - x₀ * y₀ = y₀ * (x₁ - x₀) + x₁ * (y₁ - y₀) := by grind

-- Transfer the entire weight of the output to its operands. When x=y
-- the second bump adds to the first, including for squares.
def back (u v : Nat → F) (d : Def) (a : Nat → F) : Nat → F :=
  let k := a d.z
  let rest := bump a d.z (-k)
  match d.op with
  | .add => bump (bump rest d.x k) d.y k
  | _ => bump (bump rest d.x (k * u d.y)) d.y (k * v d.x)

def reversePass (u v : Nat → F) (ds : List Def) (a : Nat → F) :=
  ds.foldr (back u v) a

private theorem removed {ds : List Def} (ord : Ordered ds) (u v a : Nat → F)
    {i} (hi : i ∈ ds.map Def.z) : reversePass u v ds a i = 0 := by
  induction ds with
  | nil => simp at hi
  | cons d ds ih =>
    rw [reversePass,List.foldr_cons]
    obtain ⟨fresh,hx,hy,tail⟩ := ord
    simp only [List.map_cons,List.mem_cons,not_or] at hi hx hy
    rcases hi with rfl | mem
    · cases op : d.op <;> simp [back,bump,op,Ne.symm hx.1,Ne.symm hy.1] <;> grind
    · have ex : i ≠ d.x := fun eq => hx.2 (eq ▸ mem)
      have ey : i ≠ d.y := fun eq => hy.2 (eq ▸ mem)
      have ez : i ≠ d.z := fun eq => fresh (eq ▸ mem)
      cases op : d.op <;> simpa [back,bump,op,ex,ey,ez,reversePass] using ih tail mem

private theorem step_delta {q width} (e : Air.Encoding F q) {l r : Values}
    (a : Nat → F) (d : Def) (scope : ∀ i ∈ d.gate.reads, i < width)
    (left : d.gate.holds l) (right : d.gate.holds r) :
    dot (change (e.cast ∘ l) (e.cast ∘ r)) (back (e.cast ∘ l) (e.cast ∘ r) d a) width =
      dot (change (e.cast ∘ l) (e.cast ∘ r)) a width := by
  have lim : d.x < width ∧ d.y < width ∧ d.z < width := by
    cases op : d.op <;> simp [Def.gate,op,Gate.reads] at scope <;> grind
  have hl := (d.holds _).mp left
  have hr := (d.holds _).mp right
  cases op : d.op <;>
    simp only [back,op,scatter _ _ _ lim.1,scatter _ _ _ lim.2.1,scatter _ _ _ lim.2.2,
      change,Function.comp_apply,hl,hr,Def.result,e.add,e.mul] <;> grind

private theorem reverse_delta {q width} (e : Air.Encoding F q) {l r : Values}
    (ds : List Def) (a : Nat → F) (scope : ∀ d ∈ ds, ∀ i ∈ d.gate.reads, i < width)
    (ok : ∀ d ∈ ds, d.gate.holds l ∧ d.gate.holds r) :
    dot (change (e.cast ∘ l) (e.cast ∘ r)) (reversePass (e.cast ∘ l) (e.cast ∘ r) ds a) width =
      dot (change (e.cast ∘ l) (e.cast ∘ r)) a width := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at scope ok
    rw [reversePass,List.foldr_cons,step_delta e _ _ scope.1 ok.1.1 ok.1.2]
    exact ih scope.2 ok.2

-- Only changes at retained private addresses contribute. All definitions
-- are removed, even if a destination is also read by several later gates.
def inputs (p : Plan) (u v : Nat → F) (i : Nat) : F :=
  if p.slots[i]? = some none ∧ i ∉ (definitions p).map Def.z then change u v i else 0

def audit (p : Plan) (u v a : Nat → F) : F :=
  dot (inputs p u v) (reversePass u v (definitions p) a) p.slots.length

private theorem dot_sub (u v a : Nat → F) (n) :
    dot (change u v) a n = dot v a n - dot u a n := by
  induction n with
  | zero => simp [dot] <;> grind
  | succ n ih => rw [dot,dot,dot,ih,change]; grind

theorem transport {q p left right xs ys} (e : Air.Encoding F q)
    (old : prepare p left = some xs) (new : prepare p right = some ys)
    (ok₀ : check p left = true) (ok₁ : check p right = true) (a : Nat → F) :
    audit p (e.cast ∘ values xs) (e.cast ∘ values ys) a =
      dot (e.cast ∘ values ys) a p.slots.length - dot (e.cast ∘ values xs) a p.slots.length := by
  obtain ⟨bx,rx⟩ := prepare_iff.mp old
  obtain ⟨by',_⟩ := prepare_iff.mp new
  obtain ⟨_,h,_,hx⟩ := check_iff.mp ok₀
  obtain ⟨_,k,_,hy⟩ := check_iff.mp ok₁
  rw [← bx.unique h] at hx
  rw [← by'.unique k] at hy
  have facts : Ordered (definitions p) ∧
      ∀ d ∈ definitions p, d.gate ∈ p.gates ∧ d.z ∉ (∅ : Std.HashSet Nat) :=
    schedule ..
  have scope : ∀ d ∈ definitions p, ∀ i ∈ d.gate.reads, i < p.slots.length := by
    rw [← bx.width]
    exact fun d hd => rx.2 _ (facts.2 d hd).1
  have both : ∀ d ∈ definitions p, d.gate.holds (values xs) ∧ d.gate.holds (values ys) :=
    fun d hd => ⟨hx _ (facts.2 d hd).1, hy _ (facts.2 d hd).1⟩
  rw [← dot_sub, ← reverse_delta e _ _ scope both]
  unfold audit
  generalize ne : p.slots.length = n
  have le : n ≤ p.slots.length := by omega
  clear ne
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, dot, ih (by omega)]
    by_cases hidden : n ∈ (definitions p).map Def.z
    · rw [removed facts.1 _ _ _ hidden]; grind
    have bound : n < p.slots.length := by omega
    rw [inputs]
    cases hslot : p.slots[n] with
    | none => simp [List.getElem?_eq_getElem bound, hslot, hidden]
    | some c =>
      have literal : p.slots[n]? = some (some c) := by rw [List.getElem?_eq_getElem bound, hslot]
      simp only [literal, change,Function.comp_apply,Scalar.constant bx literal,
        Scalar.constant by' literal]
      grind

-- A weighted column gather can read the same wire at many row addresses.
-- Fixed zero and one selectors, including padding, cancel across revisions.
theorem gather_change {q p left right xs ys} (e : Air.Encoding F q)
    (old : prepare p left = some xs) (new : prepare p right = some ys)
    (ok₀ : check p left = true) (ok₁ : check p right = true)
    {ι : Type} (s : ι → Source) (weights : ι → F) (rows : List ι)
    (scope : ∀ x ∈ rows, inScope p.slots.length (s x)) :
    audit p (e.cast ∘ values xs) (e.cast ∘ values ys)
        (pull s weights rows ⟨0,fun _ => 0⟩).coeff =
      rows.foldr (fun x total => weights x *
        (Wiring.read (e.cast ∘ values ys) (s x) - Wiring.read (e.cast ∘ values xs) (s x)) +
          total) 0 := by
  rw [transport e old new ok₀ ok₁]
  generalize u : e.cast ∘ values xs = w₀
  generalize v : e.cast ∘ values ys = w₁
  have eq (a : Form F) :
      dot w₁ (pull s weights rows a).coeff p.slots.length -
          dot w₀ (pull s weights rows a).coeff p.slots.length =
        (dot w₁ a.coeff p.slots.length - dot w₀ a.coeff p.slots.length) +
          rows.foldr (fun x total => weights x *
            (Wiring.read w₁ (s x) - Wiring.read w₀ (s x)) + total) 0 := by
    induction rows generalizing a with
    | nil => simp [pull] <;> grind
    | cons x rows ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp scope
      have a₀ := eval_step w₀ a (weights x) head
      have a₁ := eval_step w₁ a (weights x) head
      unfold pull at ih ⊢
      rw [List.foldl_cons, ih tail, List.foldr_cons]
      unfold eval at a₀ a₁
      grind
  rw [eq]
  have zero (w : Nat → F) (n) : dot w (fun _ => 0) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [dot,ih]; grind
  simp only [zero]
  grind

private theorem dot_horner (w : Nat → F) (z : F) (n : Nat) :
    dot w (fun i => z^i) n = horner n w z := by
  have last (k : Nat) (v : Nat → F) :
      horner (k+1) v z = horner k v z + z^k * v k := by
    induction k generalizing v with
    | zero => simp [horner]; grind
    | succ k ih =>
      rw [horner.eq_2, horner.eq_2 (n := k) v, ih (fun i => v (i+1)),
        Lean.Grind.Semiring.pow_succ]
      grind
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,ih,last]

-- In particular use the new revision's field and link point on both
-- columns. Neither an old fingerprint nor its old weights can be reused.
theorem fingerprint {q p left right xs ys} (e : Air.Encoding F q)
    (old : prepare p left = some xs) (new : prepare p right = some ys)
    (ok₀ : check p left = true) (ok₁ : check p right = true) (z : F) :
    audit p (e.cast ∘ values xs) (e.cast ∘ values ys) (fun i => z^i) =
      horner p.slots.length (e.cast ∘ values ys) z -
      horner p.slots.length (e.cast ∘ values xs) z := by
  rw [transport e old new ok₀ ok₁, dot_horner, dot_horner]

-- A finite-change identity at all the trace roots is insufficient to
-- justify substituting products of openings for openings of products.
-- For one wrap of a monomial, both the interpolant and the quotient
-- are the same lower power.
theorem one_wrap {n a b k : Nat} (wrap : a + b = n + k) (small : k < n)
    {roots : List F} (nonzero : (Opening.count n : F) ≠ 0) (sep : roots.Nodup)
    (length : roots.length = n) (unity : ∀ x ∈ roots, x^n = 1)
    {z : F} (outside : z^n ≠ 1) :
    let p := Opening.interpolate n (fun x : F => x^a * x^b) roots
    p z = z^k ∧ (z^a * z^b - p z) / (z^n - 1) = z^k := by
  have mul (x : F) : x^a * x^b = x^n * x^k := by
    rw [← Lean.Grind.Semiring.pow_add, wrap, Lean.Grind.Semiring.pow_add]
  dsimp only
  rw [← Opening.eval _ _ unity outside, Opening.agreement (p := fun x : F => x^k)
    _ _ (by omega) nonzero sep length unity outside
    ((Polynomial.power k).weaken (by omega)) (by
      intro x hx
      rw [mul, unity x hx]
      grind)]
  rw [mul]
  grind

theorem four_roots {xs : List F} (nonzero : (Opening.count 4 : F) ≠ 0)
    (sep : xs.Nodup) (length : xs.length = 4) (unity : ∀ x ∈ xs, x^4 = 1)
    {z : F} (outside : z^4 ≠ 1) :
    let p := Opening.interpolate 4 (fun x : F => x^3 * x^3) xs
    p z = z^2 ∧ (z^3 * z^3 - p z) / (z^4 - 1) = z^2 :=
  one_wrap (a := 3) (b := 3) (k := 2) rfl (by decide) nonzero sep length unity outside

#print axioms product
#print axioms transport
#print axioms gather_change
#print axioms fingerprint
#print axioms one_wrap
#print axioms four_roots
end No.DeltaTape
