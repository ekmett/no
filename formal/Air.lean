import Bridge
import Polynomial

/- Five-column arithmetic trace from proof/src/field/padding.rs.
   The two selector columns are public and fixed by the gate list. -/
namespace No.Air

open Bridge
variable {F : Type} [Lean.Grind.Field F]

structure Row (F : Type) where
  x : F
  y : F
  z : F
  add : F
  mul : F

def constraint (r : Row F) := r.add * (r.x + r.y - r.z) + r.mul * (r.x * r.y - r.z)

def lower (f : Nat → F) : Gate → Option (Row F)
  | .add x y z => some ⟨f x, f y, f z, 1, 0⟩
  | .mul x y z => some ⟨f x, f y, f z, 0, 1⟩
  | .eq x y => some ⟨f x, 0, f y, 1, 0⟩
  | _ => none

def side (v : Values) : Gate → Prop
  | .ne x y => v x ≠ v y
  | .lt x y => v x < v y
  | .le x y => v x ≤ v y
  | _ => True

-- Abstract interface to a prime-field implementation. Its canonical
-- representation, arithmetic and characteristic remain to be verified.
structure Encoding (F : Type) [Lean.Grind.Field F] (q : Nat) where
  cast : Nat → F
  eq : ∀ a b, cast a = cast b ↔ a % q = b % q
  add : ∀ a b, cast (a + b) = cast a + cast b
  mul : ∀ a b, cast (a * b) = cast a * cast b

def idle (x y z : F) : Row F := ⟨x, y, z, 0, 0⟩

theorem inactive (x y z : F) : constraint (idle x y z) = 0 := by
  simp [constraint, idle]
  <;> grind

def Valid (table : List (Row F)) := ∀ row ∈ table, constraint row = 0

theorem padding (table : List (Row F)) (tail : List (Row F))
    (off : ∀ r ∈ tail, r.add = 0 ∧ r.mul = 0) :
    Valid (table ++ tail) ↔ Valid table := by
  constructor
  · intro h r hr
    exact h r (List.mem_append_left _ hr)
  · intro h r hr
    rcases List.mem_append.mp hr with real | extra
    · exact h r real
    · obtain ⟨a, m⟩ := off r extra
      unfold constraint
      rw [a, m]
      grind

theorem gate_iff {q : Nat} (e : Encoding F q) (v f : Values) (g : Gate)
    (linked : ∀ i ∈ g.reads, f i = v i % q) :
    Check q v f g ↔ side v g ∧ ∀ r, lower (e.cast ∘ f) g = some r → constraint r = 0 := by
  cases g with
  | add x y z =>
    simp [Check, side, lower, constraint]
    have hz := linked z (by simp [Gate.reads])
    have he := e.eq (f x + f y) (f z)
    rw [e.add, hz, Nat.mod_mod] at he
    rw [hz]
    grind
  | mul x y z =>
    simp [Check, side, lower, constraint]
    have hz := linked z (by simp [Gate.reads])
    have he := e.eq (f x * f y) (f z)
    rw [e.mul, hz, Nat.mod_mod] at he
    rw [hz]
    grind
  | eq x y =>
    simp [Check, side, lower, constraint]
    have hx := linked x (by simp [Gate.reads])
    have hy := linked y (by simp [Gate.reads])
    have he := e.eq (f x) (f y)
    rw [hx, hy, Nat.mod_mod, Nat.mod_mod] at he
    rw [hx, hy]
    grind
  | _ => simp [Check, side, lower]

/-- All active gates are taken from the plan. The verifier cannot let
    the prover omit rows or set a selector to zero for a failing gate. -/
theorem trace_iff {gs : List Gate} {v f : Values} {q : Nat}
    (e : Encoding F q) (linked : Linked gs v f q)
    (tail : List (Row F)) (off : ∀ r ∈ tail, r.add = 0 ∧ r.mul = 0) :
    Pass gs v f q ↔ (∀ g ∈ gs, side v g) ∧
      Valid (gs.filterMap (lower (e.cast ∘ f)) ++ tail) := by
  rw [padding _ _ off]
  constructor
  · intro h
    have each := fun g hg => (gate_iff e v f g (linked g hg)).mp (h.2 g hg)
    refine ⟨fun g hg => (each g hg).1, ?_⟩
    intro row mem
    obtain ⟨g, hg, eq⟩ := List.mem_filterMap.mp mem
    exact (each g hg).2 row eq
  · rintro ⟨flags, checked⟩
    refine ⟨linked, fun g hg => (gate_iff e v f g (linked g hg)).mpr ⟨flags g hg, ?_⟩⟩
    intro row eq
    exact checked row (List.mem_filterMap.mpr ⟨g, hg, eq⟩)

-- Full polynomial identity on a domain containing every active row.
def Quotient (table : List (Row F)) (trace : F → Row F) (n : Nat) (quot : F → F) :=
  (∀ row ∈ table, ∃ x, x ^ n = 1 ∧ trace x = row) ∧
  ∀ x, constraint (trace x) = (x ^ n - 1) * quot x

theorem quotient_valid {table : List (Row F)} {trace n quot}
    (h : Quotient table trace n quot) : Valid table := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := h.1 r hr
  rw [h.2 x, hx]
  grind

open Polynomial

structure TraceDegree (t : F → Row F) (n : Nat) : Prop where
  x : Degree (n-1) (fun s => (t s).x)
  y : Degree (n-1) (fun s => (t s).y)
  z : Degree (n-1) (fun s => (t s).z)
  add : Degree (n-1) (fun s => (t s).add)
  mul : Degree (n-1) (fun s => (t s).mul)

theorem numerator_degree {t : F → Row F} {n : Nat} (d : TraceDegree t n) :
    Degree (3*(n-1)) (fun s => constraint (t s)) := by
  have a := d.add.mul ((d.x.add d.y).sub d.z)
  have b := d.mul.mul ((d.x.mul d.y).sub (d.z.weaken (by omega)))
  exact (a.weaken (by omega)).add (b.weaken (by omega))

-- An evaluation certificate reads every point of a full extension domain.
-- Degree < 2n allows a power-of-two bound for the FRI claim. The product
-- with X^n-1 still has degree < 3n, and the implementation uses 4n points.
-- Coverage and degree are explicit premises to discharge from the committed
-- trace and interpolation. This is not a sampled opening protocol.
structure FullCheck (table : List (Row F)) (trace : F → Row F) (n : Nat)
    (quot : F → F) (points : List F) : Prop where
  size : 2 ≤ n
  traceDegree : TraceDegree trace n
  quotientDegree : Degree (2*n-1) quot
  covered : ∀ r ∈ table, ∃ x, x ^ n = 1 ∧ trace x = r
  distinct : points.Nodup
  samples : 3*n-1 < points.length
  checked : ∀ x ∈ points, constraint (trace x) = (x^n - 1) * quot x

theorem full_identity {table : List (Row F)} {t n quot xs} (h : FullCheck table t n quot xs) :
    Quotient table t n quot := by
  have sz := h.size
  have product := ((power n).sub (const n (1 : F))).mul h.quotientDegree
  have bound := ((numerator_degree h.traceDegree).weaken
    (by omega : 3*(n-1) ≤ 3*n-1)).sub (product.weaken (by omega))
  have all := bound.zeros xs h.distinct h.samples (by
    intro x hx
    have eq := h.checked x hx
    grind)
  refine ⟨h.covered, ?_⟩
  intro x
  have := all x
  grind

def Realized (F : Type) [Lean.Grind.Field F] (gs : List Gate) (v : Values) (q : Nat) :=
  ∃ (e : Encoding F q) (f : Values) (tail : List (Row F)) (t : F → Row F)
      (n : Nat) (quot : F → F) (points : List F),
    Linked gs v f q ∧ (∀ g ∈ gs, side v g) ∧
    (∀ r ∈ tail, r.add = 0 ∧ r.mul = 0) ∧
    FullCheck (gs.filterMap (lower (e.cast ∘ f)) ++ tail) t n quot points

theorem realized_pass {gs v q} (h : Realized F gs v q) : ∃ f, Pass gs v f q := by
  obtain ⟨e, f, tail, t, n, quot, points, link, exactChecks, off, full⟩ := h
  exact ⟨f, (trace_iff e link tail off).mpr ⟨exactChecks, quotient_valid (full_identity full)⟩⟩

/-- Each characteristic may have its own field, trace and quotient, but
    all of them must link to the very same bounded natural assignment. -/
theorem false_trace_count {gs : List Gate} {v : Values} {w : Nat} {qs : List Nat}
    (rangeOK : RangeOK gs v w) (wrong : ¬ Accept gs v)
    (sep : qs.Pairwise Nat.Coprime) (large : ∀ q ∈ qs, 2 ^ 253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ (K : Type) (field : Lean.Grind.Field K),
        @Realized K field gs v q) :
    qs.length ≤ (bits w gs - 1) / 253 := by
  apply accepted_count rangeOK wrong sep large
  intro q mem
  obtain ⟨K, field, valid⟩ := passes q mem
  exact @realized_pass K field gs v q valid

#print axioms numerator_degree
#print axioms full_identity
#print axioms realized_pass
#print axioms false_trace_count
#print axioms padding
#print axioms gate_iff
#print axioms trace_iff
#print axioms quotient_valid
end No.Air
