import FlowAdmission

/- The envelope bounds both the input capacities and every width that
   affine replay can install, without using any gate equations. -/
namespace No.FlowBound
open Record
set_option autoImplicit false

def Affordable (f : Nat → Nat) : Gate → Prop
  | .add x y z => f x ≤ 252 ∧ f y ≤ 252 ∧ f z ≤ 253
  | .mul x y z => f x + f y ≤ 253 ∧ f z ≤ 253
  | .eq x y => f x ≤ 253 ∧ f y ≤ 253
  | _ => False

def Writes (p : Plan) (f : Nat → Nat) : Gate → Prop
  | .add x y z => free p z → max (f x) (f y) + 1 ≤ f z
  | .mul _ _ z => ¬free p z
  | .eq .. => True
  | _ => False

variable {p : Plan} {f : Nat → Nat}

-- A zero test x + x = x is always residual. It can never install
-- a replay definition because its output is also an operand.
private theorem not_self {ds : List AffineTape.Def} (ordered : AffineTape.Ordered ds)
    {d : AffineTape.Def} (mem : d ∈ ds) : d.x ≠ d.z := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact fun eq => ordered.2.1 (by rw [eq]; simp)
    exact ih ordered.2.2.2 tail

open AffineWidth in
private theorem sweep {cap : Nat → Nat} (seeds : ∀ i, cap i ≤ f i)
    (fixed : ∀ i k, p.slots[i]? = some (some k) → FirstFailure.bitlen k ≤ f i)
    (writes : ∀ g ∈ p.gates, Writes p f g ∨ ∃ j, g = .add j j j) :
    ∀ i, propagated p cap i ≤ f i := by
  have scan_ok (ds : List AffineTape.Def) (subset : ds ⊆ Boundary.definitions .affine p)
      (t : Table) (small : ∀ i, width p.width cap t i ≤ f i) :
      ∀ i, width p.width cap (scan p.width cap t ds) i ≤ f i := by
    induction ds generalizing t with
    | nil => exact small
    | cons d ds ih =>
      apply ih (fun _ h => subset (List.mem_cons_of_mem _ h)) (step p.width cap t d)
      intro i
      rw [width,step,Array.getElem?_setIfInBounds]
      split
      next eq =>
        subst i
        apply Nat.le_trans (Nat.min_le_right ..)
        split
        · split
          · have mem := subset List.mem_cons_self
            have gate := Boundary.included .affine p d.gate (List.mem_map_of_mem mem)
            have priv : free p d.z := Boundary.private_slot .affine p d.z (List.mem_map_of_mem mem)
            have rule : Writes p f d.gate := by
              rcases writes _ gate with rule | ⟨j,eq⟩
              · exact rule
              have ne := not_self (Boundary.ordered .affine p) mem
              cases op : d.op <;> simp [AffineTape.Def.gate,op] at eq
              exact False.elim (ne (eq.1.trans eq.2.2.symm))
            cases op : d.op <;> simp only [AffineTape.Def.gate,op,Writes] at rule
            · change estimate p.width cap t d ≤ f d.z
              apply Nat.le_trans _ (rule priv)
              have := small d.x
              have := small d.y
              simp only [estimate,op,FirstFailure.add]
              split <;> omega
            · exact False.elim (rule priv)
            · exact False.elim (rule priv)
          · exact seeds _
        · exact seeds _
      next => exact small _
  apply scan_ok _ (List.Subset.refl _) (initial p)
  intro i
  apply Nat.le_trans (Nat.min_le_right ..)
  simp only [initial,Array.getElem?_map,List.getElem?_toArray]
  match h : p.slots[i]? with
  | some (some k) => exact fixed i k h
  | some none | none => exact seeds i

private theorem price {r : FirstFailure.Widths} (small : ∀ i, FirstFailure.get r i ≤ f i)
    {g : Gate} (ok : Affordable f g) : FirstFailure.cost r g ≤ 253 := by
  cases g with
  | add x y z =>
    have := small x
    have := small y
    have := small z
    simp only [Affordable,FirstFailure.cost,FirstFailure.add] at *
    split <;> omega
  | mul x y z =>
    have := small x
    have := small y
    have := small z
    simp only [Affordable,FirstFailure.cost,FirstFailure.mul] at *
    split
    · omega
    split <;> omega
  | eq x y =>
    have := small x
    have := small y
    simp only [Affordable,FirstFailure.cost] at *
    omega
  | _ => contradiction

theorem envelope_residual {p : Plan} (f : Nat → Nat)
    (seeds : ∀ i, i < p.slots.length → 8 * HonestWidths.bytes p i ≤ f i)
    (fixed : ∀ i k, p.slots[i]? = some (some k) → FirstFailure.bitlen k ≤ f i)
    (paid : ∀ g ∈ p.gates, Affordable f g ∧ (Writes p f g ∨ ∃ j, g = .add j j j)) :
    GoldTrial.cap p = 0 := by
  have same : Compare.compile p = p := by
    apply Compare.compile_ring
    intro g mem
    have ok := (paid g mem).1
    cases g <;> first | trivial | contradiction
  have seed (i : Nat) : 8 * CompareWidths.compiled p i ≤ f i := by
    by_cases inside : i < p.slots.length
    · simpa only [CompareWidths.compiled,CompareWidths.old _ inside] using seeds i inside
    have len := CompareWidths.size p (HonestWidths.bytes p)
    rw [same] at len
    have off : (CompareWidths.table p (HonestWidths.bytes p))[i]? = none :=
      List.getElem?_eq_none (by omega)
    simp [CompareWidths.compiled,CompareWidths.bytes,off]
  have bound (q : Plan) (c : RetainedRecord.Profile q) (plan : q = p)
      (bytes : c.bytes = CompareWidths.compiled p) : RetainedBound.bits q c ≤ 253 := by
    subst q
    have small (i : Nat) : FirstFailure.get (RetainedBound.exponents p c) i ≤ f i := by
      by_cases inside : i < p.slots.length
      · simpa [FirstFailure.get,RetainedBound.exponents,bytes,inside] using
          sweep (cap := fun j => 8 * CompareWidths.compiled p j) seed fixed
            (fun g h => (paid g h).2) i
      · have off : (List.range p.slots.length)[i]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside)
        simp [FirstFailure.get,RetainedBound.exponents,off]
    dsimp only [RetainedBound.bits]
    cases h : ((AffinePartition.residuals p c.allow).map
        (FirstFailure.cost (RetainedBound.exponents p c))).max? with
    | none => exact Nat.zero_le _
    | some n =>
      obtain ⟨g,mem,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
      exact price small (paid _ (residual_subset (AffinePartition.partition p c.allow) mem)).1
  exact zero_cap (bound _ _ same rfl)

theorem envelope {p : Plan} (f : Nat → Nat)
    (seeds : ∀ i, i < p.slots.length → 8 * HonestWidths.bytes p i ≤ f i)
    (fixed : ∀ i k, p.slots[i]? = some (some k) → FirstFailure.bitlen k ≤ f i)
    (paid : ∀ g ∈ p.gates, Affordable f g ∧ Writes p f g) :
    GoldTrial.cap p = 0 :=
  envelope_residual f seeds fixed fun g h => ⟨(paid _ h).1,.inl (paid g h).2⟩

#print axioms envelope_residual
#print axioms envelope
end No.FlowBound
