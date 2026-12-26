import PublicCheck
import MaskSampler

/- One prospective masked trace and one sumcheck path. Fix the field,
   outside point u, the sixteen mixing weights and the sumcheck draws
   a, b, x, then the remaining d+2 coordinates. The lane challenge x
   must be nonzero. No commitment or authentication proof is observed. -/
namespace No.JointOpening
open PaddingMask MaskedView InterleavedView WireOpening

abbrev Observation (F : Type) :=
  View F × Reply F × (Extraction.Slot → F) × PublicOpening.Proof F

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {p : Rows} {q d : Nat} (s : Schedule F) (r : Rows.Witness p) (e : Air.Encoding F q)

def first (v : View F) := v.wires.2.headD ⟨0,0,0⟩

-- Both uses of c below refer to the same three reserve columns.
def real (xs : List F) (u : F) (weights : List F) (ask : Ask F) (steps : Nat)
    (d : Nat) (a b x : F) (tail : List F) (c : s.Coins) (m : Space s.n xs)
    (R : Cells F (d+2)) : Observation F :=
  let v := MaskedView.actual s r e xs u weights ask steps c m
  let reply := MaskedWire.respond s r e.cast c u
  let proof := PublicOpening.transcript (PublicOpening.data s p e.cast d r.block c) R
    (PublicOpening.coefficients s p e.cast d u a b) (x::tail)
  (v,PublicOpening.visible s p e.cast u reply proof)

-- Extend a simulated FRI view using only its first masked reply.
-- The simulator never recomputes the opening from a second reserve.
def appendProof (p : Rows) (cast : Nat → F) (u : F) (d : Nat)
    (a b x : F) (tail : List F) (v : View F) (U : Cells F (d+2)) : Observation F :=
  let reply := first v
  let proof := PublicOpening.simulate s p cast d u reply a b x tail U
  (v,PublicOpening.visible s p cast u reply proof)

variable {u : F} {ks xs weights : List F}

theorem first_eq (opening : s.points = u::ks) (ask : Ask F) (steps : Nat)
    (c : s.Coins) (m : Space s.n xs) :
    first (MaskedView.actual s r e xs u weights ask steps c m) =
      MaskedWire.respond s r e.cast c u := by
  let t := MaskedView.read s r e c
  let v := mix xs m.val (weighted s.n u weights t)
  have start : ∃ more, s.branch (ask v) t steps = u::more := by
    induction steps with
    | zero => exact ⟨ks,opening⟩
    | succ n ih =>
      obtain ⟨more,eq⟩ := ih
      rw [Schedule.branch,eq]
      exact ⟨_,rfl⟩
  obtain ⟨more,eq⟩ := start
  change ((s.branch (ask v) t steps).map (MaskedWire.respond s r e.cast c)).headD _ = _
  rw [eq]
  rfl

omit [Lean.Grind.Field F] [DecidableEq F] in
private theorem each {A B : Type} (all : List A) {left right : A → List B}
    (same : ∀ a, (left a).Perm (right a)) :
    (all.flatMap left).Perm (all.flatMap right) := by
  induction all with
  | nil => exact .nil
  | cons a _ ih => exact (same a).append ih

-- First simulate conditionally on each choice of trace coins and
-- polynomial. All mixed evaluations and mask openings remain unchanged.
theorem condition (layout : PublicOpening.Layout s p d u) (opening : s.points = u::ks)
    (ask : Ask F) (steps : Nat) (a b x : F) (nz : x ≠ 0)
    (tail : List F) (len : tail.length = d+2)
    (all : List (Cells F (d+2))) (once : all.Nodup) (full : ∀ R, R ∈ all)
    (c : s.Coins) (m : Space s.n xs) :
    (all.map (real s r e xs u weights ask steps d a b x tail c m)).Perm
    (all.map (appendProof s p e.cast u d a b x tail
      (MaskedView.actual s r e xs u weights ask steps c m))) := by
  let v := MaskedView.actual s r e xs u weights ask steps c m
  let reply := MaskedWire.respond s r e.cast c u
  have perm := (PublicOpening.uniform s layout r e c a b x nz tail len all once full).map
    (fun proof => (v,PublicOpening.visible s p e.cast u reply proof))
  have same : first v = reply := first_eq s r e opening ask steps c m
  simp only [List.map_map,Function.comp_def] at perm
  unfold appendProof
  simp only [show first (MaskedView.actual s r e xs u weights ask steps c m) = _ from same]
  exact perm

/-- One joint distribution including the full mixed vector, ordered
    trace observations and mask openings, all five claims, the actual
    masked reply, every path polynomial and one combined terminal value.
    For each reserve and mask, the conditional lane distribution must
    still be uniform. Its enumeration may be permuted independently. -/
theorem uniform (layout : PublicOpening.Layout s p d u) (opening : s.points = u::ks)
    (honest : Record.check p.plan r.inputs = true) (dom : Extraction.Domain s.n xs)
    (outside : ∀ z ∈ xs, z ≠ u) (width : weights.length = 16)
    (ask : Ask F) (steps : Nat) (a b x : F) (nz : x ≠ 0)
    (tail : List F) (len : tail.length = d+2)
    (coins : List s.Coins) (distinct : coins.Nodup) (eachCoin : ∀ c, c ∈ coins)
    (masks : List (Space s.n xs)) (unique : masks.Nodup) (eachMask : ∀ m, m ∈ masks)
    (all : List (Cells F (d+2))) (once : all.Nodup) (full : ∀ R, R ∈ all)
    (lanes : s.Coins → Space s.n xs → List (Cells F (d+2)))
    (fresh : ∀ c m, (lanes c m).Perm all) :
    (coins.flatMap fun c => masks.flatMap fun m =>
      (lanes c m).map (real s r e xs u weights ask steps d a b x tail c m)).Perm
    (masks.flatMap fun v => coins.flatMap fun c =>
      all.map (appendProof s p e.cast u d a b x tail
        (MaskedView.simulate s e p xs u weights ask steps v c))) := by
  have perm := MaskedView.uniform s r e layout.valid opening layout.order honest dom
    outside width ask steps coins distinct eachCoin masks unique eachMask
  have joint := perm.flatMap_right (fun v =>
    all.map (appendProof s p e.cast u d a b x tail v))
  simp only [List.flatMap_assoc,List.flatMap_map] at joint
  apply List.Perm.trans _ joint
  apply each
  intro c
  apply each
  intro m
  exact ((fresh c m).map _).trans
    (condition s r e layout opening ask steps a b x nz tail len all once full c m)

open PrimeField

/-- Specialize both polynomial choices to independent coefficient draws
    in the certified field. Any deterministic encoding or processing of
    the entire observation preserves this equality of counts. -/
theorem coefficients {P : Modulus} (s : Schedule (Residue P)) (r : Rows.Witness p)
    {u : Residue P} {ks xs weights : List (Residue P)}
    (layout : PublicOpening.Layout s p d u) (opening : s.points = u::ks)
    (honest : Record.check p.plan r.inputs = true) (dom : Extraction.Domain s.n xs)
    (outside : ∀ z ∈ xs, z ≠ u) (width : weights.length = 16)
    (ask : Ask (Residue P)) (steps : Nat) (a b x : Residue P) (nz : x ≠ 0)
    (tail : List (Residue P)) (len : tail.length = d+2)
    (coins : List s.Coins) (distinct : coins.Nodup) (eachCoin : ∀ c, c ∈ coins)
    (all : List (Cells (Residue P) (d+2))) (once : all.Nodup) (full : ∀ R, R ∈ all)
    {B : Type} (encode : Observation (Residue P) → B) :
    ((coins.flatMap fun c => (MaskSampler.coefficients P s.n).flatMap fun cs =>
      all.map (real s r (encoding P) xs u weights ask steps d a b x tail c
        (MaskSampler.sample dom cs))).map encode).Perm
    (((MaskSampler.coefficients P s.n).flatMap fun cs => coins.flatMap fun c =>
      all.map (appendProof s p (encoding P).cast u d a b x tail
        (MaskedView.simulate s (encoding P) p xs u weights ask steps
          (MaskSampler.sample dom cs) c))).map encode) := by
  obtain ⟨_,nd,cover⟩ := MaskSampler.exact_space P dom
  have joint := uniform s r (encoding P) layout opening honest dom outside width ask steps
    a b x nz tail len coins distinct eachCoin (MaskSampler.vectors P dom) nd cover all once full
    (fun _ _ => all) (fun _ _ => .refl _)
  simpa only [MaskSampler.vectors,List.flatMap_map,Function.comp_def] using joint.map encode

-- Only the two coefficients per round and the terminal value travel
-- with the FRI view, reply and claims. No authentication token is used.
def encodedView (o : Observation F) :=
  let (view,reply,claim,proof) := o
  let packet := PublicCheck.encode proof (none : Option Unit)
  (view,reply,claim,packet.coefficients,packet.terminal)

theorem encoded (layout : PublicOpening.Layout s p d u) (opening : s.points = u::ks)
    (honest : Record.check p.plan r.inputs = true) (dom : Extraction.Domain s.n xs)
    (outside : ∀ z ∈ xs, z ≠ u) (width : weights.length = 16)
    (ask : Ask F) (steps : Nat) (a b x : F) (nz : x ≠ 0)
    (tail : List F) (len : tail.length = d+2)
    (coins : List s.Coins) (distinct : coins.Nodup) (eachCoin : ∀ c, c ∈ coins)
    (masks : List (Space s.n xs)) (unique : masks.Nodup) (eachMask : ∀ m, m ∈ masks)
    (all : List (Cells F (d+2))) (once : all.Nodup) (full : ∀ R, R ∈ all)
    (lanes : s.Coins → Space s.n xs → List (Cells F (d+2)))
    (fresh : ∀ c m, (lanes c m).Perm all) :
    ((coins.flatMap fun c => masks.flatMap fun m =>
      (lanes c m).map (real s r e xs u weights ask steps d a b x tail c m)).map encodedView).Perm
    ((masks.flatMap fun v => coins.flatMap fun c =>
      all.map (appendProof s p e.cast u d a b x tail
        (MaskedView.simulate s e p xs u weights ask steps v c))).map encodedView) :=
  (uniform s r e layout opening honest dom outside width ask steps a b x nz tail len
    coins distinct eachCoin masks unique eachMask all once full lanes fresh).map encodedView

#print axioms encoded
#print axioms first_eq
#print axioms condition
#print axioms uniform
#print axioms coefficients
end No.JointOpening
